module

public import Burning.RigidityMass
public import Burning.TreeCut

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff segment_comm)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- A compact subset containing all metric segments between its points. -/
structure CompactSubtree (S : Set X) : Prop where
  compact : IsCompact S
  convex : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S

/-- Two compact subtrees cover a tree and meet only at the given point. -/
structure PointSplit (S : Set X) (x : X) (P Q : Set X) : Prop where
  union_eq : P ∪ Q = S
  inter_eq : P ∩ Q = {x}
  left_subtree : CompactSubtree P
  right_subtree : CompactSubtree Q

private theorem segment_subset_union_through (h4 : RealTree.FourPoint X) (a b p : X) :
    segment a b ⊆ segment a p ∪ segment p b := by
  intro z hz
  have hh := h4 a b z p
  rw [le_max_iff, dist_comm z p, dist_comm b p, dist_comm b z] at hh
  have hz' := mem_segment_iff.mp hz
  rcases hh with hh | hh
  · exact Or.inr (mem_segment_iff.mpr (by linarith [dist_triangle p z b]))
  · exact Or.inl (mem_segment_iff.mpr (by
      linarith [dist_triangle a z p, dist_comm p z]))

theorem CompactSubtree.union_of_mem {P Q : Set X} (hP : CompactSubtree P) (hQ : CompactSubtree Q)
    (h4 : RealTree.FourPoint X) {x : X} (hxP : x ∈ P) (hxQ : x ∈ Q) :
    CompactSubtree (P ∪ Q) := by
  refine ⟨hP.compact.union hQ.compact, ?_⟩
  intro a ha b hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hP.convex a ha b hb).trans subset_union_left
  · exact (segment_subset_union_through h4 a b x).trans
      (union_subset_union (hP.convex a ha x hxP) (hQ.convex x hxQ b hb))
  · exact (segment_subset_union_through h4 a b x).trans
      (union_subset ((hQ.convex a ha x hxQ).trans subset_union_right)
        ((hP.convex x hxP b hb).trans subset_union_left))
  · exact (hQ.convex a ha b hb).trans subset_union_right

private theorem split_saturated {S A : Set X} {x : X} (hS : CompactSubtree S) (hx : x ∈ S)
    (hAS : A ⊆ S) (hxA : x ∉ A) (hs : directionSaturated S x A) :
    PointSplit S x (insert x A) (S \ A) := by
  classical
  have hin : insert x A ⊆ S := insert_subset hx hAS
  have hQ : insert x (S \ A) = S \ A := insert_eq_of_mem ⟨hx, hxA⟩
  have hQs : directionSaturated S x (S \ A) := by
    intro y z hy hz hgp
    exact ⟨hz, fun hzA => hy.2 (hs hzA hy.1 (gromovProduct_comm x y z ▸ hgp))⟩
  have hPclosed := isClosed_insert_of_directionSaturated hS.compact.isClosed hx hAS hs
  have hQclosed := hQ ▸ isClosed_insert_of_directionSaturated hS.compact.isClosed hx
    sdiff_subset hQs
  refine ⟨?_, ?_, ⟨hS.compact.of_isClosed_subset hPclosed hin,
    segment_subset_insert_of_directionSaturated hS.convex hx hAS hs⟩,
    ⟨hS.compact.of_isClosed_subset hQclosed sdiff_subset,
      hQ ▸ segment_subset_insert_of_directionSaturated hS.convex hx
      sdiff_subset hQs⟩⟩
  · ext z
    constructor
    · rintro (hp | hq)
      · exact hin hp
      · exact hq.1
    · intro hz
      by_cases hza : z ∈ A
      · exact Or.inl (Or.inr hza)
      · exact Or.inr ⟨hz, hza⟩
  · ext z
    constructor
    · rintro ⟨he | ha, hq⟩
      · exact he
      · exact (hq.2 ha).elim
    · intro hz
      have he : z = x := hz
      subst z
      exact ⟨mem_insert x A, hx, hxA⟩

private theorem incoming_side_compl {S : Set X} {r x : X} :
    S \ treeDirection S x r = descendants S r x := by
  ext z
  constructor
  · rintro ⟨hz, hna⟩
    refine ⟨hz, RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr ?_⟩
    exact le_antisymm (le_of_not_gt (fun h => hna ⟨hz, h⟩)) (gromovProduct_nonneg ..)
  · rintro ⟨hz, hseg⟩
    exact ⟨hz, fun h => h.2.ne' (RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hseg)⟩

private theorem split_descendants (h4 : RealTree.FourPoint X) {S : Set X}
    (hS : CompactSubtree S) {r x : X} (hx : x ∈ S) :
    PointSplit S x (insert x (treeDirection S x r)) (descendants S r x) := by
  have hsat : directionSaturated S x (treeDirection S x r) := fun _ _ hy hz hgp =>
    ⟨hz, same_direction_trans h4 hy.2 hgp⟩
  have hs := split_saturated hS hx (inter_subset_left : treeDirection S x r ⊆ S)
    (by intro h; exact h.2.ne' (gromovProduct_self_right ..)) hsat
  change PointSplit S x (insert x (treeDirection S x r)) (S \ treeDirection S x r) at hs
  rwa [incoming_side_compl] at hs

private theorem shell_eq_insert_sdiff {S : Set X} {r y x : X} :
    insert x (treeDirection (descendants S r y) x r) =
      insert x (descendants S r y \ descendants S r x) := by
  congr 1
  ext z
  constructor
  · rintro ⟨hzy, hgp⟩
    exact ⟨hzy, fun hz => hgp.ne' (RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hz.2)⟩
  · rintro ⟨hzy, hzx⟩
    refine ⟨hzy, ?_⟩
    change 0 < gromovProduct x r z
    by_contra! h
    exact hzx ⟨hzy.1, RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr
      (le_antisymm h (gromovProduct_nonneg ..))⟩

private theorem split_descendant_shell (h4 : RealTree.FourPoint X)
    {S : Set X} (hS : CompactSubtree S) {r y x : X} (hr : r ∈ S)
    (hx : x ∈ S) (hy : y ∈ segment r x) :
    PointSplit (descendants S r y) x
      (insert x (descendants S r y \ descendants S r x)) (descendants S r x) := by
  have hyS : y ∈ S := hS.convex r hr x hx hy
  have hDy := (split_descendants h4 hS (r := r) hyS).right_subtree
  have hxDy : x ∈ descendants S r y := ⟨hx, hy⟩
  have h := split_descendants h4 hDy (r := r) hxDy
  have he : descendants (descendants S r y) r x = descendants S r x := by
    apply Subset.antisymm
    · exact fun _ hz => ⟨hz.1.1, hz.2⟩
    · exact fun _ hz => ⟨descendants_antitone_along hy hz, hz.2⟩
  rwa [shell_eq_insert_sdiff, he] at h

variable [MeasurableSpace X] [BorelSpace X]

private theorem PointSplit.mass_add {S P Q : Set X} {x : X} (hs : PointSplit S x P Q)
    (μ : Measure X) (hx : μ {x} = 0) : μ S = μ P + μ Q := by
  have h := measure_union_add_inter (μ := μ) P hs.right_subtree.compact.isClosed.measurableSet
  rwa [hs.union_eq, hs.inter_eq, hx, add_zero] at h

private theorem PointSplit.mass_tight {S P Q : Set X} {x : X} (hs : PointSplit S x P Q)
    (μ σ : Measure X) (hfin : μ S ≠ ∞) (hS : σ S = μ S) (hx : μ {x} = 0)
    (hP : σ P ≤ μ P) (hQ : σ Q ≤ μ Q) : σ P = μ P ∧ σ Q = μ Q ∧ σ {x} = 0 :=
  tight_measure_of_split μ σ hfin hS hx hs.union_eq hs.inter_eq
    hs.right_subtree.compact.isClosed.measurableSet hP hQ

variable [CompactSpace X]

private theorem exists_nearby_ancestor_of_desc_mass_lt (h : TreeMetric X)
    (μ : Measure X) {S : Set X} (hS : IsClosed S) (hfin : μ S ≠ ∞)
    {r x : X} (hx : x ≠ r) {c : ℝ≥0∞} (hc : μ (descendants S r x) < c) :
    ∃ y ∈ segment r x, y ≠ x ∧ μ (descendants S r y) < c := by
  have hopen := (isClosed_descendants_superlevel μ hS hfin r c).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (not_le.mpr hc)
  let a := min (dist r x / 2) (ε / 2)
  have ha : 0 < a := lt_min (by linarith [dist_pos.mpr hx.symm]) (by linarith)
  have hal : a ≤ dist r x := (min_le_left _ _).trans (by linarith [dist_nonneg (x := r) (y := x)])
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h r x).1
  have hg : dist r x - a ∈ Icc 0 (dist r x) := ⟨by linarith, by linarith⟩
  let y := γ (dist r x - a)
  have hy : y ∈ segment r x := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨dist r x - a, hg, rfl⟩
  have hyd : dist y x = a := by
    change dist (γ (dist r x - a)) x = a
    rw [hγ.dist_right hg]
    ring
  have hyne : y ≠ x := fun he => ha.ne' (hyd.symm.trans (by simp [he]))
  refine ⟨y, hy, hyne, lt_of_not_ge (hball ?_)⟩
  rw [mem_ball, hyd]
  exact (min_le_right _ _).trans_lt (by linarith)

/-- Every compact subtree of length at least two has mass at most its length. -/
@[expose] def HasMassBoundAboveTwo (σ : Measure X) : Prop :=
  ∀ S : Set X, CompactSubtree S → ENNReal.ofReal 2 ≤ RealTree.lengthMeasure X S →
    σ S ≤ RealTree.lengthMeasure X S

/-- No tight subtree longer than two admits a one-point split into two subtrees
both strictly shorter than two. -/
@[expose] def HasForbiddenTightSplit (σ : Measure X) : Prop :=
  ∀ (S : Set X) (x : X) (P Q : Set X), PointSplit S x P Q →
    σ S = RealTree.lengthMeasure X S → ENNReal.ofReal 2 < RealTree.lengthMeasure X S →
    RealTree.lengthMeasure X P < ENNReal.ofReal 2 →
    RealTree.lengthMeasure X Q < ENNReal.ofReal 2 → False

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem measure_insert_null_point (μ : Measure X) {x : X} (hx : μ {x} = 0)
    (A : Set X) : μ (insert x A) = μ A := by
  apply le_antisymm ?_ (measure_mono (subset_insert _ _))
  rw [← singleton_union]
  exact (measure_union_le _ _).trans_eq (by rw [hx, zero_add])

private theorem exists_tight_length_two_at_deepest (h : TreeMetric X)
    (σ : Measure X) (hmass : HasMassBoundAboveTwo σ) (hforbid : HasForbiddenTightSplit σ)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hσ : σ univ = RealTree.lengthMeasure X univ) {r x : X}
    (hxb : ENNReal.ofReal 2 ≤ RealTree.lengthMeasure X (descendants univ r x))
    (hmax : ∀ p : X, dist r x < dist r p →
      RealTree.lengthMeasure X (descendants univ r p) < ENNReal.ofReal 2)
    (hin : ENNReal.ofReal 2 < RealTree.lengthMeasure X (insert x (treeDirection univ x r))) :
    ∃ P : Set X, CompactSubtree P ∧ x ∈ P ∧ P ⊆ descendants univ r x ∧
      RealTree.lengthMeasure X P = ENNReal.ofReal 2 ∧ σ P = ENNReal.ofReal 2 := by
  let μ := RealTree.lengthMeasure X
  let two := ENNReal.ofReal 2
  have hxzero := skeletal_length_singleton h x
  have huniv : CompactSubtree (univ : Set X) := ⟨isCompact_univ, fun _ _ _ _ => subset_univ _⟩
  obtain ⟨A, hAD, hsA, hAlo, _, hAsplit⟩ := exists_direction_selection
    h μ isClosed_univ hfin huniv.convex (mem_univ x) hxzero hxb
    (fun p _ hp => hmax p hp)
  let P := insert x A
  let Q := univ \ A
  have hxA : x ∉ A := fun ha => (hAD ha).2 rfl
  have hs : PointSplit univ x P Q :=
    split_saturated huniv (mem_univ x) (subset_univ A) hxA hsA
  have hPμ : μ P = μ A := measure_insert_null_point μ hxzero A
  have hPlo : two ≤ μ P := hPμ ▸ hAlo
  have hQlo : two ≤ μ Q := by
    apply hin.le.trans (measure_mono ?_)
    intro z hz
    rcases hz with rfl | hz
    · exact ⟨mem_univ _, hxA⟩
    · exact ⟨mem_univ _, fun ha => hz.2.ne'
        (RealTree.mem_segment_iff_gromovProduct_eq_zero.mp (hAD ha).1.2)⟩
  have ⟨hPtight, _, _⟩ := hs.mass_tight μ σ hfin hσ hxzero
    (hmass _ hs.left_subtree hPlo) (hmass _ hs.right_subtree hQlo)
  have hPexact : μ P = two := by
    apply le_antisymm ?_ hPlo
    apply le_of_not_gt
    intro hlarge
    obtain ⟨U, V, hUV, hdis, hUsat, _, hUμ, hVμ⟩ := hAsplit (hPμ ▸ hlarge)
    have hUA : U ⊆ A := hUV ▸ subset_union_left
    have hVA : V ⊆ A := hUV ▸ subset_union_right
    have hUP : U ⊆ P := hUA.trans (subset_insert _ _)
    have hUx : x ∉ U := fun hu => hxA (hUA hu)
    have hsU : PointSplit P x (insert x U) (P \ U) := split_saturated hs.left_subtree
      (mem_insert x A) hUP hUx (fun _ _ hy _ hgp => hUsat hy (mem_univ _) hgp)
    have hrem : P \ U = insert x V := by
      ext z
      constructor
      · rintro ⟨he | ha, hnU⟩
        · exact Or.inl he
        · have hv : z ∈ U ∪ V := hUV.symm ▸ ha
          exact Or.inr (hv.resolve_left hnU)
      · rintro (he | hv)
        · exact ⟨Or.inl he, he.symm ▸ hUx⟩
        · exact ⟨Or.inr (hVA hv), fun hu => Set.disjoint_left.mp hdis hu hv⟩
    refine hforbid P x _ _ hsU hPtight hlarge ?_ ?_
    · rwa [measure_insert_null_point μ hxzero]
    · rwa [hrem, measure_insert_null_point μ hxzero]
  refine ⟨P, hs.left_subtree, mem_insert x A, ?_, hPexact, hPtight.trans hPexact⟩
  intro z hz
  rcases hz with rfl | hz
  · exact ⟨mem_univ _, RealTree.right_mem_segment r _⟩
  · exact (hAD hz).1

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem segment_halves_inter {a b m : X} (hm : m ∈ segment a b) :
    segment a m ∩ segment m b = {m} := by
  ext z
  constructor
  · rintro ⟨ha, hb⟩
    change z = m
    have h₀ := mem_segment_iff.mp hm
    have h₁ := mem_segment_iff.mp ha
    have h₂ := mem_segment_iff.mp hb
    have hpos : 0 ≤ dist z m := dist_nonneg
    exact dist_eq_zero.mp (by linarith [dist_triangle a z b, dist_comm z m, hpos])
  · intro hm
    have he : z = m := hm
    subst z
    exact ⟨RealTree.right_mem_segment a m, RealTree.left_mem_segment m b⟩

private theorem impossible_tight_interval_with_small_subtree
    (h : TreeMetric X) (σ : Measure X) (hforbid : HasForbiddenTightSplit σ)
    {a b x : X} (hab : dist a b = 2) {G : Set X} (hG : CompactSubtree G)
    (hi : G ∩ segment a b = {x})
    (hGpos : 0 < RealTree.lengthMeasure X G)
    (hGsmall : RealTree.lengthMeasure X G < ENNReal.ofReal 1)
    (htight : σ (segment a b ∪ G) = RealTree.lengthMeasure X (segment a b ∪ G)) : False := by
  let μ := RealTree.lengthMeasure X
  have hx : x ∈ G ∩ segment a b := by rw [hi]; exact mem_singleton _
  have htree := (treeMetric_iff X).mp h
  obtain ⟨m, ham, hmb⟩ := h.2 a b
  have hm : m ∈ segment a b := mem_segment_iff.mpr (by linarith)
  have hlen : ENNReal.ofReal 2 < μ (segment a b ∪ G) := by
    have hv := measure_union_add_inter (μ := μ) (segment a b)
      hG.compact.isClosed.measurableSet
    rw [inter_comm, hi, skeletal_length_singleton h, add_zero,
      RealTree.lengthMeasure_segment h.1 (htree a b).1, hab] at hv
    rw [hv]
    simpa only [add_zero] using
      (ENNReal.add_lt_add_iff_left (ENNReal.ofReal_ne_top (r := 2))).mpr hGpos
  have hcase {a b : X} (ha : dist a m = 1) (hb : dist m b = 1)
      (hm : m ∈ segment a b) (hi : G ∩ segment a b = {x})
      (htight : σ (segment a b ∪ G) = μ (segment a b ∪ G))
      (hlen : ENNReal.ofReal 2 < μ (segment a b ∪ G))
      (hxA : x ∈ segment a m) : False := by
    let A := segment a m
    let C := segment m b
    have hAc : CompactSubtree A :=
      ⟨compact_metricSegment h a m, fun _ hs _ ht => segment_subset_of_endpoints_in_segment h hs ht⟩
    have hCc : CompactSubtree C :=
      ⟨compact_metricSegment h m b, fun _ hs _ ht => segment_subset_of_endpoints_in_segment h hs ht⟩
    have hAC : A ∪ C = segment a b := (segment_eq_union_of_mem h.1 hm).symm
    have hAseg : A ⊆ segment a b := hAC ▸ subset_union_left
    have hCseg : C ⊆ segment a b := hAC ▸ subset_union_right
    have hAvG : (A ∪ G) ∩ C = {m} := by
      ext z
      constructor
      · rintro ⟨hzA | hzG, hzC⟩
        · exact Set.mem_singleton_iff.mp ((segment_halves_inter hm) ▸
            (show z ∈ A ∩ C from ⟨hzA, hzC⟩))
        · have hzx : z ∈ ({x} : Set X) := hi ▸ (show z ∈ G ∩ segment a b from ⟨hzG, hCseg hzC⟩)
          have hz : z = x := hzx
          have hzA : z ∈ A := hz.symm ▸ hxA
          exact (segment_halves_inter hm) ▸ (show z ∈ A ∩ C from ⟨hzA, hzC⟩)
      · intro hz
        have he : z = m := hz
        subst z
        exact ⟨Or.inl (RealTree.right_mem_segment a m), RealTree.left_mem_segment m b⟩
    have hcut : PointSplit (segment a b ∪ G) m (A ∪ G) C :=
      ⟨by rw [union_right_comm, hAC], hAvG, hAc.union_of_mem hG h.1 hxA hx.1, hCc⟩
    have hinter : A ∩ G = {x} := by
      apply Subset.antisymm ?_ ?_
      · exact fun _ hz => hi ▸ (show _ ∈ G ∩ segment a b from ⟨hz.2, hAseg hz.1⟩)
      · intro z hz
        have he : z = x := hz
        subst z
        exact ⟨hxA, hx.1⟩
    have hv := measure_union_add_inter (μ := μ) A hG.compact.isClosed.measurableSet
    have hAmeasure : μ A = ENNReal.ofReal 1 := by
      change μ (segment a m) = _
      rw [RealTree.lengthMeasure_segment h.1 (htree a m).1, ha]
    have hCmeasure : μ C = ENNReal.ofReal 1 := by
      change μ (segment m b) = _
      rw [RealTree.lengthMeasure_segment h.1 (htree m b).1, hb]
    rw [hinter, skeletal_length_singleton h, add_zero, hAmeasure] at hv
    refine hforbid _ _ _ _ hcut htight hlen ?_ ?_
    · rw [hv, show ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal 1 + ENNReal.ofReal 1 by norm_num]
      exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr hGsmall
    · rw [hCmeasure]
      norm_num
  have hxparts := hx.2
  rw [segment_eq_union_of_mem h.1 hm] at hxparts
  have ha : dist a m = 1 := by linarith
  have hb : dist m b = 1 := by linarith
  rcases hxparts with hxA | hxB
  · exact hcase ha hb hm hi htight hlen hxA
  · rw [segment_comm a b] at hi htight hlen
    exact hcase (dist_comm b m ▸ hb) (dist_comm m a ▸ ha)
      (segment_comm a b ▸ hm) hi htight hlen (segment_comm m b ▸ hxB)

private theorem descendant_shell_pos (h : TreeMetric X) {r x y : X}
    (hy : y ∈ segment r x) (hyne : y ≠ x) :
    0 < RealTree.lengthMeasure X
      (insert x (descendants (univ : Set X) r y \ descendants univ r x)) := by
  let G := insert x (descendants (univ : Set X) r y \ descendants univ r x)
  have hsegG : segment y x ⊆ G := by
    intro p hp
    by_cases hpx : p = x
    · exact Or.inl hpx
    · right
      refine ⟨⟨mem_univ _, subsegment_left hy hp⟩, ?_⟩
      intro hq
      have h₁ := mem_segment_iff.mp hq.2
      have h₂ := mem_segment_iff.mp (subsegment_right hy hp)
      exact hpx (dist_eq_zero.mp (by linarith [dist_comm p x, dist_nonneg (x := p) (y := x)]))
  apply lt_of_lt_of_le ?_ (measure_mono hsegG)
  rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h y x).1]
  exact ENNReal.ofReal_pos.mpr (dist_pos.mpr hyne)

/-- In the strict-contact regime, a tight compact real tree has a point where
every direction has skeletal length at most two. The mass bound and the
forbidden tight split are the two inputs from the price inequalities. -/
theorem exists_rigidity_hub [Nonempty X] (h : TreeMetric X) (σ : Measure X)
    (hmass : HasMassBoundAboveTwo σ) (hforbid : HasForbiddenTightSplit σ)
    (hprice : ∀ c : X, ∀ r : ℝ, 0 < r → r < 1 → σ (closedBall c r) ≤ ENNReal.ofReal (1 + r))
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (htight : σ univ = RealTree.lengthMeasure X univ)
    (hL : ENNReal.ofReal 2 ≤ RealTree.lengthMeasure X univ) :
    ∃ x : X, ∀ z : X, RealTree.lengthMeasure X (treeDirection univ x z) ≤ ENNReal.ofReal 2 := by
  let μ := RealTree.lengthMeasure X
  let two := ENNReal.ofReal 2
  have hf (S : Set X) : μ S ≠ ∞ :=
    ((measure_mono (subset_univ S)).trans_lt hfin.lt_top).ne
  obtain ⟨r⟩ := ‹Nonempty X›
  obtain ⟨x, _, hxb, hmax₀⟩ := exists_deepest_descendants μ isCompact_univ hfin (mem_univ r) hL
  have hmax (p : X) (hp : dist r x < dist r p) :
      μ (descendants univ r p) < two :=
    lt_of_not_ge (fun hh => hp.not_ge (hmax₀ p (mem_univ p) hh))
  refine ⟨x, ?_⟩
  intro z
  apply le_of_not_gt
  intro hbad
  have hz : z ≠ x := by
    intro he
    subst z
    have he : treeDirection (univ : Set X) x x = ∅ := by
      ext p
      simp [treeDirection, gromovProduct_self_left]
    rw [he, measure_empty] at hbad
    exact not_lt_zero hbad
  have hnotforw : x ∉ segment r z := by
    intro hforw
    exact hbad.not_ge (measure_treeDirection_le_of_deepest h μ
      (fun _ _ _ _ => subset_univ _) (mem_univ x) (mem_univ z) hz hforw
      (fun p _ hp => hmax p hp))
  have hrg : 0 < gromovProduct x r z := by
    apply lt_of_le_of_ne (gromovProduct_nonneg ..)
    exact fun he => hnotforw (RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr he.symm)
  have hIeq : treeDirection (univ : Set X) x z = treeDirection univ x r := by
    ext p
    constructor
    · exact fun hp => ⟨hp.1, same_direction_trans h.1 hrg hp.2⟩
    · exact fun hp => ⟨hp.1, same_direction_trans h.1 (gromovProduct_comm x r z ▸ hrg) hp.2⟩
  let I := insert x (treeDirection (univ : Set X) x r)
  let D := descendants (univ : Set X) r x
  have hIbad : two < μ I :=
    (hIeq ▸ hbad).trans_le (measure_mono (subset_insert _ _))
  have hxne : x ≠ r := by
    intro he
    rw [he, gromovProduct_self_left] at hrg
    exact (lt_irrefl _) hrg
  have huniv : CompactSubtree (univ : Set X) := ⟨isCompact_univ, fun _ _ _ _ => subset_univ _⟩
  have hsx : PointSplit univ x I D := split_descendants h.1 huniv (mem_univ x)
  have hxzero := skeletal_length_singleton h x
  have ⟨_, hDtight, hxσzero⟩ := hsx.mass_tight μ σ hfin htight hxzero
    (hmass I hsx.left_subtree hIbad.le) (hmass D hsx.right_subtree hxb)
  have hIreal := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0 : ℝ) ≤ 2) (hf I)).mp hIbad
  let δ := min (1 : ℝ) ((μ I).toReal - 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδI : δ ≤ (μ I).toReal - 2 := min_le_right _ _
  have hδμ : μ D < μ D + ENNReal.ofReal δ := by
    simpa only [add_zero] using
      (ENNReal.add_lt_add_iff_left (hf D)).mpr (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨y, hy, hyne, hyNear⟩ := exists_nearby_ancestor_of_desc_mass_lt h μ isClosed_univ hfin hxne hδμ
  let J := insert y (treeDirection (univ : Set X) y r)
  let E := descendants (univ : Set X) r y
  let G := insert x (E \ D)
  have hsy : PointSplit univ y J E := split_descendants h.1 huniv (mem_univ y)
  have hsg : PointSplit E x G D := split_descendant_shell h.1 huniv (mem_univ r) (mem_univ x) hy
  have hEadd : μ E = μ G + μ D := hsg.mass_add μ hxzero
  have hGδ : μ G < ENNReal.ofReal δ := (ENNReal.add_lt_add_iff_right (hf D)).mp (calc
    μ G + μ D = μ E := hEadd.symm
    _ < μ D + ENNReal.ofReal δ := hyNear
    _ = ENNReal.ofReal δ + μ D := add_comm _ _)
  have hJadd : μ J + μ G = μ I := (ENNReal.add_left_inj (hf D)).mp (calc
    μ J + μ G + μ D = μ J + μ E := by rw [hEadd, add_assoc]
    _ = μ univ := (hsy.mass_add μ (skeletal_length_singleton h y)).symm
    _ = μ I + μ D := hsx.mass_add μ hxzero)
  have hJreal : (μ J).toReal + (μ G).toReal = (μ I).toReal := by
    rw [← ENNReal.toReal_add (hf J) (hf G), hJadd]
  have hJlo : two ≤ μ J := (ENNReal.ofReal_le_iff_le_toReal (hf J)).mpr
    (by linarith [ENNReal.toReal_lt_of_lt_ofReal hGδ])
  have hElo : two ≤ μ E := hxb.trans (measure_mono (descendants_antitone_along hy))
  have ⟨_, hEtight, _⟩ := hsy.mass_tight μ σ hfin htight (skeletal_length_singleton h y)
    (hmass J hsy.left_subtree hJlo) (hmass E hsy.right_subtree hElo)
  have hGtight : σ G = μ G := (ENNReal.add_left_inj (hf D)).mp (calc
    σ G + μ D = σ E := by rw [← hDtight]; exact (hsg.mass_add σ hxσzero).symm
    _ = μ E := hEtight
    _ = μ G + μ D := hEadd)
  obtain ⟨P, hP, hxP, hPD, hPμ, hPσ⟩ :=
    exists_tight_length_two_at_deepest h σ hmass hforbid hfin htight hxb hmax hIbad
  obtain ⟨a, b, he, hab⟩ := tight_length_two_is_segment h σ hP.compact ⟨x, hxP⟩ hP.convex
    hPμ hPσ hprice
  have hi : G ∩ P = {x} := by
    apply Subset.antisymm ?_ ?_
    · exact fun p hp => hsg.inter_eq ▸ (show p ∈ G ∩ D from ⟨hp.1, hPD hp.2⟩)
    · intro p hp
      have he : p = x := hp
      subst p
      exact ⟨mem_insert _ _, hxP⟩
  have hsum (ν : Measure X) (hxν : ν {x} = 0) : ν (P ∪ G) = ν P + ν G := by
    have hh := measure_union_add_inter (μ := ν) P hsg.left_subtree.compact.isClosed.measurableSet
    rwa [inter_comm, hi, hxν, add_zero] at hh
  have hPG : σ (P ∪ G) = μ (P ∪ G) := by
    rw [hsum σ hxσzero, hsum μ hxzero, hGtight, hPσ, hPμ]
  rw [he] at hi hPG
  exact impossible_tight_interval_with_small_subtree h σ hforbid hab hsg.left_subtree hi
    (descendant_shell_pos h hy hyne) (hGδ.trans_le (ENNReal.ofReal_le_ofReal hδ₁)) hPG

/-- At a hub of a tight tree of length at least eight, every closed branch is tight
and the hub carries no mass. -/
theorem tight_rigidity_branches (h : TreeMetric X) (σ : Measure X)
    (hmass : HasMassBoundAboveTwo σ) (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (htight : σ univ = RealTree.lengthMeasure X univ)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    {x : X} (hhub : ∀ z, RealTree.lengthMeasure X (treeDirection univ x z) ≤ ENNReal.ofReal 2) :
    σ {x} = 0 ∧
      ∀ z, σ (insert x (treeDirection univ x z)) = RealTree.lengthMeasure X
        (insert x (treeDirection univ x z)) := by
  let μ := RealTree.lengthMeasure X
  let two := ENNReal.ofReal 2
  let four := ENNReal.ofReal 4
  let six := ENNReal.ofReal 6
  have hf (S : Set X) : μ S ≠ ∞ :=
    ((measure_mono (subset_univ S)).trans_lt hfin.lt_top).ne
  have htwo' : two ≤ six := ENNReal.ofReal_le_ofReal (by norm_num)
  have hfour' : four ≤ six := ENNReal.ofReal_le_ofReal (by norm_num)
  have hfour_eq : two + two = four := by
    change ENNReal.ofReal (2 : ℝ) + ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal 4
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsix_eq : four + two = six := by
    change ENNReal.ofReal (4 : ℝ) + ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal 6
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have height_eq : six + two = ENNReal.ofReal 8 := by
    change ENNReal.ofReal (6 : ℝ) + ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal 8
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hxzero := skeletal_length_singleton h x
  have remainder_mass {P Q : Set X} (split : PointSplit univ x P Q) (hP : μ P ≤ six) :
      two ≤ μ Q := by
    apply le_of_not_gt
    intro hQ
    have hlt : μ P + μ Q < six + two := ENNReal.add_lt_add_of_le_of_lt (hf P) hP hQ
    rw [← split.mass_add μ hxzero, height_eq] at hlt
    exact hlt.not_ge hL
  have huniv : CompactSubtree (univ : Set X) := ⟨isCompact_univ, fun _ _ _ _ => subset_univ _⟩
  have one (z : X) : σ {x} = 0 ∧ σ (insert x (treeDirection univ x z)) =
      μ (insert x (treeDirection univ x z)) := by
    let U := treeDirection (univ : Set X) x z
    let T := insert x U
    let D := (univ \ U) \ {x}
    have hUx : x ∉ U := fun hp => hp.2.ne' (gromovProduct_self_right ..)
    have hUsat : directionSaturated univ x U := fun _ _ hp hq hr =>
      ⟨hq, same_direction_trans h.1 hp.2 hr⟩
    have hsU : PointSplit univ x T (univ \ U) :=
      split_saturated huniv (mem_univ x) (subset_univ _) hUx hUsat
    have hTμ : μ T ≤ two := (measure_insert_null_point μ hxzero U).trans_le (hhub z)
    have hDlo : two ≤ μ D := by
      change two ≤ μ ((univ \ U) \ {x})
      rw [measure_sdiff_null hxzero]
      exact remainder_mass hsU (hTμ.trans htwo')
    have hDmeas : MeasurableSet D := hsU.right_subtree.compact.isClosed.measurableSet.diff
      (measurableSet_singleton x)
    have hDsat : directionSaturated univ x D := by
      intro a b ha hb hab
      refine ⟨⟨hb, ?_⟩, ?_⟩
      · intro hbU
        exact ha.1.2 (hUsat hbU (mem_univ a) (gromovProduct_comm x a b ▸ hab))
      · intro he
        change b = x at he
        rw [he, gromovProduct_self_right] at hab
        exact (lt_irrefl _) hab
    obtain ⟨A, hAD, hsA, hAlo, hAhi, _⟩ := exists_bounded_direction_selection h.1 μ hfin
      hDmeas (fun he => he.2 rfl) (subset_univ D) hDsat hDlo (fun y _ => hhub y)
    let P := insert x A
    let R := A ∪ U
    let P' := insert x R
    have hxA : x ∉ A := fun ha => (hAD ha).2 rfl
    have hxR : x ∉ R := fun hr => hr.elim hxA hUx
    have hsR : directionSaturated univ x R := by
      intro a b ha hb hgp
      exact ha.elim (fun ha => Or.inl (hsA ha hb hgp)) (fun hu => Or.inr (hUsat hu hb hgp))
    have hsP : PointSplit univ x P (univ \ A) :=
      split_saturated huniv (mem_univ x) (subset_univ _) hxA hsA
    have hsP' : PointSplit univ x P' (univ \ R) :=
      split_saturated huniv (mem_univ x) (subset_univ _) hxR hsR
    have hPμ : μ P = μ A := measure_insert_null_point μ hxzero A
    have hPlo : two ≤ μ P := hPμ ▸ hAlo
    have hPhi : μ P ≤ four := hPμ ▸ (hAhi.trans_eq hfour_eq)
    have hP'eq : P' = P ∪ T := by
      ext a
      simp [P', P, T, R, or_assoc]
    have hiPT : P ∩ T = {x} := by
      ext a
      constructor
      · rintro ⟨ha | ha, ht⟩
        · exact ha
        · exact ht.elim id (fun hu => ((hAD ha).1.2 hu).elim)
      · intro ha
        have he : a = x := ha
        subst a
        exact ⟨mem_insert _ _, mem_insert _ _⟩
    have hsum (ν : Measure X) (hxν : ν {x} = 0) : ν P' = ν P + ν T := by
      have hh := measure_union_add_inter (μ := ν) P hsU.left_subtree.compact.isClosed.measurableSet
      rwa [← hP'eq, hiPT, hxν, add_zero] at hh
    have hP'lo : two ≤ μ P' := hPlo.trans (measure_mono (hP'eq.symm ▸ subset_union_left : P ⊆ P'))
    have hP'hi : μ P' ≤ six :=
      (hsum μ hxzero).trans_le ((add_le_add hPhi hTμ).trans_eq hsix_eq)
    have ⟨hPσ, _, hxσ⟩ := hsP.mass_tight μ σ hfin htight hxzero
      (hmass P hsP.left_subtree hPlo)
      (hmass _ hsP.right_subtree (remainder_mass hsP (hPhi.trans hfour')))
    have ⟨hP'σ, _, _⟩ := hsP'.mass_tight μ σ hfin htight hxzero
      (hmass P' hsP'.left_subtree hP'lo)
      (hmass _ hsP'.right_subtree (remainder_mass hsP' hP'hi))
    rw [hsum σ hxσ, hsum μ hxzero, hPσ] at hP'σ
    exact ⟨hxσ, (ENNReal.add_right_inj (hf P)).mp hP'σ⟩
  exact ⟨(one x).1, fun z => (one z).2⟩

end Burning

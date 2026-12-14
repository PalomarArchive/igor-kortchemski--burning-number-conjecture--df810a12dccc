module

public import Burning.Explicit.CoreArcGeometry
import Burning.Geometry.BranchCounts
import Burning.Geometry.TerminalBranches

public section

namespace Burning.ExteriorDirectionGroup

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Take the indicated open directions inside the subtree, with their
common root included once. -/
def rootedGroup (S : Set X) (v : X) (J : Finset (Set X)) : Set X :=
  {v} ∪ ⋃ D ∈ J, S ∩ D

omit [CompactSpace X] [MetricSpace X] in
theorem mem_rootedGroup_iff {S : Set X} {v x : X} {J : Finset (Set X)} :
    x ∈ rootedGroup S v J ↔ x = v ∨ ∃ D ∈ J, x ∈ S ∧ x ∈ D := by
  simp [rootedGroup]
  tauto

omit [CompactSpace X] [MetricSpace X] in
private theorem rootedGroup_subset {S : Set X} {v : X} (hv : v ∈ S)
    {J : Finset (Set X)} : rootedGroup S v J ⊆ S := by
  intro x hx
  rcases mem_rootedGroup_iff.mp hx with rfl | ⟨_, _, hxS, _⟩
  · exact hv
  · exact hxS

private theorem rootedGroup_compact (h : TreeMetric X)
    {S : Set X} {v : X} {J : Finset (Set X)} (hS : IsCompact S)
    (hJ : ∀ D ∈ J, ∃ a : X, a ≠ v ∧ D = openTreeDirection v a) :
    IsCompact (rootedGroup S v J) := by
  have heq : rootedGroup S v J = {v} ∪ ⋃ D : J, S ∩ insert v (D : Set X) := by
    ext x
    constructor
    · intro hx
      rcases mem_rootedGroup_iff.mp hx with rfl | ⟨D, hD, hxS, hxD⟩
      · exact Or.inl rfl
      · exact Or.inr (mem_iUnion.mpr ⟨⟨D, hD⟩, hxS, mem_insert_of_mem _ hxD⟩)
    · rintro (rfl | hx)
      · exact mem_rootedGroup_iff.mpr (Or.inl rfl)
      · obtain ⟨D, hxS, hx⟩ := mem_iUnion.mp hx
        rcases mem_insert_iff.mp hx with rfl | hx
        · exact mem_rootedGroup_iff.mpr (Or.inl rfl)
        · exact mem_rootedGroup_iff.mpr (Or.inr ⟨D, D.property, hxS, hx⟩)
  rw [heq]
  refine isCompact_singleton.union (isCompact_iUnion fun D : J => ?_)
  obtain ⟨a, hav, he⟩ := hJ D D.property
  rw [he, ← closure_treeDirection h hav]
  exact hS.inter_right isClosed_closure

omit [CompactSpace X] in
private theorem rootedGroup_segment_closed (h : TreeMetric X)
    {S : Set X} {v : X} {J : Finset (Set X)} (hv : v ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hJ : ∀ D ∈ J, ∃ a : X, a ≠ v ∧ D = openTreeDirection v a) :
    ∀ a ∈ rootedGroup S v J, ∀ b ∈ rootedGroup S v J, segment a b ⊆ rootedGroup S v J := by
  have hleg (p : X) (hp : p ∈ rootedGroup S v J) : segment v p ⊆ rootedGroup S v J := by
    intro x hx
    rcases mem_rootedGroup_iff.mp hp with rfl | ⟨D, hD, hpS, hpD⟩
    · rw [segment_self_eq_singleton] at hx
      exact mem_rootedGroup_iff.mpr (Or.inl (mem_singleton_iff.mp hx))
    · obtain ⟨a, _, he⟩ := hJ D hD
      rw [he] at hpD
      have hxbranch := segment_subset_closedTreeDirection h.1
        (mem_insert v (openTreeDirection v a)) (mem_insert_of_mem v hpD) hx
      rcases mem_insert_iff.mp hxbranch with rfl | hxD
      · exact mem_rootedGroup_iff.mpr (Or.inl rfl)
      · exact mem_rootedGroup_iff.mpr (Or.inr ⟨D, hD, hS _ hv _ hpS hx, he.symm ▸ hxD⟩)
  intro a ha b hb x hx
  rcases segment_subset_union_segments h.1 a b v hx with hx | hx
  · rw [segment_comm a v] at hx
    exact hleg a ha hx
  · exact hleg b hb hx

omit [CompactSpace X] [MetricSpace X] in
private theorem rootedGroup_union {S : Set X} {v : X}
    [DecidableEq (Set X)] (J K : Finset (Set X)) :
    rootedGroup S v J ∪ rootedGroup S v K = rootedGroup S v (J ∪ K) := by
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    · rcases mem_rootedGroup_iff.mp hx with he | ⟨D, hD, hxS, hxD⟩
      · exact mem_rootedGroup_iff.mpr (Or.inl he)
      · exact mem_rootedGroup_iff.mpr (Or.inr ⟨D, Finset.mem_union_left _ hD, hxS, hxD⟩)
    · rcases mem_rootedGroup_iff.mp hx with he | ⟨D, hD, hxS, hxD⟩
      · exact mem_rootedGroup_iff.mpr (Or.inl he)
      · exact mem_rootedGroup_iff.mpr (Or.inr ⟨D, Finset.mem_union_right _ hD, hxS, hxD⟩)
  · intro hx
    rcases mem_rootedGroup_iff.mp hx with he | ⟨D, hD, hxS, hxD⟩
    · exact Or.inl (mem_rootedGroup_iff.mpr (Or.inl he))
    · rcases Finset.mem_union.mp hD with hD | hD
      · exact Or.inl (mem_rootedGroup_iff.mpr (Or.inr ⟨D, hD, hxS, hxD⟩))
      · exact Or.inr (mem_rootedGroup_iff.mpr (Or.inr ⟨D, hD, hxS, hxD⟩))

omit [CompactSpace X] in
private theorem represented_directions_cover (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) {v : X} (hv : v ∈ span x) :
    ∃ D : Finset (Set X),
      (∀ U ∈ D, ∃ a ∈ span x, a ≠ v ∧ U = openTreeDirection v a) ∧
      rootedGroup (span x) v D = span x := by
  classical
  let D := (Finset.univ.filter fun i => x i ≠ v).image fun i => openTreeDirection v (x i)
  refine ⟨D, ?_, (rootedGroup_subset hv).antisymm ?_⟩
  · intro U hU
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨x i, RealTree.sample_mem_span x i, (Finset.mem_filter.mp hi).2, rfl⟩
  · intro y hy
    by_cases hyv : y = v
    · exact mem_rootedGroup_iff.mpr (Or.inl hyv)
    obtain ⟨i, j, hij⟩ := mem_iUnion₂.mp hy
    have hside (k : Fin n) (hk : y ∈ segment v (x k)) :
        y ∈ rootedGroup (span x) v D := by
      have hkne : x k ≠ v := by
        intro he
        rw [he, segment_self_eq_singleton] at hk
        exact hyv (mem_singleton_iff.mp hk)
      have hdir : openTreeDirection v (x k) ∈ D :=
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩, rfl⟩
      have he := openTreeDirection_eq_of_mem_segment h.1 hk hyv
      exact mem_rootedGroup_iff.mpr (Or.inr ⟨_, hdir, hy, he.symm ▸ mem_own_treeDirection hyv⟩)
    exact (CappedTerminalSites.segment_mem_from_root_to_one_side h.1 (root := v) hij).elim
      (hside i) (hside j)

variable [MeasurableSpace X] [BorelSpace X]

private noncomputable def directionLength (S D : Set X) : ℝ :=
  (RealTree.lengthMeasure X (S ∩ D)).toReal

private theorem rootedGroup_length (h : TreeMetric X)
    {S : Set X} {v : X} {J : Finset (Set X)} (hS : IsCompact S)
    (hfin : RealTree.lengthMeasure X S ≠ ∞)
    (hJ : ∀ D ∈ J, ∃ a : X, a ≠ v ∧ D = openTreeDirection v a) :
    (RealTree.lengthMeasure X (rootedGroup S v J)).toReal = ∑ D ∈ J, directionLength S D := by
  have hdis : Set.PairwiseDisjoint (J : Set (Set X)) (fun D => S ∩ D) := by
    intro D hD E hE hne
    obtain ⟨a, _, ha⟩ := hJ D hD
    obtain ⟨b, _, hb⟩ := hJ E hE
    apply Disjoint.mono inter_subset_right inter_subset_right
    rw [ha, hb]
    exact treeDirection_disjoint_of_ne h.1 (fun he => hne (ha.trans (he.trans hb.symm)))
  have hm (D : Set X) (hD : D ∈ J) : MeasurableSet (S ∩ D) := by
    obtain ⟨a, _, ha⟩ := hJ D hD
    rw [ha]
    exact hS.isClosed.measurableSet.inter (isOpen_treeDirection v a).measurableSet
  have hroot : Disjoint ({v} : Set X) (⋃ D ∈ J, S ∩ D) := by
    refine disjoint_left.mpr fun p hp hpJ => ?_
    obtain ⟨D, hpJ⟩ := mem_iUnion.mp hpJ
    obtain ⟨hD, _, hpD⟩ := mem_iUnion.mp hpJ
    obtain ⟨a, _, ha⟩ := hJ D hD
    rw [ha, mem_singleton_iff.mp hp] at hpD
    exact root_notMem_treeDirection v a hpD
  rw [rootedGroup, measure_union hroot (J.measurableSet_biUnion hm),
    skeletal_length_singleton h v, zero_add, measure_biUnion_finset hdis hm]
  exact ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)

/-- A collection of exterior directions barely reaching the threshold, with the
two sides of the split used for the covering argument. -/
structure ShortExteriorGroup (S : Set X) (v w : X) (σ : Measure X) (η δ : ℝ) where
  directions : Finset (Set X)
  carrier : Set X
  left : Set X
  right : Set X
  directions_rep : ∀ D ∈ directions, ∃ a ∈ S, a ≠ v ∧ D = openTreeDirection v a
  carrier_eq : carrier = rootedGroup S v directions
  carrier_exterior : carrier ⊆ S \ treeDirection S v w
  carrier_subtree : CompactSubtree carrier
  split : PointSplit carrier v left right
  length_lower : 2 - 75 * η ≤ (RealTree.lengthMeasure X carrier).toReal
  length_upper : (RealTree.lengthMeasure X carrier).toReal < 4
  left_length : (RealTree.lengthMeasure X left).toReal < 2 - 75 * η
  right_length : (RealTree.lengthMeasure X right).toReal < 2 - 75 * η
  mass_lower : (RealTree.lengthMeasure X carrier).toReal - δ ≤ (σ carrier).toReal

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem rootedGroup_inter_of_disjoint (h : TreeMetric X)
    {S : Set X} {v : X} {J K : Finset (Set X)} (hJK : Disjoint J K)
    (hJ : ∀ D ∈ J, ∃ a : X, a ≠ v ∧ D = openTreeDirection v a)
    (hK : ∀ D ∈ K, ∃ a : X, a ≠ v ∧ D = openTreeDirection v a) :
    rootedGroup S v J ∩ rootedGroup S v K = {v} := by
  ext y
  constructor
  · intro hy
    rcases mem_rootedGroup_iff.mp hy.1 with h | ⟨D, hD, _, hyD⟩
    · exact mem_singleton_iff.mpr h
    rcases mem_rootedGroup_iff.mp hy.2 with he | ⟨E, hE, _, hyE⟩
    · exact mem_singleton_iff.mpr he
    obtain ⟨a, _, ha⟩ := hJ D hD
    obtain ⟨b, _, hb⟩ := hK E hE
    have hne : openTreeDirection v a ≠ openTreeDirection v b := by
      intro he
      have hDE := ha.trans (he.trans hb.symm)
      exact Finset.disjoint_left.mp hJK hD (hDE.symm ▸ hE)
    exact (disjoint_left.mp (treeDirection_disjoint_of_ne h.1 hne)
      (ha ▸ hyD) (hb ▸ hyE)).elim
  · intro hy
    have he := mem_singleton_iff.mp hy
    exact ⟨mem_rootedGroup_iff.mpr (Or.inl he), mem_rootedGroup_iff.mpr (Or.inl he)⟩

/-- If each exterior direction is shorter than `2 - 160 * η`, an exterior
subtree of length in `[2 - 75 * η, 4)` has deficit at most `δ`. It splits at its
root into two compact subtrees shorter than `2 - 75 * η`. -/
theorem exists_shortExteriorDirectionGroup (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) {S : Set X} (hSpan : S = span x) (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h8 : 8 < L)
    {v w : X} (hv : v ∈ lengthCore S L) (hw : w ∈ S)
    {η δ : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 100000)
    (σ : Measure X) [IsFiniteMeasure σ] (hsat : L - δ ≤ (σ S).toReal)
    (hbound : CompactSubtreeMassBound S σ)
    (hshort : ∀ a ∈ S, a ≠ v → openTreeDirection v a ≠ openTreeDirection v w →
      (RealTree.lengthMeasure X (treeDirection S v a)).toReal < 2 - 160 * η) :
    Nonempty (ShortExteriorGroup S v w σ η δ) := by
  classical
  let μ := RealTree.lengthMeasure X
  have hfin : μ S ≠ ∞ := by
    change RealTree.lengthMeasure X S ≠ ∞
    rw [hL]
    exact ENNReal.ofReal_ne_top
  obtain ⟨all, hallRep, hall⟩ : ∃ J : Finset (Set X),
      (∀ D ∈ J, ∃ a ∈ S, a ≠ v ∧ D = openTreeDirection v a) ∧
      rootedGroup S v J = S := by
    rw [hSpan]
    apply represented_directions_cover h x
    rw [← hSpan]
    exact hv.1
  let outside := all.filter (· ≠ openTreeDirection v w)
  have hallRep' (D : Set X) (hD : D ∈ all) :
      ∃ a : X, a ≠ v ∧ D = openTreeDirection v a := by
    obtain ⟨a, _, ha, he⟩ := hallRep D hD
    exact ⟨a, ha, he⟩
  have hextRep (D : Set X) (hD : D ∈ outside) :
      ∃ a : X, a ≠ v ∧ D = openTreeDirection v a :=
    hallRep' D (Finset.mem_filter.mp hD).1
  have hext : rootedGroup S v outside = S \ treeDirection S v w := by
    ext y
    constructor
    · intro hy
      rcases mem_rootedGroup_iff.mp hy with he | ⟨D, hD, hyS, hyD⟩
      · subst y
        exact ⟨hv.1, fun hbad => root_notMem_treeDirection v w hbad.2⟩
      · refine ⟨hyS, fun hbad => ?_⟩
        obtain ⟨a, _, he⟩ := hextRep D hD
        have hne : openTreeDirection v a ≠ openTreeDirection v w :=
          fun he' => (Finset.mem_filter.mp hD).2 (he.trans he')
        exact disjoint_left.mp (treeDirection_disjoint_of_ne h.1 hne) (he ▸ hyD) hbad.2
    · rintro ⟨hyS, hyOut⟩
      have hy : y ∈ rootedGroup S v all := hall.symm ▸ hyS
      rcases mem_rootedGroup_iff.mp hy with he | ⟨D, hD, _, hyD⟩
      · exact mem_rootedGroup_iff.mpr (Or.inl he)
      · have hne : D ≠ openTreeDirection v w := by
          intro he
          rw [he] at hyD
          exact hyOut ⟨hyS, hyD⟩
        exact mem_rootedGroup_iff.mpr
          (Or.inr ⟨D, Finset.mem_filter.mpr ⟨hD, hne⟩, hyS, hyD⟩)
  have hext2 : 2 ≤ ∑ D ∈ outside, directionLength S D := by
    rw [← rootedGroup_length h hS hfin hextRep, hext]
    exact CoreArcGeometry.compl_treeDirection_length_ge_two hS hL (by linarith) hv hw
  let P (k : ℕ) := ∃ J : Finset (Set X), J ⊆ outside ∧ J.card = k ∧
    2 - 75 * η ≤ ∑ D ∈ J, directionLength S D
  have hex : ∃ k, P k := ⟨outside.card, outside, Subset.rfl, rfl, by linarith⟩
  obtain ⟨J, hJext, hcard, hJlower⟩ := Nat.find_spec hex
  have hJall : J ⊆ all := fun D hD => (Finset.mem_filter.mp (hJext hD)).1
  have hJrep (D : Set X) (hD : D ∈ J) := hallRep' D (hJall hD)
  have hJnonempty : J.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hJlower
    linarith
  obtain ⟨U, hU⟩ := hJnonempty
  have hUbound : directionLength S U < 2 - 160 * η := by
    obtain ⟨a, haS, ha, he⟩ := hallRep U (hJall hU)
    have hne : openTreeDirection v a ≠ openTreeDirection v w :=
      fun he' => (Finset.mem_filter.mp (hJext hU)).2 (he.trans he')
    rw [directionLength, he]
    exact hshort a haS ha hne
  have hErase : (∑ D ∈ J.erase U, directionLength S D) < 2 - 75 * η := by
    by_contra! hge
    have hmin := Nat.find_min' hex
      ⟨J.erase U, (Finset.erase_subset _ _).trans hJext, rfl, hge⟩
    rw [← hcard, Finset.card_erase_of_mem hU] at hmin
    have hpos := Finset.card_pos.mpr (show J.Nonempty from ⟨U, hU⟩)
    omega
  have hJupper : (∑ D ∈ J, directionLength S D) < 4 := by
    rw [← J.sum_erase_add (directionLength S) hU]
    linarith
  let G := rootedGroup S v J
  let A := rootedGroup S v {U}
  let B := rootedGroup S v (J.erase U)
  have hArep (D : Set X) (hD : D ∈ ({U} : Finset (Set X))) :=
    hJrep D ((Finset.mem_singleton.mp hD).symm ▸ hU)
  have hBrep (D : Set X) (hD : D ∈ J.erase U) := hJrep D (Finset.mem_of_mem_erase hD)
  have subtree {K : Finset (Set X)}
      (hK : ∀ D ∈ K, ∃ a : X, a ≠ v ∧ D = openTreeDirection v a) :
      CompactSubtree (rootedGroup S v K) :=
    ⟨rootedGroup_compact h hS hK, rootedGroup_segment_closed h hv.1 hSconv hK⟩
  have hsplit : PointSplit G v A B := by
    refine ⟨?_, ?_, subtree hArep, subtree hBrep⟩
    · change rootedGroup S v {U} ∪ rootedGroup S v (J.erase U) = rootedGroup S v J
      rw [rootedGroup_union, Finset.singleton_union, Finset.insert_erase hU]
    · apply rootedGroup_inter_of_disjoint h _ hArep hBrep
      exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase U J)
  have hGlen : (μ G).toReal = ∑ D ∈ J, directionLength S D :=
    rootedGroup_length h hS hfin hJrep
  have hAlen : (μ A).toReal = directionLength S U := by
    change (μ (rootedGroup S v {U})).toReal = _
    rw [rootedGroup_length h hS hfin hArep, Finset.sum_singleton]
  have hBlen : (μ B).toReal = ∑ D ∈ J.erase U, directionLength S D :=
    rootedGroup_length h hS hfin hBrep
  have hGext : G ⊆ S \ treeDirection S v w := by
    rw [← hext]
    intro y hy
    rcases mem_rootedGroup_iff.mp hy with he | ⟨D, hD, hyS, hyD⟩
    · exact mem_rootedGroup_iff.mpr (Or.inl he)
    · exact mem_rootedGroup_iff.mpr (Or.inr ⟨D, hJext hD, hyS, hyD⟩)
  let K := all \ J
  let C := rootedGroup S v K
  have hKrep (D : Set X) (hD : D ∈ K) := hallRep' D (Finset.mem_sdiff.mp hD).1
  have hcover : G ∪ C = S := by
    change rootedGroup S v J ∪ rootedGroup S v K = S
    rw [rootedGroup_union, Finset.union_sdiff_of_subset hJall, hall]
  have hClen : (μ C).toReal + (μ G).toReal = L := by
    rw [rootedGroup_length h hS hfin hKrep, hGlen]
    calc
      (∑ D ∈ K, directionLength S D) + ∑ D ∈ J, directionLength S D =
          ∑ D ∈ all, directionLength S D := Finset.sum_sdiff hJall
      _ = L := by
        rw [← rootedGroup_length h hS hfin hallRep', hall, hL,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ L)]
  have hCmass := hbound C (rootedGroup_subset hv.1) (subtree hKrep).compact
    (subtree hKrep).convex (by linarith)
  have hmassUnion : (σ S).toReal ≤ (σ G).toReal + (σ C).toReal := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top σ G, measure_ne_top σ C⟩)
      (measure_union_le (μ := σ) G C)
    rwa [hcover, ENNReal.toReal_add (measure_ne_top σ G) (measure_ne_top σ C)] at hle
  refine ⟨⟨J, G, A, B, fun D hD => hallRep D (hJall hD), rfl, hGext,
    subtree hJrep, hsplit, hGlen.symm ▸ hJlower, hGlen.symm ▸ hJupper,
    ?_, hBlen.symm ▸ hErase, ?_⟩⟩
  · rw [hAlen]
    linarith
  · linarith

end Burning.ExteriorDirectionGroup

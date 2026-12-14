module

public import Burning.TreeDirections

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- A set contains whole directions at a given cut point relative to the ambient subtree. -/
@[expose] def directionSaturated (S : Set X) (x : X) (A : Set X) : Prop :=
  ∀ ⦃y z⦄, y ∈ A → z ∈ S → 0 < gromovProduct x y z → z ∈ A

private theorem isOpen_positive_gromovProduct (x y : X) :
    IsOpen {z | 0 < gromovProduct x y z} := by
  apply isOpen_lt continuous_const
  have hc : Continuous (fun _ : X => dist x y) := continuous_const
  have hx : Continuous (fun z : X => dist x z) := continuous_const.dist continuous_id
  have hy : Continuous (fun z : X => dist y z) := continuous_const.dist continuous_id
  have hg : gromovProduct x y = (fun z => (dist x y + dist x z - dist y z) / 2) :=
    funext fun z => gromovProduct_eq x y z
  rw [hg]
  exact ((hc.add hx).sub hy).div_const (2 : ℝ)

theorem isClosed_insert_of_directionSaturated {S A : Set X} {x : X}
    (hS : IsClosed S) (hx : x ∈ S) (hAS : A ⊆ S) (hA : directionSaturated S x A) :
    IsClosed (insert x A) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases hzS : z ∈ S
  · have hzx : z ≠ x := fun he => hz (Or.inl he)
    have hzA : z ∉ A := fun he => hz (Or.inr he)
    have hzO : z ∈ {y | 0 < gromovProduct x z y} := by
      change 0 < gromovProduct x z z
      rw [gromovProduct_self]
      exact dist_pos.mpr hzx.symm
    apply Filter.mem_of_superset ((isOpen_positive_gromovProduct x z).mem_nhds hzO)
    intro w hw hwA
    rcases hwA with he | hwA
    · change 0 < gromovProduct x z w at hw
      rw [he, gromovProduct_self_right] at hw
      exact (lt_irrefl (0 : ℝ)) hw
    · exact hzA (hA hwA hzS (gromovProduct_comm x z w ▸ hw))
  · exact Filter.mem_of_superset (hS.isOpen_compl.mem_nhds hzS)
      (compl_subset_compl.mpr (insert_subset hx hAS))

theorem segment_subset_insert_of_directionSaturated {S A : Set X} {x : X}
    (hS : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hx : x ∈ S) (hAS : A ⊆ S) (hA : directionSaturated S x A) :
    ∀ a ∈ insert x A, ∀ b ∈ insert x A, segment a b ⊆ insert x A := by
  intro a ha b hb z hz
  have hins : insert x A ⊆ S := insert_subset hx hAS
  have hzS : z ∈ S := hS a (hins ha) b (hins hb) hz
  by_cases hzx : z = x
  · exact Or.inl hzx
  by_cases hzA : z ∈ A
  · exact Or.inr hzA
  have hzero {c : X} (hc : c ∈ insert x A) : gromovProduct x c z = 0 := by
    rcases hc with rfl | hc
    · simp
    exact le_antisymm (le_of_not_gt (fun hp => hzA (hA hc hzS hp))) (gromovProduct_nonneg ..)
  have heA := hzero ha
  have heB := hzero hb
  rw [gromovProduct_eq] at heA heB
  have hz' := mem_segment_iff.mp hz
  have hdist : dist x z = 0 := by
    linarith [dist_triangle a x b, dist_comm a x, dist_comm z b, dist_nonneg (x := x) (y := z)]
  exact (hzx (dist_eq_zero.mp hdist).symm).elim

open Classical in
omit [MetricSpace X] in
private theorem exists_minimal_direction_union {ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ι → Set X) {b : ℝ≥0∞}
    {t : Finset ι} (ht : b ≤ μ (⋃ i ∈ t, A i)) :
    ∃ v ⊆ t, b ≤ μ (⋃ i ∈ v, A i) ∧
      ∀ w ⊆ t, b ≤ μ (⋃ i ∈ w, A i) → v.card ≤ w.card := by
  let candidates := t.powerset.filter fun w => b ≤ μ (⋃ i ∈ w, A i)
  have hne : candidates.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    Finset.Subset.rfl, ht⟩⟩
  obtain ⟨v, hv, hmin⟩ := candidates.exists_min_image Finset.card hne
  obtain ⟨hvt, hvb⟩ := Finset.mem_filter.mp hv
  exact ⟨v, Finset.mem_powerset.mp hvt, hvb, fun w hw hwb =>
    hmin w (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw, hwb⟩)⟩

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Choose whole directions of mass at most the threshold from a measurable region covered
by those directions. A minimal selection of mass strictly above the threshold splits into
two groups whose masses are strictly below it. -/
theorem exists_bounded_direction_selection
    (h4 : RealTree.FourPoint X) (μ : Measure X) {S D : Set X} {x : X}
    (hfinite : μ S ≠ ∞) (hDmeas : MeasurableSet D) (hxD : x ∉ D)
    (hDS : D ⊆ S) (hDsat : directionSaturated S x D) {b : ℝ≥0∞} (hxb : b ≤ μ D)
    (hdir : ∀ y ∈ D, μ (treeDirection S x y) ≤ b) :
    ∃ A ⊆ D, directionSaturated S x A ∧ b ≤ μ A ∧ μ A ≤ b + b ∧
      (b < μ A → ∃ U V : Set X, U ∪ V = A ∧ Disjoint U V ∧
        directionSaturated S x U ∧ directionSaturated S x V ∧ μ U < b ∧ μ V < b) := by
  classical
  by_cases hdb : b = μ D
  · refine ⟨D, Subset.rfl, hDsat, hdb.le, ?_, ?_⟩
    · rw [← hdb]
      exact le_self_add
    · intro hdlt
      exact (hdlt.ne hdb).elim
  have hDb : b < μ D := lt_of_le_of_ne hxb hdb
  let ν := μ.restrict S
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hfinite.lt_top⟩
  have hDb' : b < ν D := by
    rw [Measure.restrict_apply hDmeas, inter_eq_left.mpr hDS]
    exact hDb
  obtain ⟨K, hKD, hK, hbK⟩ := hDmeas.exists_lt_isCompact hDb'
  let U (y : D) : Set X := {z | 0 < gromovProduct x y.val z}
  obtain ⟨t, hKt⟩ := hK.elim_finite_subcover U (fun y => isOpen_positive_gromovProduct x y.val)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hKD hz⟩, by
        change 0 < gromovProduct x z z
        rw [gromovProduct_self]
        have hne : z ≠ x := fun he => hxD (he ▸ hKD hz)
        exact dist_pos.mpr hne.symm⟩)
  let A (y : D) := treeDirection S x y.val
  have hA (y : D) : μ (A y) ≤ b := hdir y.val y.property
  have hKA : K ⊆ ⋃ j ∈ t, A j := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hKt hz)
    exact mem_iUnion₂.mpr ⟨y, hy, hDS (hKD hz), hzy⟩
  have hbA : b ≤ μ (⋃ j ∈ t, A j) :=
    (hbK.trans_le ((Measure.restrict_le_self (μ := μ) (s := S)) K)).le.trans (measure_mono hKA)
  obtain ⟨v, hvt, hvlo, hvmin⟩ := exists_minimal_direction_union μ A hbA
  let C := ⋃ j ∈ v, A j
  have hCsat : directionSaturated S x C := by
    intro y z hy hz hgp
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨i, hi, hz, same_direction_trans h4 hyi.2 hgp⟩
  have hvremove (i : D) (hi : i ∈ v) : μ (⋃ j ∈ v.erase i, A j) < b := by
    apply lt_of_not_ge
    intro herase
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hvmin _ ((Finset.erase_subset _ _).trans hvt) herase)
  have hCunion (i : D) (hi : i ∈ v) :
      A i ∪ (⋃ j ∈ v.erase i, A j) = C := by
    rw [← Finset.set_biUnion_insert, Finset.insert_erase hi]
  refine ⟨C, ?_, hCsat, hvlo, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, _, hzy⟩ := mem_iUnion₂.mp hz
    exact hDsat y.property hzy.1 hzy.2
  · rcases v.eq_empty_or_nonempty with hv | ⟨i, hi⟩
    · simp [C, hv]
    · rw [← hCunion i hi]
      exact (measure_union_le _ _).trans (add_le_add (hA i) (hvremove i hi).le)
  · intro hCb
    obtain ⟨i, hi⟩ : v.Nonempty := by
      rcases v.eq_empty_or_nonempty with hv | hne
      · have hCempty : C = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp hz
          exact (Finset.notMem_empty j) (hv ▸ hj)
        rw [hCempty, measure_empty] at hCb
        exact (not_lt_zero hCb).elim
      · exact hne
    have hAi : A i ⊆ C := fun _ hz => mem_iUnion₂.mpr ⟨i, hi, hz⟩
    refine ⟨A i, C \ A i, ?_, disjoint_sdiff_right, ?_, ?_, ?_, ?_⟩
    · ext z
      constructor
      · exact fun hz => hz.elim (fun h => hAi h) And.left
      · intro hz
        by_cases hzi : z ∈ A i
        · exact Or.inl hzi
        · exact Or.inr ⟨hz, hzi⟩
    · exact fun _ _ hy hz hgp => ⟨hz, same_direction_trans h4 hy.2 hgp⟩
    · intro y z hy hz hgp
      refine ⟨hCsat hy.1 hz hgp, ?_⟩
      intro hzA
      obtain ⟨j, _, hyj⟩ := mem_iUnion₂.mp hy.1
      exact hy.2 ⟨hyj.1, same_direction_trans h4 hzA.2 (gromovProduct_comm x y z ▸ hgp)⟩
    · apply lt_of_le_of_ne (hA i)
      intro hbi
      have hcard : v.card ≤ 1 := by
        have hf : b ≤ μ (⋃ j ∈ ({i} : Finset D), A j) := by
          simpa using hbi.ge
        simpa using hvmin {i} (Finset.singleton_subset_iff.mpr (hvt hi)) hf
      have hv : v = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j hj => Finset.card_le_one.mp hcard j hj i hi⟩
      have hCa : C = A i := by
        apply Subset.antisymm ?_ hAi
        intro z hz
        obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
        rw [hv, Finset.mem_singleton] at hj
        exact hj ▸ hzj
      have hle : μ C ≤ b := hCa.symm ▸ hA i
      exact (hCb.not_ge hle)
    · apply lt_of_le_of_lt (measure_mono ?_) (hvremove i hi)
      intro z hz
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz.1
      have hji : j ≠ i := fun e => hz.2 (e ▸ hzj)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hzj⟩

/-- Choose whole forward directions at a deepest vertex. If their total strictly exceeds
the threshold, the selected directions split into two groups strictly below the threshold. -/
theorem exists_direction_selection
    (h : TreeMetric X) (μ : Measure X) {S : Set X} (hS : IsClosed S)
    (hfinite : μ S ≠ ∞) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {r x : X} (hx : x ∈ S) (hnull : μ {x} = 0) {b : ℝ≥0∞}
    (hxb : b ≤ μ (descendants S r x))
    (hmax : ∀ p ∈ S, dist r x < dist r p → μ (descendants S r p) < b) :
    ∃ A ⊆ descendants S r x \ {x}, directionSaturated S x A ∧ b ≤ μ A ∧ μ A ≤ b + b ∧
      (b < μ A → ∃ U V : Set X, U ∪ V = A ∧ Disjoint U V ∧
        directionSaturated S x U ∧ directionSaturated S x V ∧ μ U < b ∧ μ V < b) := by
  let D := descendants S r x \ {x}
  have hDmeas : MeasurableSet D :=
    (isClosed_descendants hS r x).measurableSet.diff (measurableSet_singleton x)
  have hDsat : directionSaturated S x D := by
    intro y z hy hz hgp
    refine ⟨⟨hz, ancestor_of_same_direction h.1 hy.1.2 hgp⟩, ?_⟩
    intro he
    change z = x at he
    rw [he, gromovProduct_self_right] at hgp
    exact (lt_irrefl (0 : ℝ)) hgp
  have hDlo : b ≤ μ D := by
    change b ≤ μ (descendants S r x \ {x})
    rwa [measure_sdiff_null hnull]
  exact exists_bounded_direction_selection h.1 μ hfinite hDmeas (fun hx => hx.2 rfl)
    (sdiff_subset.trans descendants_subset) hDsat hDlo
    (fun y hy => measure_treeDirection_le_of_deepest h μ hconv hx hy.1.1 hy.2 hy.1.2 hmax)

/-- Cut a compact rooted subtree of finite mass at one point. If each point has mass zero,
the detached subtree has mass between the target and twice the target. -/
theorem exists_subtree_cut
    (h : TreeMetric X) (μ : Measure X) {S : Set X} (hS : IsCompact S)
    (hfinite : μ S ≠ ∞) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {r : X} (hr : r ∈ S) (hnull : ∀ x, μ {x} = 0) {b : ℝ≥0∞} (hb : b ≤ μ S) :
    ∃ (x : X) (P Q : Set X), r ∈ Q ∧ x ∈ P ∧ x ∈ Q ∧ P ∪ Q = S ∧ P ∩ Q = {x} ∧
      IsCompact P ∧ IsCompact Q ∧
      (∀ a ∈ P, ∀ z ∈ P, segment a z ⊆ P) ∧
      (∀ a ∈ Q, ∀ z ∈ Q, segment a z ⊆ Q) ∧
      b ≤ μ P ∧ μ P ≤ b + b ∧ μ S = μ P + μ Q := by
  classical
  obtain ⟨x, hx, hxb, hmax⟩ := exists_deepest_descendants μ hS hfinite hr hb
  have hmax' (y : X) (hy : y ∈ S) (hd : dist r x < dist r y) :
      μ (descendants S r y) < b :=
    lt_of_not_ge (fun hh => hd.not_ge (hmax y hy hh))
  obtain ⟨A, hAD, hAsat, hAlo, hAhi, _⟩ :=
    exists_direction_selection h μ hS.isClosed hfinite hconv hx (hnull x) hxb hmax'
  have hAS : A ⊆ S := hAD.trans (sdiff_subset.trans descendants_subset)
  have hxA : x ∉ A := fun he => (hAD he).2 rfl
  have hrA : r ∉ A := by
    intro hAr
    have hh := mem_segment_iff.mp (hAD hAr).1.2
    rw [dist_self, dist_comm x r] at hh
    exact (hAD hAr).2 (dist_eq_zero.mp (by linarith))
  let P := insert x A
  let Q := S \ A
  have heQ : insert x Q = Q := insert_eq_of_mem ⟨hx, hxA⟩
  have hQsat : directionSaturated S x Q := by
    intro y z hy hz hgp
    exact ⟨hz, fun hzA => hy.2 (hAsat hzA hy.1 (gromovProduct_comm x y z ▸ hgp))⟩
  have hPclosed : IsClosed P := isClosed_insert_of_directionSaturated hS.isClosed hx hAS hAsat
  have hQclosed : IsClosed Q := heQ ▸ isClosed_insert_of_directionSaturated hS.isClosed hx
    sdiff_subset hQsat
  have hu : P ∪ Q = S := by
    ext z
    constructor
    · intro hz
      rcases hz with hp | hq
      · exact insert_subset hx hAS hp
      · exact hq.1
    · intro hz
      by_cases haz : z ∈ A
      · exact Or.inl (Or.inr haz)
      · exact Or.inr ⟨hz, haz⟩
  have hi : P ∩ Q = {x} := by
    ext z
    constructor
    · rintro ⟨he | ha, hq⟩
      · exact he
      · exact (hq.2 ha).elim
    · intro hz
      have he : z = x := hz
      subst z
      exact ⟨mem_insert x A, hx, hxA⟩
  have hμP : μ P = μ A := by
    have hdiff : P \ {x} = A := by
      ext z
      simp only [P, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨he, hne⟩ => he.resolve_left hne,
        fun hz => ⟨Or.inr hz, fun he => hxA (he ▸ hz)⟩⟩
    rw [← measure_sdiff_null (hnull x), hdiff]
  have hsum : μ S = μ P + μ Q := by
    have hm := measure_union_add_inter (μ := μ) P hQclosed.measurableSet
    rw [hu, hi, hnull x, add_zero] at hm
    exact hm
  exact ⟨x, P, Q, ⟨hr, hrA⟩, mem_insert x A, ⟨hx, hxA⟩, hu, hi,
    hPclosed.isCompact, hQclosed.isCompact,
    segment_subset_insert_of_directionSaturated hconv hx hAS hAsat,
    heQ ▸ segment_subset_insert_of_directionSaturated hconv hx sdiff_subset hQsat,
    hμP ▸ hAlo, hμP ▸ hAhi, hsum⟩

end Burning

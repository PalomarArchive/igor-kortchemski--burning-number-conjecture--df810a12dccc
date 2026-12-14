module

public import Burning.CoreLeafBound
public import Burning.Geometry.NearestCells
public import Mathlib.MeasureTheory.Measure.Basic

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {I : Type*} [Fintype I]

private theorem mem_segment_of_projection_ne (h : TreeMetric X) {C : Set X}
    (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : ∀ u ∈ C, ∀ v ∈ C, segment u v ⊆ C) {x tip e : X}
    (htip : treeProjection h hC hne hconv tip = x)
    (he : treeProjection h hC hne hconv e ≠ x) :
    x ∈ segment tip e := by
  let gate := treeProjection h hC hne hconv
  have hx : x ∈ C := htip ▸ treeProjection_mem h hC hne hconv tip
  have hge : gate e ∈ C := treeProjection_mem h hC hne hconv e
  have hthrough : x ∈ segment tip (gate e) := by
    rw [← htip]
    exact mem_segment_iff.mpr
      (dist_eq_dist_treeProjection_add_dist h hC hne hconv hge (z := tip)).symm
  rcases segment_subset_union_segments h.1 tip (gate e) e hthrough with hleft | hright
  · exact hleft
  · have hright' := mem_segment_iff.mp hright
    have hgate : dist e x = dist e (gate e) + dist (gate e) x :=
      dist_eq_dist_treeProjection_add_dist h hC hne hconv hx
    exfalso
    apply he
    apply dist_eq_zero.mp
    change dist (gate e) x = 0
    linarith [dist_comm x (gate e)]

variable [MeasurableSpace X] [BorelSpace X]

/-- Lemma 2.2: strict proximity to a diameter in every good piece bounds the
leaves after trimming by two endpoint charges per piece and by the bad length.
The conclusion also covers empty and singleton cores. -/
theorem finite_leaves_trimmed_core_of_diameter_proximity (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hconv : ∀ u ∈ S, ∀ v ∈ S, segment u v ⊆ S)
    {a Lbad : ℝ} (ha : 0 < a) (hLbad : 0 ≤ Lbad)
    (bad : Finset I) (P : I → Set X) (p q : I → X)
    (hcompact : ∀ i, IsCompact (P i))
    (hp : ∀ i, p i ∈ P i) (hq : ∀ i, q i ∈ P i)
    (hPconv : ∀ i, ∀ u ∈ P i, ∀ v ∈ P i, segment u v ⊆ P i)
    (hcover : S ⊆ ⋃ i, P i)
    (hclose : ∀ i ∉ bad, ∀ z ∈ P i,
      ∃ w ∈ segment (p i) (q i), dist z w < a)
    (hpair : ∀ i j, i ≠ j → RealTree.lengthMeasure X (P i ∩ P j) = 0)
    (hbadLength : ∑ i ∈ bad, RealTree.lengthMeasure X (P i) ≤ ENNReal.ofReal Lbad) :
    ∃ t : Finset X, (↑t : Set X) = leaves (core S a) ∧
      (t.card : ℝ) ≤ max 1 (2 * Fintype.card I + Lbad / a) := by
  classical
  have bound (t : Finset X) (ht : (↑t : Set X) ⊆ leaves (core S a)) :
      (t.card : ℝ) ≤ max 1 (2 * Fintype.card I + Lbad / a) := by
    by_cases hne : t.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact le_max_of_le_left (by norm_num)
    have hc := isCompact_core hS a
    obtain ⟨z, hz⟩ := hne
    let hcne : (core S a).Nonempty := ⟨z, (ht hz).1⟩
    let hcc := core_segment_closed h.1 a hconv
    let gate := treeProjection h hc hcne hcc
    let charged : Finset X :=
      (Finset.univ.image fun i => gate (p i)) ∪ (Finset.univ.image fun i => gate (q i))
    let rest := t \ charged
    have hcharged : charged.card ≤ 2 * Fintype.card I := by
      refine (Finset.card_union_le _ _).trans ?_
      have hp' := Finset.card_image_le (s := Finset.univ) (f := fun i => gate (p i))
      have hq' := Finset.card_image_le (s := Finset.univ) (f := fun i => gate (q i))
      rw [Finset.card_univ] at hp' hq'
      omega
    have hrest : t.card - 2 * Fintype.card I ≤ rest.card := by
      have hcard := Finset.card_sdiff_add_card t charged
      have hunion := Finset.card_le_card (Finset.subset_union_left (s₁ := t) (s₂ := charged))
      change rest.card + charged.card = (t ∪ charged).card at hcard
      omega
    have hex (x : X) (hx : x ∈ rest) := exists_core_leaf_outward_segment h hconv ha.le
      (ht (Finset.mem_sdiff.mp hx).1)
    choose! tip htipS htip hclear using hex
    have htipGate (x : X) (hx : x ∈ rest) : gate (tip x) = x :=
      treeProjection_eq_source_of_outward h hc hcne hcc (ht (Finset.mem_sdiff.mp hx).1).1
        (RealTree.right_mem_segment x (tip x)) (hclear x hx)
    have hpieceBadArm (x : X) (hx : x ∈ rest) :
        ∃ i ∈ bad, tip x ∈ P i ∧ segment x (tip x) ⊆ P i := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (htipS x hx))
      have hbad : i ∈ bad := by
        by_contra hgood
        obtain ⟨w, hwseg, hwclose⟩ := hclose i hgood (tip x) hi
        have hdist : dist (tip x) (gate (tip x)) = a := by
          rw [htipGate x hx, dist_comm (tip x) x, htip x hx]
        have hwgate : gate w = x := by
          have hlt : dist (tip x) w < dist (tip x) (gate (tip x)) := by
            rw [hdist]
            exact hwclose
          have heq := treeProjection_eq_of_dist_lt h hc hcne hcc
            (x := tip x) (y := w) hlt
          exact heq.trans (htipGate x hx)
        have hwcore : w ∉ core S a := by
          intro hwc
          have hdist' := dist_eq_dist_treeProjection_add_dist h hc hcne hcc
            (z := tip x) hwc
          change dist (tip x) w = dist (tip x) (gate (tip x)) + dist (gate (tip x)) w at hdist'
          rw [htipGate x hx, dist_comm (tip x) x, htip x hx] at hdist'
          linarith [dist_nonneg (x := x) (y := w)]
        apply (Finset.mem_sdiff.mp hx).2
        rcases projection_eq_one_endpoint_of_mem_segment h hc hcne hcc hwseg hwcore with hp' | hq'
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_univ _, hp'.trans hwgate⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_univ _, hq'.trans hwgate⟩)
      refine ⟨i, hbad, hi, ?_⟩
      have hpoints : gate (p i) ≠ x ∨ gate (q i) ≠ x := by
        by_contra hn
        push Not at hn
        apply (Finset.mem_sdiff.mp hx).2
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, hn.1⟩)
      rcases hpoints with hp' | hq'
      · have hxseg : x ∈ segment (tip x) (p i) :=
          mem_segment_of_projection_ne h hc hcne hcc (htipGate x hx) hp'
        rw [segment_comm (tip x) (p i)] at hxseg
        intro w hw
        exact hPconv i (p i) (hp i) (tip x) hi
          (segment_closed_under_segments h.1 hxseg
            (RealTree.right_mem_segment (p i) (tip x)) hw)
      · have hxseg : x ∈ segment (tip x) (q i) :=
          mem_segment_of_projection_ne h hc hcne hcc (htipGate x hx) hq'
        rw [segment_comm (tip x) (q i)] at hxseg
        intro w hw
        exact hPconv i (q i) (hq i) (tip x) hi
          (segment_closed_under_segments h.1 hxseg
            (RealTree.right_mem_segment (q i) (tip x)) hw)
    let part (x : X) := segment x (tip x) \ {x}
    have hmeas (x : X) : MeasurableSet (part x) :=
      (RealTree.measurableSet_segment ..).diff (measurableSet_singleton _)
    have hdisj : (↑rest : Set X).PairwiseDisjoint part := by
      intro x hx y hy hxy
      refine (disjoint_core_leaf_outward h hS hconv hxy
        (ht (Finset.mem_sdiff.mp hx).1).1 (ht (Finset.mem_sdiff.mp hy).1).1
        (hclear x hx) (hclear y hy)).mono sdiff_subset sdiff_subset
    have hsub : (⋃ x ∈ rest, part x) ⊆ ⋃ i ∈ bad, P i := by
      simp only [iUnion_subset_iff]
      intro x hx w hw
      obtain ⟨i, hi, htip', harm⟩ := hpieceBadArm x hx
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, harm hw.1⟩⟩
    let μ := RealTree.lengthMeasure X
    have mass (x : X) (hx : x ∈ rest) : μ (part x) = ENNReal.ofReal a := by
      have hzero : μ ({x} : Set X) = 0 := by
        have hsingle : segment x x = {x} := by
          ext y
          rw [RealTree.mem_segment_iff, mem_singleton_iff, dist_self]
          constructor
          · intro hsum
            have hyx : 0 ≤ dist y x := dist_nonneg
            rw [dist_comm x y] at hsum
            exact dist_eq_zero.mp (by linarith)
          · rintro rfl
            simp
        rw [← hsingle, RealTree.lengthMeasure_segment h.1
          (((treeMetric_iff X).mp h) x x).1, dist_self, ENNReal.ofReal_zero]
      rw [show part x = segment x (tip x) \ {x} from rfl, measure_sdiff_null hzero,
        RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) x (tip x)).1, htip x hx]
    have hbadUnion : μ (⋃ i ∈ bad, P i) ≤ ENNReal.ofReal Lbad := by
      calc
        μ (⋃ i ∈ bad, P i) = ∑ i ∈ bad, μ (P i) := by
          apply measure_biUnion_finset₀
          · intro i hi j hj hij
            exact hpair i j hij
          · intro i hi
            exact (hcompact i).isClosed.measurableSet.nullMeasurableSet
        _ ≤ ENNReal.ofReal Lbad := hbadLength
    have harms : (↑rest.card : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal Lbad := by
      calc
        _ ≤ (↑rest.card : ℝ≥0∞) * ENNReal.ofReal a := le_rfl
        _ = ∑ x ∈ rest, μ (part x) := by
          rw [Finset.sum_congr rfl mass, Finset.sum_const, nsmul_eq_mul]
        _ = μ (⋃ x ∈ rest, part x) := (measure_biUnion_finset hdisj (fun x _ => hmeas x)).symm
        _ ≤ μ (⋃ i ∈ bad, P i) := measure_mono hsub
        _ ≤ ENNReal.ofReal Lbad := hbadUnion
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at harms
    have hreal : (rest.card : ℝ) * a ≤ Lbad := (ENNReal.ofReal_le_ofReal_iff hLbad).mp harms
    have hdiv : (rest.card : ℝ) ≤ Lbad / a := (le_div_iff₀ ha).mpr hreal
    have hcount : (t.card : ℝ) ≤ 2 * Fintype.card I + Lbad / a := by
      have hsum : (↑(t.card - 2 * Fintype.card I) : ℝ) ≤ Lbad / a := hdiv.trans'
        (by exact_mod_cast hrest)
      by_cases hcard : 2 * Fintype.card I ≤ t.card
      · rw [Nat.cast_sub hcard, Nat.cast_mul, Nat.cast_ofNat] at hsum
        linarith
      · have hreal' : (t.card : ℝ) ≤ 2 * Fintype.card I := by
          exact_mod_cast (show t.card ≤ 2 * Fintype.card I by omega)
        exact hreal'.trans (le_add_of_nonneg_right (div_nonneg hLbad ha.le))
    exact hcount.trans (le_max_right _ _)
  have hfin : (leaves (core S a)).Finite := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (max 1 (2 * Fintype.card I + Lbad / a))
    obtain ⟨t, ht, htcard⟩ := Set.Infinite.exists_subset_card_eq hn n
    have hb := bound t ht
    rw [htcard] at hb
    exact (not_le_of_gt hn') hb
  exact ⟨hfin.toFinset, hfin.coe_toFinset, bound _ hfin.coe_toFinset.subset⟩

end Burning

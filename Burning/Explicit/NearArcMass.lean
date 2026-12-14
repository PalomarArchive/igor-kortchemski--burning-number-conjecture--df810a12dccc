/-
The finite two-stage deletion argument for the mass near a core arc.
Long branches are charged to the total length, and tall short branches
are charged to the residual length.  The geometric facts about the arc
and its branches are explicit hypotheses of the set-level theorem.
-/
module

public import Burning.Explicit.LengthCore

@[expose] public section

namespace Burning.NearArcMass

open Set Metric MeasureTheory

/-- Branches of length greater than one half occur at most `2L` times in a
family of nonnegative lengths with sum at most `L`. -/
theorem card_long_le_two_mul {ι : Type*} (s : Finset ι) (ell : ι → ℝ) {L : ℝ}
    (hell : ∀ i ∈ s, 0 ≤ ell i) (hlength : ∑ i ∈ s, ell i ≤ L) :
    ((s.filter (fun i ↦ (1 / 2 : ℝ) < ell i)).card : ℝ) ≤ 2 * L := by
  classical
  let long := s.filter (fun i ↦ (1 / 2 : ℝ) < ell i)
  let short := s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i)
  have hsplit : (∑ i ∈ long, ell i) + ∑ i ∈ short, ell i = ∑ i ∈ s, ell i := by
    exact Finset.sum_filter_add_sum_filter_not s (fun i ↦ (1 / 2 : ℝ) < ell i) ell
  have hshort_nonneg : 0 ≤ ∑ i ∈ short, ell i :=
    Finset.sum_nonneg fun i hi ↦ hell i (Finset.mem_of_mem_filter i hi)
  have hlong_length : ∑ i ∈ long, ell i ≤ L := by
    rw [← hsplit] at hlength
    exact (le_add_of_nonneg_right hshort_nonneg).trans hlength
  have hcount : (long.card : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ long, ell i := by
    calc
      (long.card : ℝ) * (1 / 2 : ℝ) = ∑ _i ∈ long, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ i ∈ long, ell i := Finset.sum_le_sum fun i hi ↦
        le_of_lt (Finset.mem_filter.mp hi).2
  change (long.card : ℝ) ≤ 2 * L
  nlinarith

/-- If height is bounded by branch length and the total length is strictly
below two, fewer than `2 / z` branches have height greater than `z`. -/
theorem card_tall_lt_two_div {ι : Type*} (s : Finset ι) (ell height : ι → ℝ)
    {z : ℝ} (hz : 0 < z) (hell : ∀ i ∈ s, 0 ≤ ell i)
    (hheight : ∀ i ∈ s, height i ≤ ell i) (hlength : ∑ i ∈ s, ell i < 2) :
    ((s.filter (fun i ↦ z < height i)).card : ℝ) < 2 / z := by
  classical
  let tall := s.filter (fun i ↦ z < height i)
  let other := s.filter (fun i ↦ ¬z < height i)
  have hsplit : (∑ i ∈ tall, ell i) + ∑ i ∈ other, ell i = ∑ i ∈ s, ell i := by
    exact Finset.sum_filter_add_sum_filter_not s (fun i ↦ z < height i) ell
  have hother_nonneg : 0 ≤ ∑ i ∈ other, ell i :=
    Finset.sum_nonneg fun i hi ↦ hell i (Finset.mem_of_mem_filter i hi)
  have htall_length : ∑ i ∈ tall, ell i < 2 := by
    rw [← hsplit] at hlength
    linarith
  have hcount : (tall.card : ℝ) * z ≤ ∑ i ∈ tall, ell i := by
    calc
      (tall.card : ℝ) * z = ∑ _i ∈ tall, z := by simp
      _ ≤ ∑ i ∈ tall, height i := Finset.sum_le_sum fun i hi ↦
        le_of_lt (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ tall, ell i := Finset.sum_le_sum fun i hi ↦
        hheight i (Finset.mem_of_mem_filter i hi)
  change (tall.card : ℝ) < 2 / z
  apply (lt_div_iff₀ hz).mpr
  linarith

/-- The scale used for the neighbourhood of a core arc in Appendix B.2. -/
noncomputable def eta : ℝ := 2 * 10 ^ (-18 : ℤ)

/-- The neighbourhood radius `2.5η`. -/
noncomputable def radius : ℝ := (5 / 2 : ℝ) * eta

/-- Delete long branches, then tall branches. The arc contributes length `u`
and mass `arcMass`. The initial deficit and the extra deficit from deleting
each branch are bounded by `δ`. -/
theorem filtered_mass_lower {ι : Type*} (s : Finset ι)
    (ell height mass : ι → ℝ) {u arcMass L δ z : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hu : 0 ≤ u)
    (hell : ∀ i ∈ s, 0 ≤ ell i)
    (hheight : ∀ i ∈ s, height i ≤ ell i)
    (hlength : ∑ i ∈ s, ell i ≤ L)
    (hinitial : u + (∑ i ∈ s, ell i) - δ ≤ arcMass + ∑ i ∈ s, mass i)
    (hmass : ∀ i ∈ s, mass i ≤ ell i + δ)
    (hshort_mass : arcMass + ∑ i ∈ s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i), mass i ≤
      151 / 100)
    (hfirst_error : (1 + 2 * L) * δ < 49 / 100)
    (htotal_error : (1 + 2 * L + 2 / z) * δ ≤ z) :
    u - z ≤ arcMass + ∑ i ∈ (s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i)).filter
      (fun i ↦ ¬z < height i), mass i := by
  classical
  let long := s.filter (fun i ↦ (1 / 2 : ℝ) < ell i)
  let short := s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i)
  let tall := short.filter (fun i ↦ z < height i)
  let kept := short.filter (fun i ↦ ¬z < height i)
  have hsplitEll : (∑ i ∈ long, ell i) + ∑ i ∈ short, ell i = ∑ i ∈ s, ell i := by
    exact Finset.sum_filter_add_sum_filter_not s (fun i ↦ (1 / 2 : ℝ) < ell i) ell
  have hsplitMass : (∑ i ∈ long, mass i) + ∑ i ∈ short, mass i =
      ∑ i ∈ s, mass i := by
    exact Finset.sum_filter_add_sum_filter_not s (fun i ↦ (1 / 2 : ℝ) < ell i) mass
  have hsplitShortEll : (∑ i ∈ tall, ell i) + ∑ i ∈ kept, ell i =
      ∑ i ∈ short, ell i := by
    exact Finset.sum_filter_add_sum_filter_not short (fun i ↦ z < height i) ell
  have hsplitShortMass : (∑ i ∈ tall, mass i) + ∑ i ∈ kept, mass i =
      ∑ i ∈ short, mass i := by
    exact Finset.sum_filter_add_sum_filter_not short (fun i ↦ z < height i) mass
  have hshort_nonneg : 0 ≤ ∑ i ∈ short, ell i :=
    Finset.sum_nonneg fun i hi ↦ hell i (Finset.mem_of_mem_filter i hi)
  have hlong_length : ∑ i ∈ long, ell i ≤ L := by
    rw [← hsplitEll] at hlength
    exact (le_add_of_nonneg_right hshort_nonneg).trans hlength
  have hlong_card : (long.card : ℝ) ≤ 2 * L := by
    have hcount : (long.card : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ long, ell i := by
      calc
        (long.card : ℝ) * (1 / 2 : ℝ) = ∑ _i ∈ long, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ i ∈ long, ell i := Finset.sum_le_sum fun i hi ↦
          (le_of_lt (Finset.mem_filter.mp hi).2)
    nlinarith
  have hlong_mass : (∑ i ∈ long, mass i) ≤
      (∑ i ∈ long, ell i) + long.card * δ := by
    calc
      (∑ i ∈ long, mass i) ≤ ∑ i ∈ long, (ell i + δ) := by
        exact Finset.sum_le_sum fun i hi ↦ hmass i (Finset.mem_of_mem_filter i hi)
      _ = (∑ i ∈ long, ell i) + long.card * δ := by simp [Finset.sum_add_distrib]
  have hfirst : (1 + long.card) * δ < 49 / 100 := by
    have hc : (1 + long.card : ℝ) ≤ 1 + 2 * L := by linarith
    exact (mul_le_mul_of_nonneg_right hc hδ.le).trans_lt hfirst_error
  have hshort_lower : u + (∑ i ∈ short, ell i) - (1 + long.card) * δ ≤
      arcMass + ∑ i ∈ short, mass i := by
    nlinarith only [hinitial, hsplitEll, hsplitMass, hlong_mass]
  have hshort_length : u + ∑ i ∈ short, ell i < 2 := by
    linarith
  have htall_card : (tall.card : ℝ) < 2 / z := by
    have hcount : (tall.card : ℝ) * z ≤ ∑ i ∈ tall, ell i := by
      calc
        (tall.card : ℝ) * z = ∑ _i ∈ tall, z := by simp
        _ ≤ ∑ i ∈ tall, height i := Finset.sum_le_sum fun i hi ↦
          (le_of_lt (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ tall, ell i := Finset.sum_le_sum fun i hi ↦
          hheight i (Finset.mem_of_mem_filter i (Finset.mem_of_mem_filter i hi))
    have htall_short : ∑ i ∈ tall, ell i ≤ ∑ i ∈ short, ell i := by
      have hkept_nonneg : 0 ≤ ∑ i ∈ kept, ell i :=
        Finset.sum_nonneg fun i hi ↦ hell i
          (Finset.mem_of_mem_filter i (Finset.mem_of_mem_filter i hi))
      rw [← hsplitShortEll]
      exact le_add_of_nonneg_right hkept_nonneg
    apply (lt_div_iff₀ hz).mpr
    linarith
  have htall_mass : (∑ i ∈ tall, mass i) ≤
      (∑ i ∈ tall, ell i) + tall.card * δ := by
    calc
      (∑ i ∈ tall, mass i) ≤ ∑ i ∈ tall, (ell i + δ) := by
        exact Finset.sum_le_sum fun i hi ↦ hmass i
          (Finset.mem_of_mem_filter i (Finset.mem_of_mem_filter i hi))
      _ = (∑ i ∈ tall, ell i) + tall.card * δ := by simp [Finset.sum_add_distrib]
  have herror : (1 + long.card + tall.card) * δ < z := by
    have hc : (1 + long.card + tall.card : ℝ) < 1 + 2 * L + 2 / z := by
      linarith
    exact (mul_lt_mul_of_pos_right hc hδ).trans_le htotal_error
  have hkept_nonneg : 0 ≤ ∑ i ∈ kept, ell i :=
    Finset.sum_nonneg fun i hi ↦ hell i
      (Finset.mem_of_mem_filter i (Finset.mem_of_mem_filter i hi))
  change u - z ≤ arcMass + ∑ i ∈ kept, mass i
  change ((∑ i ∈ tall, mass i) + (∑ i ∈ kept, mass i) =
    ∑ i ∈ short, mass i) at hsplitShortMass
  nlinarith only [hshort_lower, hsplitShortEll, hsplitShortMass, htall_mass, herror,
    hkept_nonneg]

private theorem toReal_union {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {A B : Set X}
    (hdisj : Disjoint A B) (hB : MeasurableSet B) :
    (σ (A ∪ B)).toReal = (σ A).toReal + (σ B).toReal := by
  rw [measure_union hdisj hB, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem toReal_biUnion {X : Type*} [MeasurableSpace X]
    {ι : Type*} (σ : Measure X) [IsFiniteMeasure σ]
    (t : Finset ι) (branch : ι → Set X)
    (hdisj : Set.PairwiseDisjoint (t : Set ι) branch)
    (hmeas : ∀ i ∈ t, MeasurableSet (branch i)) :
    (σ (⋃ i ∈ t, branch i)).toReal = ∑ i ∈ t, (σ (branch i)).toReal := by
  rw [measure_biUnion_finset hdisj hmeas]
  exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _

/-- A measurable subset of the `z`-neighbourhood of the arc, retaining the
whole open arc, with the required mass.  The initial family is the part left
after deleting the two endpoint directions. -/
theorem exists_measurable_near_arc {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
    (s : Finset ι) (branch : ι → Set X) (arc : Set X)
    (projection : X → X) (interiorArc : Set X)
    (ell height : ι → ℝ) {u L δ z : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hu : 0 ≤ u)
    (hell : ∀ i ∈ s, 0 ≤ ell i)
    (hheight : ∀ i ∈ s, height i ≤ ell i)
    (hlength : ∑ i ∈ s, ell i ≤ L)
    (harc : MeasurableSet arc) (hbranch : ∀ i ∈ s, MeasurableSet (branch i))
    (hpair : Set.PairwiseDisjoint (s : Set ι) branch)
    (harc_disj : ∀ i ∈ s, Disjoint arc (branch i))
    (hinitial : u + (∑ i ∈ s, ell i) - δ ≤
      (σ (arc ∪ ⋃ i ∈ s, branch i)).toReal)
    (hmass : ∀ i ∈ s, (σ (branch i)).toReal ≤ ell i + δ)
    (hshort_mass : (σ (arc ∪ ⋃ i ∈ s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i),
      branch i)).toReal ≤ 151 / 100)
    (hfirst_error : (1 + 2 * L) * δ < 49 / 100)
    (htotal_error : (1 + 2 * L + 2 / z) * δ ≤ z)
    (hnear : ∀ i ∈ s, ¬z < height i → ∀ x ∈ branch i, ∃ a ∈ arc, dist x a ≤ z)
    (hproject_arc : projection '' arc ⊆ interiorArc)
    (hproject_branch : ∀ i ∈ s, projection '' branch i ⊆ interiorArc) :
    ∃ T : Set X, MeasurableSet T ∧ arc ⊆ T ∧
      T ⊆ ⋃ a ∈ arc, closedBall a z ∧ projection '' T ⊆ interiorArc ∧
      u - z ≤ (σ T).toReal := by
  classical
  let short := s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i)
  let kept := short.filter (fun i ↦ ¬z < height i)
  have hkept_s : ∀ i ∈ kept, i ∈ s := fun i hi ↦
    Finset.mem_of_mem_filter i (Finset.mem_of_mem_filter i hi)
  have hpair_kept : Set.PairwiseDisjoint (kept : Set ι) branch :=
    fun _ hi _ hj hij ↦ hpair (hkept_s _ hi) (hkept_s _ hj) hij
  have hmeas_kept : MeasurableSet (⋃ i ∈ kept, branch i) :=
    kept.measurableSet_biUnion fun i hi ↦ hbranch i (hkept_s i hi)
  have hdecomp (t : Finset ι) (hts : ∀ i ∈ t, i ∈ s) :
      (σ (arc ∪ ⋃ i ∈ t, branch i)).toReal =
        (σ arc).toReal + ∑ i ∈ t, (σ (branch i)).toReal := by
    have hdisj : Disjoint arc (⋃ i ∈ t, branch i) := by
      apply Set.disjoint_left.mpr
      intro x hxarc hx
      obtain ⟨i, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxbranch⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (harc_disj i (hts i hi)) hxarc hxbranch
    rw [toReal_union σ hdisj
      (t.measurableSet_biUnion fun i hi ↦ hbranch i (hts i hi)),
      toReal_biUnion σ t branch (fun _ hi _ hj hij ↦ hpair (hts _ hi) (hts _ hj) hij)
      (fun i hi ↦ hbranch i (hts i hi))]
  have hshort_real : (σ arc).toReal + ∑ i ∈ short, (σ (branch i)).toReal ≤ 151 / 100 := by
    rw [← hdecomp short (fun i hi ↦ Finset.mem_of_mem_filter i hi)]
    exact hshort_mass
  rw [hdecomp s (fun _ hi ↦ hi)] at hinitial
  have hmass_lower : u - z ≤ (σ arc).toReal + ∑ i ∈ kept, (σ (branch i)).toReal := by
    exact filtered_mass_lower s ell height (fun i ↦ (σ (branch i)).toReal)
      hδ hz hu hell hheight hlength hinitial hmass hshort_real
      hfirst_error htotal_error
  refine ⟨arc ∪ ⋃ i ∈ kept, branch i, harc.union hmeas_kept, subset_union_left,
    ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, mem_closedBall_self hz.le⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hikept, hxbranch⟩ := mem_iUnion.mp hi
      have his : i ∈ s := hkept_s i hikept
      have hinot : ¬z < height i := (Finset.mem_filter.mp hikept).2
      obtain ⟨a, ha, hxa⟩ := hnear i his hinot x hxbranch
      exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, mem_closedBall.mpr hxa⟩⟩
  · rintro y ⟨x, hx, rfl⟩
    rcases hx with hxarc | hx
    · exact hproject_arc ⟨x, hxarc, rfl⟩
    · obtain ⟨i, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxbranch⟩ := mem_iUnion.mp hx
      exact hproject_branch i (hkept_s i hi) ⟨x, hxbranch, rfl⟩
  · rw [hdecomp kept hkept_s]
    exact hmass_lower

/-- With the manuscript's `L ≤ 4·10¹⁵` and `δ ≤ 10⁻³⁵`, the first deletion
leaves substantially less than the `0.49` slack needed below length two. -/
theorem first_error_budget {L δ : ℝ} (_hL : 0 ≤ L) (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) :
    (1 + 2 * L) * δ < 49 / 100 := by
  have hprod : L * δ ≤ (4 * 10 ^ 15 : ℝ) * 10 ^ (-35 : ℤ) :=
    mul_le_mul hLmax hδmax hδ.le (by norm_num)
  have hδnonneg := hδ.le
  norm_num at hδmax hprod ⊢
  nlinarith

/-- At `z = 2.5η = 5·10⁻¹⁸`, all three defect charges fit in `z`. -/
theorem total_error_budget {L δ : ℝ} (_hL : 0 ≤ L) (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) :
    (1 + 2 * L + 2 / (5 * 10 ^ (-18 : ℤ))) * δ ≤ 5 * 10 ^ (-18 : ℤ) := by
  have hprod : L * δ ≤ (4 * 10 ^ 15 : ℝ) * 10 ^ (-35 : ℤ) :=
    mul_le_mul hLmax hδmax hδ.le (by norm_num)
  have hδnonneg := hδ.le
  norm_num at hδmax hprod ⊢
  nlinarith
/-- The Appendix B.2 specialization.  Substituting the actual length and
height functions is left to the geometric interface; the counting, deletion,
measurability, proximity, projection and mass conclusions are all supplied. -/
theorem exists_measurable_near_arc_explicit {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
    (s : Finset ι) (branch : ι → Set X) (arc : Set X)
    (projection : X → X) (interiorArc : Set X)
    (ell height : ι → ℝ) {u L δ : ℝ}
    (hL : 0 ≤ L) (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hu : 0 ≤ u)
    (hell : ∀ i ∈ s, 0 ≤ ell i)
    (hheight : ∀ i ∈ s, height i ≤ ell i)
    (hlength : ∑ i ∈ s, ell i ≤ L)
    (harc : MeasurableSet arc) (hbranch : ∀ i ∈ s, MeasurableSet (branch i))
    (hpair : Set.PairwiseDisjoint (s : Set ι) branch)
    (harc_disj : ∀ i ∈ s, Disjoint arc (branch i))
    (hinitial : u + (∑ i ∈ s, ell i) - δ ≤
      (σ (arc ∪ ⋃ i ∈ s, branch i)).toReal)
    (hmass : ∀ i ∈ s, (σ (branch i)).toReal ≤ ell i + δ)
    (hshort_mass : (σ (arc ∪ ⋃ i ∈ s.filter (fun i ↦ ¬(1 / 2 : ℝ) < ell i),
      branch i)).toReal ≤ 151 / 100)
    (hnear : ∀ i ∈ s, ¬radius < height i → ∀ x ∈ branch i,
      ∃ a ∈ arc, dist x a ≤ radius)
    (hproject_arc : projection '' arc ⊆ interiorArc)
    (hproject_branch : ∀ i ∈ s, projection '' branch i ⊆ interiorArc) :
    ∃ T : Set X, MeasurableSet T ∧ arc ⊆ T ∧
      T ⊆ ⋃ a ∈ arc, closedBall a radius ∧ projection '' T ⊆ interiorArc ∧
      u - radius ≤ (σ T).toReal := by
  have hr : radius = 5 * 10 ^ (-18 : ℤ) := by norm_num [radius, eta]
  have hfirst : (1 + 2 * L) * δ < 49 / 100 :=
    first_error_budget hL hLmax hδ hδmax
  have htotal : (1 + 2 * L + 2 / radius) * δ ≤ radius := by
    rw [hr]
    exact total_error_budget hL hLmax hδ hδmax
  exact exists_measurable_near_arc σ s branch arc projection interiorArc ell height
    hδ (by norm_num [radius, eta]) hu hell hheight hlength harc hbranch hpair harc_disj
    hinitial hmass hshort_mass hfirst htotal hnear hproject_arc hproject_branch


end Burning.NearArcMass

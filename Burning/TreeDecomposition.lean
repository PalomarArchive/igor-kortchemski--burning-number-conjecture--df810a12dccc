module

public import Burning.TreeCut
public import Burning.FiniteGeometry

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

/-- A list of pieces that reconstruct their union by adjoining the pieces in reverse
order, with each adjoining operation identifying a single attachment point. -/
inductive PointAssembly {X : Type*} : List (Set X) → Set X → Prop
  | singleton {P : Set X} : P.Nonempty → PointAssembly [P] P
  | adjoin {parts : List (Set X)} {P Q : Set X} (x : X) :
      PointAssembly parts Q → P ∩ Q = {x} → PointAssembly (P :: parts) (P ∪ Q)

theorem PointAssembly.subset_of_mem {X : Type*} {parts : List (Set X)} {S : Set X}
    (h : PointAssembly parts S) : ∀ P ∈ parts, P ⊆ S := by
  induction h with
  | singleton _ =>
      intro P hP
      rw [List.mem_singleton.mp hP]
  | adjoin _ _ _ ih =>
      intro P hP
      rcases List.mem_cons.mp hP with rfl | hP
      · exact subset_union_left
      · exact (ih P hP).trans subset_union_right

theorem PointAssembly.nonempty_of_mem {X : Type*} {parts : List (Set X)} {S : Set X}
    (h : PointAssembly parts S) : ∀ P ∈ parts, P.Nonempty := by
  induction h with
  | singleton hPne =>
      intro P hP
      rwa [List.mem_singleton.mp hP]
  | adjoin x _ hx ih =>
      intro P hP
      rcases List.mem_cons.mp hP with rfl | hP
      · have hx' : x ∈ {x} := mem_singleton x
        rw [← hx] at hx'
        exact ⟨x, hx'.1⟩
      · exact ih P hP

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- A compact rooted real subtree whose atomless finite mass is at least `B`
splits into compact subtrees of masses in `[B, 3 * B]`. Their masses add to
the initial mass, and the subtrees attach at single points. -/
theorem exists_subtree_decomposition (h : TreeMetric X) (μ : Measure X)
    (hnull : ∀ x, μ {x} = 0) {B : ℝ} (hB : 0 < B) {S : Set X}
    (hS : IsCompact S) (hfinite : μ S ≠ ∞)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {r : X} (hr : r ∈ S) (hSB : B ≤ (μ S).toReal) :
    ∃ parts : List (Set X), PointAssembly parts S ∧
      (∀ P ∈ parts, IsCompact P ∧ (∀ a ∈ P, ∀ z ∈ P, segment a z ⊆ P) ∧
        B ≤ (μ P).toReal ∧ (μ P).toReal ≤ 3 * B) ∧
      (parts.map (fun P => (μ P).toReal)).sum = (μ S).toReal ∧
      (parts.length : ℝ) * B ≤ (μ S).toReal := by
  have aux (n : ℕ) {S : Set X} (hbudget : (μ S).toReal < (n : ℝ) * B)
      (hS : IsCompact S) (hfinite : μ S ≠ ∞)
      (hconv : ∀ a ∈ S, ∀ z ∈ S, segment a z ⊆ S) (hr : r ∈ S) (hSB : B ≤ (μ S).toReal) :
      ∃ parts : List (Set X), PointAssembly parts S ∧
        (∀ P ∈ parts, IsCompact P ∧ (∀ a ∈ P, ∀ z ∈ P, segment a z ⊆ P) ∧
          B ≤ (μ P).toReal ∧ (μ P).toReal ≤ 3 * B) ∧
        (parts.map (fun P => (μ P).toReal)).sum = (μ S).toReal ∧
        (parts.length : ℝ) * B ≤ (μ S).toReal := by
    induction n generalizing S with
    | zero =>
        simp only [Nat.cast_zero, zero_mul] at hbudget
        exact (hbudget.not_ge ENNReal.toReal_nonneg).elim
    | succ n ih =>
        by_cases hsmall : (μ S).toReal ≤ 3 * B
        · refine ⟨[S], .singleton ⟨r, hr⟩, ?_, by simp, by simpa using hSB⟩
          intro P hP
          rw [List.mem_singleton.mp hP]
          exact ⟨hS, hconv, hSB, hsmall⟩
        · have hb : ENNReal.ofReal B ≤ μ S := (ENNReal.ofReal_le_iff_le_toReal hfinite).mpr hSB
          obtain ⟨x, P, Q, hrQ, _, _, hPQ, hi, hP, hQ, hPconv, hQconv, hPlo, hPhi, hsum⟩ :=
            exists_subtree_cut h μ hS hfinite hconv hr hnull hb
          have hPfinite : μ P ≠ ∞ :=
            ((measure_mono (hPQ ▸ subset_union_left : P ⊆ S)).trans_lt hfinite.lt_top).ne
          have hQfinite : μ Q ≠ ∞ :=
            ((measure_mono (hPQ ▸ subset_union_right : Q ⊆ S)).trans_lt hfinite.lt_top).ne
          have hsum' : (μ S).toReal = (μ P).toReal + (μ Q).toReal := by
            rw [hsum, ENNReal.toReal_add hPfinite hQfinite]
          have hPlo' : B ≤ (μ P).toReal := (ENNReal.ofReal_le_iff_le_toReal hPfinite).mp hPlo
          have hPhi' : (μ P).toReal ≤ B + B := by
            have hh : μ P ≤ ENNReal.ofReal (B + B) := by
              rw [ENNReal.ofReal_add hB.le hB.le]
              exact hPhi
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
              (ENNReal.toReal_ofReal (add_nonneg hB.le hB.le))
          have hQlo : B ≤ (μ Q).toReal := by linarith
          have hQbudget : (μ Q).toReal < (n : ℝ) * B := by
            rw [Nat.cast_succ, add_mul, one_mul] at hbudget
            linarith
          obtain ⟨parts, hass, hparts, hpartsSum, hpartsCount⟩ :=
            ih hQbudget hQ hQfinite hQconv hrQ hQlo
          refine ⟨P :: parts, hPQ ▸ PointAssembly.adjoin x hass hi, ?_, ?_, ?_⟩
          · intro A hA
            rcases List.mem_cons.mp hA with rfl | hm
            · exact ⟨hP, hPconv, hPlo', by linarith⟩
            · exact hparts A hm
          · simp only [List.map_cons, List.sum_cons, hpartsSum, hsum']
          · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((μ S).toReal / B)
  exact aux n ((div_lt_iff₀ hB).mp hn) hS hfinite hconv hr hSB

omit [MeasurableSpace X] [BorelSpace X] in
/-- A compact nonempty subtree of a finite span is generated by the projections of
the original sample to the subtree. -/
theorem exists_span_eq_of_compact_convex_subset_span (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {n : ℕ} (x : Fin n → X) (hsub : S ⊆ span x) :
    ∃ y : Fin n → X, S = span y := by
  let y (i : Fin n) := treeProjection h hS hne hconv (x i)
  have hy (i : Fin n) : y i ∈ S := treeProjection_mem h hS hne hconv (x i)
  refine ⟨y, Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨i, j, hzij⟩ := mem_iUnion₂.mp (hsub hz)
    change dist (x i) z + dist z (x j) = dist (x i) (x j) at hzij
    have hg₁ := dist_eq_dist_treeProjection_add_dist h hS hne hconv (z := x i) hz
    have hg₂ := dist_eq_dist_treeProjection_add_dist h hS hne hconv (z := x j) hz
    change dist (x i) z = dist (x i) (y i) + dist (y i) z at hg₁
    change dist (x j) z = dist (x j) (y j) + dist (y j) z at hg₂
    refine mem_iUnion₂.mpr ⟨i, j, ?_⟩
    change dist (y i) z + dist z (y j) = dist (y i) (y j)
    linarith [dist_comm z (x j), dist_comm (x j) (y j), dist_comm z (y j),
      dist_triangle (x i) (y i) (x j), dist_triangle (y i) (y j) (x j),
      dist_triangle (y i) z (y j)]
  · intro z hz
    obtain ⟨i, j, hzij⟩ := mem_iUnion₂.mp hz
    exact hconv _ (hy i) _ (hy j) hzij

private theorem lengthMeasure_point_zero (h : TreeMetric X) (x : X) :
    RealTree.lengthMeasure X {x} = 0 := by
  have he : segment x x = {x} := by
    ext y
    simp only [mem_segment_iff, mem_singleton_iff, dist_self]
    constructor
    · intro hy
      exact dist_eq_zero.mp (by linarith [dist_comm x y])
    · rintro rfl
      simp
  rw [← he, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x x).1,
    dist_self, ENNReal.ofReal_zero]

/-- A finite real tree of length at least `B > 0` is a one-point assembly of
finite subtrees whose lengths lie between `B` and `3 * B`. -/
theorem exists_finite_span_decomposition (h : TreeMetric X) {n : ℕ} (x : Fin n → X)
    {r : X} (hr : r ∈ span x) {B : ℝ} (hB : 0 < B)
    (hSB : B ≤ (RealTree.lengthMeasure X (span x)).toReal) :
    ∃ parts : List (Set X), PointAssembly parts (span x) ∧
      (∀ P ∈ parts, (∃ y : Fin n → X, P = span y) ∧
        B ≤ (RealTree.lengthMeasure X P).toReal ∧ (RealTree.lengthMeasure X P).toReal ≤ 3 * B) ∧
      (parts.map (fun P => (RealTree.lengthMeasure X P).toReal)).sum =
        (RealTree.lengthMeasure X (span x)).toReal ∧
      (parts.length : ℝ) * B ≤ (RealTree.lengthMeasure X (span x)).toReal := by
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hconv (a : X) (ha : a ∈ span x) (b : X) (hb : b ∈ span x) :
      segment a b ⊆ span x := RealTree.segment_subset_span h.1 hseg x ha hb
  have hcomp : IsCompact (span x) := RealTree.isCompact_span h.1 hseg x
  have hfinite : RealTree.lengthMeasure X (span x) ≠ ∞ := by
    cases n with
    | zero =>
        obtain ⟨i, _, _⟩ := mem_iUnion₂.mp hr
        exact Fin.elim0 i
    | succ n =>
        rw [length_span h]
        exact ENNReal.ofReal_ne_top
  obtain ⟨parts, hass, hs, hsum, hcount⟩ :=
    exists_subtree_decomposition h (RealTree.lengthMeasure X) (lengthMeasure_point_zero h)
      hB hcomp hfinite hconv hr hSB
  refine ⟨parts, hass, ?_, hsum, hcount⟩
  intro P hp
  obtain ⟨hpComp, hpConv, hpLo, hpHi⟩ := hs P hp
  exact ⟨exists_span_eq_of_compact_convex_subset_span h hpComp (hass.nonempty_of_mem P hp)
    hpConv x (hass.subset_of_mem P hp), hpLo, hpHi⟩

end Burning

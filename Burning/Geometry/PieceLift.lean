module

public import Burning.Geometry.NearestCells

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]

theorem treeProjection_eq_self (h : TreeMetric X) {C : Set X} (hC : IsCompact C)
    (hne : C.Nonempty) (hconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C)
    {x : X} (hx : x ∈ C) : treeProjection h hC hne hconv x = x := by
  have he := dist_eq_dist_treeProjection_add_dist h hC hne hconv (z := x) hx
  have hn : 0 ≤ dist x (treeProjection h hC hne hconv x) := dist_nonneg
  rw [dist_self] at he
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

theorem treeProjection_eq_along_projecting_segment (h : TreeMetric X) {C : Set X}
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C)
    {x y : X} (hy : y ∈ segment x (treeProjection h hC hne hconv x)) :
    treeProjection h hC hne hconv y = treeProjection h hC hne hconv x := by
  let p := treeProjection h hC hne hconv x
  have hp : p ∈ C := treeProjection_mem h hC hne hconv x
  have hpy := mem_segment_iff.mp hy
  change dist x y + dist y p = dist x p at hpy
  have hgate (q : X) (hq : q ∈ C) : dist y q = dist y p + dist p q := by
    have hg : dist x q = dist x p + dist p q :=
      dist_eq_dist_treeProjection_add_dist h hC hne hconv hq
    linarith [dist_triangle x y q, dist_triangle y p q]
  exact (exists_unique_gate h hC hne hconv y).unique
    ⟨treeProjection_mem h hC hne hconv y, fun _ hq ↦
      dist_eq_dist_treeProjection_add_dist h hC hne hconv hq⟩ ⟨hp, hgate⟩

/-- Restore each exterior projection fibre to the piece selected at its attachment,
keeping every point already in the original piece. -/
@[expose] def liftAlongProjection (S C : Set X) (P : ι → Set X) (p : X → X)
    (assign : X → ι) (i : ι) : Set X :=
  P i ∪ ((S \ C) ∩ {x | assign (p x) = i})

omit [MetricSpace X] [CompactSpace X] in
theorem liftAlongProjection_inter_of_ne {S C : Set X} {P : ι → Set X} {p : X → X}
    {assign : X → ι} (hP : ∀ i, P i ⊆ C) {i j : ι} (hij : i ≠ j) :
    liftAlongProjection S C P p assign i ∩ liftAlongProjection S C P p assign j = P i ∩ P j := by
  ext x
  constructor
  · rintro ⟨hi | hi, hj | hj⟩
    · exact ⟨hi, hj⟩
    · exact (hj.1.2 (hP i hi)).elim
    · exact (hi.1.2 (hP j hj)).elim
    · exact (hij (hi.2.symm.trans hj.2)).elim
  · exact fun ⟨hi, hj⟩ ↦ ⟨Or.inl hi, Or.inl hj⟩

omit [MetricSpace X] [CompactSpace X] in
theorem iUnion_liftAlongProjection {S C : Set X} {P : ι → Set X} {p : X → X}
    {assign : X → ι} (hCS : C ⊆ S) (hP : ∀ i, P i ⊆ C)
    (hassign : ∀ x ∈ C, x ∈ P (assign x)) :
    (⋃ i, liftAlongProjection S C P p assign i) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases hi with hi | hi
    · exact hCS (hP i hi)
    · exact hi.1.1
  · intro hx
    by_cases hxC : x ∈ C
    · exact mem_iUnion.mpr ⟨assign x, Or.inl (hassign x hxC)⟩
    · exact mem_iUnion.mpr ⟨assign (p x), Or.inr ⟨⟨hx, hxC⟩, rfl⟩⟩

/-- The lifted pieces are compact and segment-closed if the core pieces have those
properties. The rule selecting a piece at a shared attachment need not be continuous. -/
theorem liftAlongProjection_compact_convex (h : TreeMetric X) {S C : Set X}
    (hS : IsCompact S) (hCS : C ⊆ S) (hC : IsCompact C) (hne : C.Nonempty)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hCconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C)
    (P : ι → Set X) (hP : ∀ i, P i ⊆ C) (assign : X → ι)
    (hassign : ∀ x ∈ C, x ∈ P (assign x)) {i : ι} (hPi : IsCompact (P i))
    (hPiconv : ∀ a ∈ P i, ∀ b ∈ P i, segment a b ⊆ P i) :
    let Q := liftAlongProjection S C P (treeProjection h hC hne hCconv) assign i
    IsCompact Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, segment a b ⊆ Q := by
  let p := treeProjection h hC hne hCconv
  let Q := liftAlongProjection S C P p assign i
  have hpC (x : X) : p x ∈ C := treeProjection_mem h hC hne hCconv x
  have hpfix {x : X} (hx : x ∈ C) : p x = x := treeProjection_eq_self h hC hne hCconv hx
  have hpP {x : X} (hx : x ∈ Q) : p x ∈ P i := by
    rcases hx with hx | hx
    · simpa only [hpfix (hP _ hx)] using hx
    · have he : assign (p x) = i := hx.2
      simpa only [he] using hassign (p x) (hpC x)
  have hQS : Q ⊆ S := by
    rintro x (hx | hx)
    · exact hCS (hP i hx)
    · exact hx.1.1
  have hbad : IsOpen {x | x ∉ C ∧ assign (p x) ≠ i} := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxC, hi⟩
    have hpos : 0 < dist x (p x) := dist_pos.mpr (fun he ↦ hxC (he.symm ▸ hpC x))
    refine ⟨dist x (p x), hpos, fun y hy ↦ ?_⟩
    have hy' := mem_ball.mp hy
    rw [dist_comm y x] at hy'
    have hpe : p y = p x := treeProjection_eq_of_dist_lt h hC hne hCconv hy'
    refine ⟨fun hyC ↦ ?_, hpe ▸ hi⟩
    have hey : y = p x := (hpfix hyC).symm.trans hpe
    rw [hey] at hy'
    exact (lt_irrefl _) hy'
  have hQ : Q = (S ∩ p ⁻¹' P i) \ {x | x ∉ C ∧ assign (p x) ≠ i} := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨hQS hx, hpP hx⟩, ?_⟩
      rcases hx with hx | hx
      · exact fun he ↦ he.1 (hP i hx)
      · exact fun he ↦ he.2 hx.2
    · rintro ⟨⟨hxS, hp⟩, hx⟩
      by_cases hxC : x ∈ C
      · exact Or.inl (hpfix hxC ▸ hp)
      · exact Or.inr ⟨⟨hxS, hxC⟩, Classical.byContradiction fun hi ↦ hx ⟨hxC, hi⟩⟩
  have hpcont : Continuous p := (lipschitz_treeProjection h hC hne hCconv).continuous
  have hQc : IsClosed Q := by
    rw [hQ]
    exact (hS.isClosed.inter (hPi.isClosed.preimage hpcont)).inter hbad.isClosed_compl
  refine ⟨hQc.isCompact, fun x hx y hy ↦ ?_⟩
  have hleg (x : X) (hx : x ∈ Q) : segment x (p x) ⊆ Q := by
    intro z hz
    have hpe : p z = p x := treeProjection_eq_along_projecting_segment h hC hne hCconv hz
    by_cases hzC : z ∈ C
    · exact Or.inl (((hpfix hzC).symm.trans hpe).symm ▸ hpP hx)
    · refine Or.inr ⟨⟨hSconv x (hQS hx) (p x) (hCS (hpC x)) hz, hzC⟩, ?_⟩
      change assign (p z) = i
      rw [hpe]
      rcases hx with hx | hx
      · exfalso
        have hfix := hpfix (hP i hx)
        rw [hfix, mem_segment_iff, dist_self] at hz
        have he : z = x := dist_eq_zero.mp (le_antisymm
          (by linarith [dist_nonneg (x := x) (y := z)]) dist_nonneg)
        exact hzC (he.symm ▸ hP i hx)
      · exact hx.2
  intro z hz
  rcases segment_subset_union_segments h.1 x y (p x) hz with hz | hz
  · exact hleg x hx hz
  rcases segment_subset_union_segments h.1 (p x) y (p y) hz with hz | hz
  · exact Or.inl (hPiconv _ (hpP hx) _ (hpP hy) hz)
  · exact hleg y hy (segment_comm (p y) y ▸ hz)

omit [CompactSpace X] in
/-- Restoring grafts of height at most `a` increases a piece's covering radius by
at most `a`. -/
theorem liftAlongProjection_subset_closedBall {S C : Set X} {P : ι → Set X}
    {p : X → X} {assign : X → ι} (hpC : ∀ x, p x ∈ C)
    (hassign : ∀ x ∈ C, x ∈ P (assign x)) {i : ι} {v : X} {R a : ℝ} (ha : 0 ≤ a)
    (hPi : P i ⊆ closedBall v R) (hheight : ∀ x ∈ S, dist x (p x) ≤ a) :
    liftAlongProjection S C P p assign i ⊆ closedBall v (R + a) := by
  rintro x (hx | hx)
  · exact mem_closedBall.mpr ((mem_closedBall.mp (hPi hx)).trans (by linarith))
  · have he : assign (p x) = i := hx.2
    have hp : p x ∈ P i := by simpa only [he] using hassign (p x) (hpC x)
    have hxp := hheight x hx.1.1
    have hpv := mem_closedBall.mp (hPi hp)
    exact mem_closedBall.mpr (by linarith [dist_triangle x (p x) v])

omit [MetricSpace X] [CompactSpace X] in
/-- Restoring grafts to a finite partition with null shared boundaries preserves
additivity of the total measure. -/
theorem measure_liftAlongProjection_eq_sum [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) {S C : Set X} {P : ι → Set X} {p : X → X} {assign : X → ι}
    (hCS : C ⊆ S) (hP : ∀ i, P i ⊆ C) (hassign : ∀ x ∈ C, x ∈ P (assign x))
    (hmeas : ∀ i, MeasurableSet (liftAlongProjection S C P p assign i))
    (hnull : ∀ i j, i ≠ j → μ (P i ∩ P j) = 0) :
    μ S = ∑ i, μ (liftAlongProjection S C P p assign i) := by
  have hdis : Pairwise (fun i j ↦
      AEDisjoint μ (liftAlongProjection S C P p assign i) (liftAlongProjection S C P p assign j)) := by
    intro i j hij
    change μ (liftAlongProjection S C P p assign i ∩ liftAlongProjection S C P p assign j) = 0
    rw [liftAlongProjection_inter_of_ne hP hij]
    exact hnull i j hij
  have he := measure_iUnion₀ hdis (fun i ↦ (hmeas i).nullMeasurableSet)
  rw [iUnion_liftAlongProjection hCS hP hassign, tsum_fintype] at he
  exact he

end Burning

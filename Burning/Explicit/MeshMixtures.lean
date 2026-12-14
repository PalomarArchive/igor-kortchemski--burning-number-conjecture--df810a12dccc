/-
Local integral mixtures obtained from a feasible binned fractional cover.

Each list entry comes from one selected column.  In particular, no ball is
duplicated when the column type itself contains duplicate geometric data.
-/
module

public import Burning.Explicit.MeshDecomposition
public import Burning.BinnedBallCertificate
public import Burning.Explicit.CoverNormalization

public section

namespace Burning.FixedMesh

open Set Metric
open BinnedBallCertificate CoverNormalization
open scoped BigOperators

private noncomputable def columnCover {X I Q : Type*} [MetricSpace X]
    {piece : I → Set X} {demand : I → Finset X} {k : ℕ} {radius : Q → ℝ} {i : I}
    (F : Finset (Σ q : Q, Trace piece demand k radius q i)) : List (CoverBall X) :=
  F.toList.map fun z => ⟨traceCentre z.2, (k : ℝ) * radius z.1⟩

private lemma radiusTail_columnCover {X I Q : Type*} [MetricSpace X]
    [Fintype Q] [LinearOrder Q] {piece : I → Set X} {demand : I → Finset X} {k : ℕ}
    {radius : Q → ℝ} (hr : StrictMono radius) (hk : 0 < (k : ℝ)) {i : I}
    (F : Finset (Σ q : Q, Trace piece demand k radius q i)) (q : Q) :
    radiusTail ((k : ℝ) * radius q) (columnCover F) =
      (F.filter fun z => q ≤ z.1).card := by
  classical
  have hnodup := F.nodup_toList.card_eq_countP
    (P := fun z : Σ q : Q, Trace piece demand k radius q i =>
      (k : ℝ) * radius q ≤ (k : ℝ) * radius z.1)
  have hp (z : Σ q : Q, Trace piece demand k radius q i) :
      (k : ℝ) * radius q ≤ (k : ℝ) * radius z.1 ↔ q ≤ z.1 := by
    rw [mul_le_mul_iff_right₀ hk, hr.le_iff_le]
  calc
    radiusTail ((k : ℝ) * radius q) (columnCover F) =
        List.countP (fun z => decide ((k : ℝ) * radius q ≤ (k : ℝ) * radius z.1))
          F.toList := by
      simp only [columnCover, radiusTail, List.map_map]
      rw [List.countP_map]
      rfl
    _ = (F.toList.toFinset.filter fun z =>
        (k : ℝ) * radius q ≤ (k : ℝ) * radius z.1).card := hnodup.symm
    _ = (F.filter fun z => q ≤ z.1).card := by
      simp only [Finset.toList_toFinset]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro z _
      simp only [hp z]

private lemma weighted_radiusTail_columnCover {X I Q : Type*} [MetricSpace X]
    [Fintype Q] [LinearOrder Q] {piece : I → Set X} {demand : I → Finset X} {k : ℕ}
    {radius : Q → ℝ} (hr : StrictMono radius) (hk : 0 < (k : ℝ)) {i : I}
    [DecidableEq (Σ q : Q, Trace piece demand k radius q i)]
    (F : Finset (Σ q : Q, Trace piece demand k radius q i)) (q : Q) (w : ℝ) :
    w * (radiusTail ((k : ℝ) * radius q) (columnCover F) : ℝ) =
      ∑ z, if q ≤ z.1 then w * TraceIntegrality.coverIncidence F z else 0 := by
  classical
  rw [radiusTail_columnCover hr hk]
  calc
    w * ((F.filter fun z => q ≤ z.1).card : ℝ) =
        ∑ z ∈ F.filter fun z => q ≤ z.1, w := by simp [mul_comm]
    _ = ∑ z, if q ≤ z.1 then w * TraceIntegrality.coverIncidence F z else 0 := by
      rw [Finset.sum_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · apply Finset.sum_congr rfl
        intro z hz
        by_cases hq : q ≤ z.1 <;>
          simp [TraceIntegrality.coverIncidence, hq, hz]
      · intro z _ hz
        simp [TraceIntegrality.coverIncidence, hz]

/-- A feasible binned fractional cover is dominated by independent local
mixtures of actual closed-ball covers.  At every bin, the expected aggregate
number of balls at that bin or above is at most the sum of the corresponding
fractional budgets. -/
theorem exists_binned_cover_mixtures
    {X I Q : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype I] [Fintype Q] [LinearOrder Q]
    {piece : I → Set X} {demand : I → Finset X} {k : ℕ} {radius budget : Q → ℝ}
    (h : TreeMetric X) (origin : I → X)
    (u : (q : Q) → Column piece demand k radius q → ℝ)
    (hu : ∀ q col, 0 ≤ u q col)
    (hbudget : ∀ q, ∑ col, u q col ≤ budget q)
    (hcover : ∀ d, 1 ≤ ∑ q, ∑ col, u q col * incidence col d)
    (hk : 0 < (k : ℝ)) (hr : StrictMono radius) :
    ∃ (support : (i : I) → Finset ((Σ q : Q, Trace piece demand k radius q i) → ℝ))
      (covers : (i : I) → {v // v ∈ support i} → List (CoverBall X))
      (weights : (i : I) → {v // v ∈ support i} → ℝ),
      (∀ i v x, x ∈ demand i → ∃ b ∈ covers i v, dist b.centre x ≤ b.radius) ∧
      (∀ i v, 0 ≤ weights i v) ∧
      (∀ i, ∑ v, weights i v = 1) ∧
      ∀ q : Q,
        (∑ i, ∑ v, weights i v *
          (radiusTail ((k : ℝ) * radius q) (covers i v) : ℝ)) ≤
            ∑ q' ∈ Finset.univ.filter fun q' => q ≤ q', budget q' := by
  classical
  let ul : (i : I) → (Σ q : Q, Trace piece demand k radius q i) → ℝ :=
    fun i z => u z.1 ⟨i, z.2⟩
  have hul : ∀ i z, 0 ≤ ul i z := fun i z => hu z.1 ⟨i, z.2⟩
  have hcover' : ∀ i x, x ∈ demand i →
      1 ≤ ∑ z : Σ q : Q, Trace piece demand k radius q i,
        if dist x (traceCentre z.2) ≤ (k : ℝ) * radius z.1 then ul i z else 0 := by
    intro i x hx
    let d : TaggedDemand demand := ⟨i, ⟨x, hx⟩⟩
    have hd := hcover d
    rw [← transposed_weight_eq_incidence u d] at hd
    rw [Finset.sum_eq_single i] at hd
    · simpa [d, ul] using hd
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro z _
      dsimp [d]
      simp [Ne.symm hji]
    · simp
  have mixture (i : I) := exists_closedBall_cover_mixture h (origin i) (demand i)
    (fun z : Σ q : Q, Trace piece demand k radius q i => traceCentre z.2)
    (fun z => (k : ℝ) * radius z.1) (ul i) (hul i) (hcover' i)
  choose support weights hsupport hweights hunit hdom using mixture
  let integral (i : I) (v : {v // v ∈ support i}) :
      Finset (Σ q : Q, Trace piece demand k radius q i) :=
    Classical.choose (hsupport i v.1 v.2)
  have hintegral (i : I) (v : {v // v ∈ support i}) :
      v.1 = TraceIntegrality.coverIncidence (integral i v) ∧
      ∀ x ∈ demand i, ∃ z ∈ integral i v,
        x ∈ closedBall (traceCentre z.2) ((k : ℝ) * radius z.1) :=
    Classical.choose_spec (hsupport i v.1 v.2)
  let covers (i : I) (v : {v // v ∈ support i}) := columnCover (integral i v)
  let mixWeights (i : I) (v : {v // v ∈ support i}) := weights i v.1
  refine ⟨support, covers, mixWeights, ?_, ?_, ?_, ?_⟩
  · intro i v x hx
    obtain ⟨z, hz, hxz⟩ := (hintegral i v).2 x hx
    refine ⟨⟨traceCentre z.2, (k : ℝ) * radius z.1⟩, ?_, ?_⟩
    · simp only [covers, columnCover, List.mem_map, Finset.mem_toList]
      exact ⟨z, hz, rfl⟩
    · simpa only [Metric.mem_closedBall, dist_comm] using hxz
  · intro i v
    exact hweights i v.1 v.2
  · intro i
    change (∑ v : {v // v ∈ support i}, weights i v.1) = 1
    rw [Finset.univ_eq_attach (support i), Finset.sum_attach]
    exact hunit i
  · intro q
    have hmixed (i : I) :
        (∑ v : {v // v ∈ support i}, mixWeights i v *
          (radiusTail ((k : ℝ) * radius q) (covers i v) : ℝ)) ≤
            ∑ z : Σ q : Q, Trace piece demand k radius q i,
              if q ≤ z.1 then ul i z else 0 := by
      calc
        _ = ∑ v : {v // v ∈ support i},
            ∑ z, if q ≤ z.1 then weights i v.1 * v.1 z else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          change mixWeights i v *
            (radiusTail ((k : ℝ) * radius q) (columnCover (integral i v)) : ℝ) = _
          rw [weighted_radiusTail_columnCover hr hk]
          simp only [← (hintegral i v).1]
          rfl
        _ = ∑ z, ∑ v : {v // v ∈ support i},
            if q ≤ z.1 then weights i v.1 * v.1 z else 0 := Finset.sum_comm
        _ = ∑ z, if q ≤ z.1 then
            (∑ v ∈ support i, weights i v * v z) else 0 := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases hq : q ≤ z.1
          · simp only [hq, ite_true]
            rw [Finset.univ_eq_attach (support i)]
            exact Finset.sum_attach (support i) (fun v => weights i v * v z)
          · simp [hq]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro z _
          by_cases hq : q ≤ z.1
          · simpa [hq, ul] using hdom i z
          · simp [hq]
    calc
      _ ≤ ∑ i, ∑ z : Σ q : Q, Trace piece demand k radius q i,
          if q ≤ z.1 then ul i z else 0 := Finset.sum_le_sum fun i _ => hmixed i
      _ = ∑ q' ∈ Finset.univ.filter fun q' => q ≤ q', ∑ col, u q' col := by
        simp only [Fintype.sum_sigma]
        rw [Finset.sum_comm]
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q' _
        by_cases hq : q ≤ q' <;> simp [hq, ul]
      _ ≤ ∑ q' ∈ Finset.univ.filter fun q' => q ≤ q', budget q' :=
        Finset.sum_le_sum fun q' _ => hbudget q'

/-- Fixed-mesh fractional feasibility gives local cover mixtures on the pieces
of a compiled decomposition.  The tail bound is already expressed in the
unrounded form used by the fixed-mesh argument. -/
theorem exists_mesh_cover_mixtures
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} {k : ℕ} (M : MeshDecomposition S k)
    (origin : Fin M.parts.length → X)
    (u : (q : Fin bins) →
      Column (fun i => M.parts.get i) M.demand k radius q → ℝ)
    (hu : ∀ q col, 0 ≤ u q col)
    (hbudget : ∀ q, ∑ col, u q col ≤ (1 - mesh) * (k : ℝ) * mesh)
    (hcover : ∀ d, 1 ≤ ∑ q, ∑ col, u q col * incidence col d)
    (hk : 0 < (k : ℝ)) :
    ∃ (support : (i : Fin M.parts.length) →
        Finset ((Σ q : Fin bins, Trace (fun i => M.parts.get i) M.demand k radius q i) → ℝ))
      (covers : (i : Fin M.parts.length) → {v // v ∈ support i} → List (CoverBall X))
      (weights : (i : Fin M.parts.length) → {v // v ∈ support i} → ℝ),
      (∀ i v x, x ∈ M.demand i → ∃ b ∈ covers i v, dist b.centre x ≤ b.radius) ∧
      (∀ i v, 0 ≤ weights i v) ∧
      (∀ i, ∑ v, weights i v = 1) ∧
      ∀ q : Fin bins,
        (∑ i, ∑ v, weights i v *
          (radiusTail ((k : ℝ) * radius q) (covers i v) : ℝ)) ≤
            (k : ℝ) * (outerRadius - radius q + mesh) := by
  obtain ⟨support, covers, weights, hcovers, hweights, hunit, htail⟩ :=
    exists_binned_cover_mixtures (piece := fun i => M.parts.get i) (demand := M.demand)
      h origin u hu hbudget hcover hk radius_strictMono
  refine ⟨support, covers, weights, hcovers, hweights, hunit, fun q => ?_⟩
  apply (htail q).trans
  have hfilter : (Finset.univ.filter fun q' : Fin bins => q ≤ q') = Finset.Ici q := by
    ext q'
    simp
  rw [hfilter]
  exact sum_tail_budgets_le k q

end Burning.FixedMesh

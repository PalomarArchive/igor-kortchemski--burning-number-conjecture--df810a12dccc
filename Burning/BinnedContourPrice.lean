module

public import Burning.BinnedBallCertificate
public import Burning.ContourSpanLimits
public import Burning.Geometry.BallPrice
public import Burning.AlternativeMassProfile

@[expose] public section

namespace Burning.BinnedBallCertificate

open Set Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus AlternativeMassProfile
open scoped ENNReal Interval NNReal

variable {X I : Type*} [MetricSpace X] [Fintype I]
variable {demand : I → Finset X}

/-- The nonnegative weight assigned to a point of one tagged demand set. -/
noncomputable def demandNNWeight (w : TaggedDemand demand → ℝ) (i : I) (x : X) : NNReal := by
  classical
  exact if hx : x ∈ demand i then Real.toNNReal (w ⟨i, x, hx⟩) else 0

/-- The maximum ball mass over all tagged pieces, as a function of normalized radius. -/
noncomputable def commonContourPrice (w : TaggedDemand demand → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  ((Finset.univ.sup fun i => demandPrice (demand i) (demandNNWeight w i) ((k : ℝ) * r) : NNReal) : ℝ)

theorem commonContourPrice_nonneg (w : TaggedDemand demand → ℝ) (k : ℕ) (r : ℝ) :
    0 ≤ commonContourPrice w k r := NNReal.coe_nonneg _

theorem commonContourPrice_mono (w : TaggedDemand demand → ℝ) (k : ℕ) :
    Monotone (commonContourPrice w k) := by
  intro r s hrs
  change ((Finset.univ.sup fun i => demandPrice (demand i) (demandNNWeight w i) ((k : ℝ) * r) : NNReal) : ℝ) ≤ _
  rw [commonContourPrice, NNReal.coe_le_coe]
  exact Finset.sup_le fun i hi =>
    (demandPrice_mono (demand i) (demandNNWeight w i) (mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg k))).trans
      (Finset.le_sup (f := fun i => demandPrice (demand i) (demandNNWeight w i) ((k : ℝ) * s)) hi)

/-- The finite trace sum and binned atomic mass agree at every radius. -/
theorem pieceBallMass_eq_trace_weight {w : TaggedDemand demand → ℝ} (hw : ∀ x, 0 ≤ w x)
    (r : ℝ) (i : I) (c : X) :
    pieceBallMass w r i c = ((∑ x ∈ closedBallTrace (demand i) c r, demandNNWeight w i x : NNReal) : ℝ) := by
  classical
  have htrace : closedBallTrace (demand i) c r = (demand i).filter (· ∈ closedBall c r) := by
    ext x; exact mem_closedBallTrace.trans Finset.mem_filter.symm
  rw [pieceBallMass, htrace, NNReal.coe_sum, Finset.sum_filter, ← Finset.sum_attach (demand i)]
  simp only [Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : dist (x : X) c ≤ r
  · simp [hx, demandNNWeight, x.property, Metric.mem_closedBall, hw]
  · simp [hx, Metric.mem_closedBall]

variable [MeasurableSpace X] [BorelSpace X]

/-- Every ball in a piece is dominated by the common normalized price. -/
theorem pieceMeasure_closedBall_le_contourPrice {w : TaggedDemand demand → ℝ} (hw : ∀ x, 0 ≤ w x)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (i : I) (x : X) :
    (pieceMeasure demand w i (closedBall x ((k : ℝ) * r))).toReal ≤ commonContourPrice w k r := by
  rw [pieceMeasure_closedBall hw, pieceBallMass_eq_trace_weight hw, commonContourPrice, NNReal.coe_le_coe]
  exact (sum_closedBallTrace_le_demandPrice (demand i) (demandNNWeight w i) x
    (mul_nonneg (Nat.cast_nonneg k) hr)).trans
      (Finset.le_sup (f := fun i => demandPrice (demand i) (demandNNWeight w i) ((k : ℝ) * r)) (Finset.mem_univ _))

variable [CompactSpace X]

/-- The continuous-radius price at grid endpoints is bounded by the binned dual price,
since each tagged demand price is attained by a physical ball on its own piece. -/
theorem commonContourPrice_le_bin {piece : I → Set X} {k : ℕ} {w : TaggedDemand demand → ℝ}
    (h : TreeMetric X) (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ i, IsCompact (piece i)) (hne : ∀ i, (piece i).Nonempty)
    (hconv : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, RealTree.segment x y ⊆ piece i)
    (hNP : ∀ i, (demand i : Set X) ⊆ piece i)
    {M : Fin (NormalizedGrid.intervalCount k) → ℝ} (hM0 : ∀ q, 0 ≤ M q)
    (hM : ∀ q (col : Column piece demand k (gridRadius k) q), columnMass w col ≤ M q)
    (q : Fin (NormalizedGrid.intervalCount k)) (hr : 0 ≤ gridRadius k q) :
    commonContourPrice w k (gridRadius k q) ≤ M q := by
  rw [commonContourPrice, ← Real.coe_toNNReal (M q) (hM0 q), NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  obtain ⟨c, hci, he⟩ := exists_closedBallTrace_sum_eq_demandPrice h (hc i) (hne i) (hconv i)
    (demand i) (hNP i) (demandNNWeight w i) (mul_nonneg (Nat.cast_nonneg k) hr)
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal (M q) (hM0 q), ← he, ← pieceBallMass_eq_trace_weight hw, ← pieceMeasure_closedBall hw]
  exact pieceMeasure_closedBall_le hw hM hci q

/-- The grid-normalized price satisfies the continuous primitive budget up to
its reserve radius by the upper endpoint sum over the actual grid. -/
noncomputable def commonNormalizedPrice {piece : I → Set X} {k : ℕ} {w : TaggedDemand demand → ℝ}
    (h : TreeMetric X) (hk : 0 < k) (hR : 0 < NormalizedGrid.reserveRadius k)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ i, IsCompact (piece i)) (hne : ∀ i, (piece i).Nonempty)
    (hconv : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, RealTree.segment x y ⊆ piece i)
    (hNP : ∀ i, (demand i : Set X) ⊆ piece i)
    {M : Fin (NormalizedGrid.intervalCount k) → ℝ} (hM0 : ∀ q, 0 ≤ M q)
    (hM : ∀ q (col : Column piece demand k (gridRadius k) q), columnMass w col ≤ M q)
    (hbudget : (∑ q, gridWidth k q * M q) = 1) : NormalizedPrice (NormalizedGrid.reserveRadius k) where
  M := commonContourPrice w k
  radius_pos := hR
  radius_le_one := (NormalizedGrid.reserveRadius_lt_one hk).le
  monotone := (commonContourPrice_mono w k).monotoneOn _
  nonneg r _ := commonContourPrice_nonneg w k r
  integrable := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (commonContourPrice_mono w k).intervalIntegrable
  primitive_le := by
    let N := NormalizedGrid.intervalCount k
    let P := commonContourPrice w k
    have hsplit : (∑ j ∈ Finset.range N,
        ∫ r in NormalizedGrid.endpoint k j..NormalizedGrid.endpoint k (j+1), P r) =
        primitive P (NormalizedGrid.reserveRadius k) := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _ => (commonContourPrice_mono w k).intervalIntegrable),
        NormalizedGrid.endpoint_zero_of_nonneg hR.le,
        NormalizedGrid.endpoint_intervalCount hk, primitive]
    rw [← hsplit, ← Fin.sum_univ_eq_sum_range] at *
    calc
      _ ≤ ∑ j : Fin N, gridWidth k j * M j := by
        apply Finset.sum_le_sum
        intro j _
        let a := NormalizedGrid.endpoint k j
        let b := NormalizedGrid.endpoint k ((j : ℕ)+1)
        have hab : a ≤ b := NormalizedGrid.endpoint_mono k (Nat.le_succ j)
        have hb0 : 0 ≤ gridRadius k j := by
          change 0 ≤ b
          rw [← NormalizedGrid.endpoint_zero_of_nonneg hR.le]
          exact NormalizedGrid.endpoint_mono k (Nat.zero_le _)
        have hb : P b ≤ M j := commonContourPrice_le_bin h hw hc hne hconv hNP hM0 hM j hb0
        change (∫ r in a..b, P r) ≤ (b-a) * M j
        calc
          _ ≤ ∫ _r in a..b, M j := intervalIntegral.integral_mono_on_of_le_Ioo hab
            (commonContourPrice_mono w k).intervalIntegrable intervalIntegrable_const
            (fun r hr => (commonContourPrice_mono w k hr.2.le).trans hb)
          _ = _ := by simp
      _ = 1 := hbudget

end Burning.BinnedBallCertificate

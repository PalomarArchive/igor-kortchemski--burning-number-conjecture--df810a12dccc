module

public import Burning.BinnedContourPrice
import Mathlib.Topology.Order.Lattice

public section

namespace Burning.BinnedBallCertificate

open Set Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus
open scoped NNReal

variable {X I : Type*} [MetricSpace X] [Fintype I] {demand : I → Finset X}

/-- A finite family of demand sets has a right-continuous common price. -/
theorem commonContourPrice_rightContinuous (w : TaggedDemand demand → ℝ)
    (k : ℕ) (s : ℝ) : ContinuousWithinAt (commonContourPrice w k) (Ici s) s := by
  have hscale : MapsTo (fun r : ℝ => (k : ℝ) * r) (Ici s) (Ici ((k : ℝ) * s)) :=
    fun _ hr => mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)
  have hcont : ContinuousWithinAt (fun r : ℝ => (k : ℝ) * r) (Ici s) s :=
    (continuous_const.mul continuous_id).continuousWithinAt
  let value (i : I) (r : ℝ) := demandPrice (demand i) (demandNNWeight w i) ((k : ℝ) * r)
  have hvalue (i : I) : ContinuousWithinAt (fun r => (value i r : ℝ)) (Ici s) s :=
    continuous_subtype_val.continuousAt.comp_continuousWithinAt
      ((demandPrice_rightContinuous (demand i) (demandNNWeight w i) ((k : ℝ) * s)).comp
        hcont hscale)
  change ContinuousWithinAt (fun r => ((Finset.univ.sup (fun i => value i r) : ℝ≥0) : ℝ))
    (Ici s) s
  suffices ∀ t : Finset I, ContinuousWithinAt
      (fun r => ((t.sup (fun i => value i r) : ℝ≥0) : ℝ)) (Ici s) s from this _
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_eq_zero, NNReal.coe_zero] using
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici s) s)
  | insert i t _ ih =>
      simpa only [Finset.sup_insert, NNReal.coe_max] using (hvalue i).sup ih

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every continuous-radius demand price is attained by a physical ball
in one of the pieces. -/
theorem exists_pieceMeasure_closedBall_eq_contourPrice [Nonempty I]
    {piece : I → Set X} (h : TreeMetric X)
    (hc : ∀ i, IsCompact (piece i)) (hne : ∀ i, (piece i).Nonempty)
    (hconv : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, RealTree.segment x y ⊆ piece i)
    (hNP : ∀ i, (demand i : Set X) ⊆ piece i)
    {w : TaggedDemand demand → ℝ} (hw : ∀ x, 0 ≤ w x)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (i : I) (c : X), c ∈ piece i ∧
      (pieceMeasure demand w i (closedBall c ((k : ℝ) * r))).toReal =
        commonContourPrice w k r := by
  let value := fun i =>
    demandPrice (demand i) (demandNNWeight w i) ((k : ℝ) * r)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ value Finset.univ_nonempty
  obtain ⟨c, hci, he⟩ := exists_closedBallTrace_sum_eq_demandPrice h (hc i) (hne i)
    (hconv i) (demand i) (hNP i) (demandNNWeight w i) (mul_nonneg (Nat.cast_nonneg k) hr)
  refine ⟨i, c, hci, ?_⟩
  rw [pieceMeasure_closedBall hw, pieceBallMass_eq_trace_weight hw, he]
  change (value i : ℝ) = ((Finset.univ.sup value : ℝ≥0) : ℝ)
  exact congrArg NNReal.toReal (le_antisymm (Finset.le_sup hi) (Finset.sup_le hmax))

/-- An upper endpoint sum over an equally spaced mesh bounds the integral
of a monotone price. -/
theorem primitive_uniformMesh_le (P : ℝ → ℝ) (hP : Monotone P)
    {b : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (M : Fin b → ℝ) (hbound : ∀ q, P (((q.val : ℝ) + 1) * z) ≤ M q) :
    primitive P ((b : ℝ) * z) ≤ ∑ q, z * M q := by
  let endpoint (j : ℕ) := (j : ℝ) * z
  have hsplit : (∑ j ∈ Finset.range b, ∫ r in endpoint j..endpoint (j+1), P r) =
      primitive P ((b : ℝ) * z) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ => hP.intervalIntegrable)]
    simp [endpoint, primitive]
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro q _
  have hwidth : endpoint (q.val + 1) - endpoint q.val = z := by
    simp only [endpoint, Nat.cast_add, Nat.cast_one]
    ring
  have hle : endpoint q.val ≤ endpoint (q.val + 1) := by linarith
  calc
    _ ≤ ∫ _r in endpoint q.val..endpoint (q.val + 1), M q :=
      intervalIntegral.integral_mono_on_of_le_Ioo hle
        hP.intervalIntegrable intervalIntegrable_const
        (fun _ hr => (hP hr.2.le).trans (by simpa [endpoint] using hbound q))
    _ = _ := by simp [hwidth]

/-- A dual certificate at equally spaced radii yields the integral budget
for the common price on the full interval. -/
theorem primitive_commonContourPrice_le_of_uniformMesh [Nonempty I]
    {piece : I → Set X} (h : TreeMetric X)
    (hc : ∀ i, IsCompact (piece i)) (hne : ∀ i, (piece i).Nonempty)
    (hconv : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, RealTree.segment x y ⊆ piece i)
    (hNP : ∀ i, (demand i : Set X) ⊆ piece i)
    {w : TaggedDemand demand → ℝ} (hw : ∀ x, 0 ≤ w x)
    {k b : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {M : Fin b → ℝ}
    (hprice : ∀ q (col : Column piece demand k (fun j : Fin b => ((j.val : ℝ) + 1) * z) q),
      columnMass w col ≤ M q)
    (hbudget : (∑ q, z * M q) ≤ 1) :
    primitive (commonContourPrice w k) ((b : ℝ) * z) ≤ 1 := by
  refine (primitive_uniformMesh_le _ (commonContourPrice_mono w k) hz M ?_).trans hbudget
  intro q
  have hr : 0 ≤ ((q.val : ℝ) + 1) * z := mul_nonneg (by positivity) hz
  obtain ⟨i, c, hci, he⟩ := exists_pieceMeasure_closedBall_eq_contourPrice h hc hne hconv
    hNP hw k hr
  rw [← he]
  exact pieceMeasure_closedBall_le hw hprice hci q

/-- Infeasibility on a uniform mesh produces common-price weights with total
mass above the shared budget and integral up to the last mesh point at most one. -/
theorem exists_commonContourPrice_of_uniformMesh_infeasible [Nonempty I]
    {piece : I → Set X} (h : TreeMetric X)
    (hc : ∀ i, IsCompact (piece i)) (hne : ∀ i, (piece i).Nonempty)
    (hconv : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, RealTree.segment x y ⊆ piece i)
    (hNP : ∀ i, (demand i : Set X) ⊆ piece i)
    {k b : ℕ} (hk : 0 < k) (hb : 0 < b) {z α : ℝ} (hz : 0 < z) (hα : 0 ≤ α)
    (hbad : ¬ ∃ u : (q : Fin b) →
        Column piece demand k (fun j : Fin b => ((j.val : ℝ) + 1) * z) q → ℝ,
      (∀ q col, 0 ≤ u q col) ∧ (∀ q, ∑ col, u q col ≤ α * z) ∧
      (∀ d, 1 ≤ ∑ q, ∑ col, u q col * incidence col d)) :
    ∃ w : TaggedDemand demand → ℝ, (∀ d, 0 ≤ w d) ∧ α < ∑ d, w d ∧
      primitive (commonContourPrice w k) ((b : ℝ) * z) ≤ 1 := by
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨w, M, _, hw, _, hprice, _, hsum, htotal⟩ :=
    exists_normalized_certificate_of_infeasible hne hk
      (fun q : Fin b => mul_pos (by positivity : 0 < (q.val : ℝ) + 1) hz)
      hNP (fun _ => z) (fun _ => hz) hα hbad
  exact ⟨w, hw, htotal,
    primitive_commonContourPrice_le_of_uniformMesh h hc hne hconv hNP hw hz.le
      (M := M) hprice hsum.le⟩

end Burning.BinnedBallCertificate

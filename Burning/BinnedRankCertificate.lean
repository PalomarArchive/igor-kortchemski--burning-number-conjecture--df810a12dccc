module

public import Burning.BinnedContourPrice
public import Burning.AssemblyAtomicLimits
public import Burning.BinnedRankBudget

@[expose] public section

namespace Burning.BinnedBallCertificate

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus AlternativeMassProfile NormalizedGrid
open scoped ENNReal Interval NNReal Topology

universe u

variable {p : UncoveredPiece.{u}} [MeasurableSpace p.X] [BorelSpace p.X]
variable {I : Type*} [Fintype I] {demand : I → Finset p.X}

/-- The nonnegative weights of the binned dual, indexed by the demands of one piece. -/
noncomputable def contourWeight (w : TaggedDemand demand → ℝ) (i : I) (x : demand i) : NNReal :=
  Real.toNNReal (w ⟨i, x⟩)

omit [BorelSpace p.X] in
theorem contourAtomicMeasure_eq_pieceMeasure {w : TaggedDemand demand → ℝ} (hw : ∀ x, 0 ≤ w x)
    (i : I) : (contourAtomicMeasure (fun x : demand i => (x : p.X)) (contourWeight w i)).toMeasure =
      pieceMeasure demand w i := by
  rw [contourAtomicMeasure_toMeasure, pieceMeasure]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.ofReal_eq_coe_nnreal (hw ⟨i, x⟩)]
  rw [contourWeight, Real.toNNReal_of_nonneg (hw ⟨i, x⟩)]

/-- The skeletal length of a finite span in the rank-normalized metric. -/
theorem rank_lengthMeasure_span (hk : 0 < (p.k : ℝ)) {m : ℕ} (x : Fin (m+1) → p.X) :
    @RealTree.lengthMeasure p.X (pieceRankMetric p hk) _ _ (span x) =
      ENNReal.ofReal (normalizedLength (span x) p.k) := by
  have hTree := (@treeMetric_scaled_iff _ p.metric _ (one_div_pos.mpr hk)).mpr p.tree
  rw [← @span_scaled p.X p.metric (1 / (p.k : ℝ)) (one_div_pos.mpr hk) _ x,
    @length_span p.X (pieceRankMetric p hk) _ _ _ hTree m x]
  congr 1
  rw [span_scaled]
  exact (normalizedLength_span p.tree x hk).symm

/-- The exact certificate and finite measure witnesses produced from binned data. -/
structure RankBinnedOutput (p : UncoveredPiece.{u}) [MeasurableSpace p.X] [BorelSpace p.X]
    (hk : 0 < (p.k : ℝ)) {I : Type*} [Fintype I] (piece : I → Set p.X)
    (demand : I → Finset p.X) (w : TaggedDemand demand → ℝ) (B : ℝ) where
  certificate : RankAtomicCertificate p hk I
  piece_eq : ∀ i, @AtomicDualCertificate.piece _ _ _ (pieceRankMetric p hk) _ _ _ certificate i = piece i
  k_eq : @AtomicDualCertificate.k _ _ _ (pieceRankMetric p hk) _ _ _ certificate = p.k
  B_eq : @AtomicDualCertificate.B _ _ _ (pieceRankMetric p hk) _ _ _ certificate = B
  zeta_eq : @AtomicDualCertificate.zeta _ _ _ (pieceRankMetric p hk) _ _ _ certificate = zeta p.k
  atom_mass : ∀ i, ((∑ x, contourWeight w i x : NNReal) : ℝ) =
    @AtomicDualCertificate.mass _ _ _ (pieceRankMetric p hk) _ _ _ certificate i
  atom_ball : ∀ i (x : p.X), x ∈ piece i → ∀ r ∈ Ioo (0 : ℝ) 1,
    (contourAtomicMeasure (fun y : demand i => (y : p.X)) (contourWeight w i)).toMeasure
        (@closedBall p.X (pieceRankMetric p hk).toPseudoMetricSpace x r) ≤
      ENNReal.ofReal ((@AtomicDualCertificate.price _ _ _ (pieceRankMetric p hk) _ _ _ certificate).M r)

/-- Convert exact binned dual weights and their normalized budget to the compact
subtree mass certificate and the finite contour atom witnesses. -/
noncomputable def rankCertificate_of_binned
    (hk : 0 < (p.k : ℝ)) (hζ : zeta p.k < 1 / 6) {B : ℝ} (hB : 2 ≤ B)
    (piece : I → Set p.X) {m : I → ℕ} (sample : ∀ i, Fin (m i + 1) → p.X)
    (hSpan : ∀ i, span (sample i) = piece i)
    (hL : ∀ i, normalizedLength (piece i) p.k ∈ Icc B (3*B))
    (hLsum : ∑ i, normalizedLength (piece i) p.k ≤ (p.k : ℝ))
    (hNP : ∀ i, (demand i : Set p.X) ⊆ piece i)
    {w : TaggedDemand demand → ℝ} (hw : ∀ x, 0 ≤ w x)
    {M : Fin (intervalCount p.k) → ℝ} (hM0 : ∀ q, 0 ≤ M q)
    (hM : ∀ q (col : Column piece demand p.k (gridRadius p.k) q), columnMass w col ≤ M q)
    (hbudget : (∑ q, gridWidth p.k q * M q) = 1)
    (hMass : (1 - zeta p.k) * (p.k : ℝ) < ∑ x, w x) :
    RankBinnedOutput p hk piece demand w B := by
  have hkNat : 0 < p.k := by exact_mod_cast hk
  have hR : 0 < reserveRadius p.k := by unfold reserveRadius; linarith
  have hseg (x y : p.X) := ((treeMetric_iff _).mp p.tree x y).1
  have hPc (i : I) : IsCompact (piece i) := (hSpan i) ▸ RealTree.isCompact_span p.tree.1 hseg (sample i)
  have hPn (i : I) : (piece i).Nonempty := (hSpan i) ▸ RealTree.span_nonempty (sample i)
  have hPv (i : I) : ∀ x ∈ piece i, ∀ y ∈ piece i, RealTree.segment x y ⊆ piece i := by
    rw [← hSpan i]
    exact fun _ hx _ hy => RealTree.segment_subset_span p.tree.1 hseg _ hx hy
  let P := commonNormalizedPrice p.tree hkNat hR hw hPc hPn hPv hNP hM0 hM hbudget
  let σ (i : I) : FiniteMeasure (piece i) := contourAtomicMeasure
    (fun x : demand i => (⟨x, hNP i x.property⟩ : piece i)) (contourWeight w i)
  have hσmass (i : I) : ((σ i).toMeasure univ).toReal = ((∑ x, contourWeight w i x : NNReal) : ℝ) := by
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, contourAtomicMeasure_mass]
  have hLen (i : I) : @RealTree.lengthMeasure p.X (pieceRankMetric p hk) _ _ (piece i) =
      ENNReal.ofReal (normalizedLength (piece i) p.k) := by
    rw [← hSpan i]
    exact rank_lengthMeasure_span hk (sample i)
  have hLenReal (i : I) : (@RealTree.lengthMeasure p.X (pieceRankMetric p hk) _ _ (piece i)).toReal =
      normalizedLength (piece i) p.k := by
    rw [hLen i, ENNReal.toReal_ofReal (by linarith [(hL i).1])]
  have hball (i : I) (x : p.X) {r : ℝ} (hr : 0 ≤ r) :
      (contourAtomicMeasure (fun y : demand i => (y : p.X)) (contourWeight w i)).toMeasure
          (@closedBall p.X (pieceRankMetric p hk).toPseudoMetricSpace x r) ≤ ENNReal.ofReal (P.M r) := by
    rw [contourAtomicMeasure_eq_pieceMeasure hw]
    change pieceMeasure demand w i (@closedBall p.X (scaledMetric (1 / (p.k : ℝ))
      (one_div_pos.mpr hk)).toPseudoMetricSpace x r) ≤ _
    rw [closedBall_dividedMetric _ hk]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (commonContourPrice_nonneg w p.k r)).mpr
      (pieceMeasure_closedBall_le_contourPrice hw p.k hr i x)
  have hConvScaled (i : I) (x : p.X) (hx : x ∈ piece i) (y : p.X) (hy : y ∈ piece i) :
      @RealTree.segment p.X (pieceRankMetric p hk) x y ⊆ piece i := by
    rw [pieceRankMetric, segment_scaled]
    exact hPv i x hx y hy
  let cert : RankAtomicCertificate p hk I :=
    @AtomicDualCertificate.mk I _ p.X (pieceRankMetric p hk) _ _ _
      (zeta p.k) p.k B piece hPc hPn hConvScaled
      (fun i => (hLen i).trans_ne ENNReal.ofReal_ne_top)
      (fun i => (hL i).1.trans_eq (hLenReal i).symm)
      (fun i => (hLenReal i).trans_le (hL i).2)
      (fun i => (σ i).toMeasure) (fun _ => inferInstance) P ?_ ?_ (zeta_nonneg _) hζ hk.le ?_ ?_
  · exact ⟨cert, fun _ => rfl, rfl, rfl, rfl, fun i => (hσmass i).symm,
      fun i x _ r hr => hball i x hr.1.le⟩
  · intro i x r hr
    have hmap := contourAtomicMeasure_map (f := (Subtype.val : piece i → p.X))
      measurable_subtype_coe (fun y : demand i => (⟨y, hNP i y.property⟩ : piece i))
      (contourWeight w i)
    have hb := hball i (x : p.X) hr.1.le
    change (σ i).map (Subtype.val : piece i → p.X) =
      contourAtomicMeasure (fun y : demand i => (y : p.X)) (contourWeight w i) at hmap
    rw [← hmap, FiniteMeasure.toMeasure_map,
      Measure.map_apply measurable_subtype_coe (@measurableSet_closedBall p.X
        (pieceRankMetric p hk).toPseudoMetricSpace _ _ _ _)] at hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (commonContourPrice_nonneg w p.k r))
  · exact (mul_le_mul_of_nonneg_left (reserveRadius_lt_one hkNat).le (by norm_num)).trans (by simpa using hB)
  · simp_rw [hσmass, NNReal.coe_sum, contourWeight, fun i x => Real.coe_toNNReal _ (hw ⟨i, x⟩)]
    simpa only [Fintype.sum_sigma] using hMass
  · simpa only [hLenReal] using hLsum

end Burning.BinnedBallCertificate

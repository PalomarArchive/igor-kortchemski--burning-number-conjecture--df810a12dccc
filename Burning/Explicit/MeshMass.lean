module

public import Burning.Explicit.CommonPrice
public import Burning.Explicit.MeshDecomposition
public import Burning.Explicit.DeficitNormalization
import Burning.FiniteAtomicMass
import Burning.MassLengthBridge
import Burning.Geometry.FewCertificate

public section

namespace Burning.FixedMesh

open Set Metric MeasureTheory BGW.ContinuumTrees
open BinnedBallCertificate PriceCalculus
open scoped ENNReal Interval

variable {X I : Type*} [baseMetric : MetricSpace X] [baseCompact : CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]
variable [Fintype I] {demand : I → Finset X}

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The mass assigned to a piece is exactly the sum of its demand weights. -/
theorem pieceMeasure_real_eq_sum {C : Set X} {i : I} (hsub : (demand i : Set X) ⊆ C)
    {w : TaggedDemand demand → ℝ} (hw : ∀ d, 0 ≤ w d) :
    (pieceMeasure demand w i C).toReal = ∑ x : demand i, w ⟨i, x⟩ := by
  have hpoint (x : demand i) : (Measure.dirac (x : X)) C = 1 :=
    Measure.dirac_apply_of_mem (hsub x.property)
  simp only [pieceMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, hpoint, mul_one]
  rw [ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_ofReal (hw ⟨i, x⟩)
  · intro x _
    exact ENNReal.ofReal_ne_top

/-- At the last mesh radius the dual mass of a finite piece is bounded by
its normalized length divided by the square of that radius. -/
theorem pieceMeasure_mul_outerRadius_sq_le {C : Set X} {k : ℕ} (hk : 0 < (k : ℝ))
    (h : TreeMetric X) (hC : Piece C k) (hL : 2 * outerRadius ≤ normalizedLength C k)
    {w : TaggedDemand demand → ℝ} (hw : ∀ d, 0 ≤ w d) (i : I)
    (hprice : primitive (commonContourPrice w k) outerRadius ≤ 1) :
    (pieceMeasure demand w i C).toReal * outerRadius^2 ≤ normalizedLength C k := by
  obtain ⟨n, x, hx⟩ := exists_piece_span_succ hC
  let ell := normalizedLength C k
  let len := spanLength x
  let M := commonContourPrice w k
  have hM : Monotone M := commonContourPrice_mono w k
  have hlen : ell = len / (k : ℝ) := by
    change normalizedLength C k = spanLength x / (k : ℝ)
    unfold normalizedLength
    have hlen_nonneg : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ => infDist_nonneg
    rw [hx, length_span h, ENNReal.toReal_ofReal hlen_nonneg]
  have hell : 0 ≤ ell := div_nonneg ENNReal.toReal_nonneg hk.le
  have hrad : 2 * outerRadius ≤ ell := hL
  let metric := @scaledMetric X baseMetric (1 / (k : ℝ)) (one_div_pos.mpr hk)
  let compact := @compactSpace_scaled X baseMetric (1 / (k : ℝ)) (one_div_pos.mpr hk) baseCompact
  have hscaled : @TreeMetric X metric :=
    (@treeMetric_scaled_iff X baseMetric _ (one_div_pos.mpr hk)).mpr h
  have hx' : C = @span X metric _ x :=
    hx.trans (@span_scaled X baseMetric _ (one_div_pos.mpr hk) _ x).symm
  have hg (a b : X) := ((@treeMetric_iff X metric compact).mp hscaled a b).1
  have hK : IsCompact C := by
    let : MetricSpace X := metric
    let : CompactSpace X := compact
    rw [hx']
    exact RealTree.isCompact_span hscaled.1 hg x
  have hconv : ∀ a ∈ C, ∀ b ∈ C, @RealTree.segment X metric a b ⊆ C := by
    let : MetricSpace X := metric
    let : CompactSpace X := compact
    rw [hx']
    exact fun _ ha _ hb => RealTree.segment_subset_span hscaled.1 hg x ha hb
  have hLen : @RealTree.lengthMeasure X metric _ _ C = ENNReal.ofReal ell := by
    have hn : ell = @spanLength X metric n x := by
      calc
        _ = len / (k : ℝ) := hlen
        _ = (1 / (k : ℝ)) * len := by ring
        _ = _ := (@spanLength_scaled X baseMetric _ (one_div_pos.mpr hk) n x).symm
    calc
      _ = @RealTree.lengthMeasure X metric _ _ (@span X metric _ x) :=
        congrArg (fun P => @RealTree.lengthMeasure X metric _ _ P) hx'
      _ = ENNReal.ofReal (@spanLength X metric n x) := @length_span X metric compact _ _ hscaled n x
      _ = _ := congrArg ENNReal.ofReal hn.symm
  have hLenReal : (@RealTree.lengthMeasure X metric _ _ C).toReal = ell :=
    (congrArg ENNReal.toReal hLen).trans (ENNReal.toReal_ofReal hell)
  have hbound :
      (pieceMeasure demand w i C).toReal * outerRadius^2 ≤
        (@RealTree.lengthMeasure X metric _ _ C).toReal *
          primitive M outerRadius := by
    have hball : ∀ a ∈ C, ∀ s ∈ Ioo (0 : ℝ) 1,
        (pieceMeasure demand w i (@closedBall X metric.toPseudoMetricSpace a s)).toReal ≤ M s := by
      intro a _ s hs
      rw [@closedBall_dividedMetric X baseMetric _ hk]
      exact @pieceMeasure_closedBall_le_contourPrice X I baseMetric _ demand _ _ w hw k s hs.1.le i a
    have hint : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hM.intervalIntegrable
    have hfinite : @RealTree.lengthMeasure X metric _ _ C ≠ ⊤ := by
      rw [hLen]
      exact ENNReal.ofReal_ne_top
    have hL' : 2 * outerRadius ≤ (@RealTree.lengthMeasure X metric _ _ C).toReal :=
      hrad.trans_eq hLenReal.symm
    let : MetricSpace X := metric
    let : CompactSpace X := compact
    let : CompactSpace C := isCompact_iff_compactSpace.mp hK
    let : Nonempty C := hC.1.to_subtype
    exact mass_bound_subtree_of_finiteAtomic hscaled hK hC.1 hconv (pieceMeasure demand w i)
      hball hint (finiteAtomicEstimate (treeMetric_subtype hscaled hconv)) hfinite
      outerRadius_pos outerRadius_lt_one.le hL'
  rw [hLenReal] at hbound
  exact hbound.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprice hell)

variable {S : Set X} {k : ℕ}

/-- A fixed-mesh price certificate supplies the deficits of the original
pieces, before applying the common reserve-radius scaling. -/
noncomputable def MeshDecomposition.massDeficits
    (D : MeshDecomposition S k) (h : TreeMetric X) (hk : 0 < k)
    (w : TaggedDemand D.demand → ℝ) (hw : ∀ d, 0 ≤ w d)
    (htotal : (1 - mesh) * (k : ℝ) < ∑ d, w d)
    (hprice : primitive (commonContourPrice w k) outerRadius ≤ 1) :
    MassDeficit.Input (Fin D.parts.length) where
  zeta := mesh
  k := (k : ℝ)
  ell i := normalizedLength (D.parts.get i) k
  sigma i := (pieceMeasure D.demand w i (D.parts.get i)).toReal
  zeta_nonneg := mesh_pos.le
  zeta_lt := by norm_num [mesh]
  k_nonneg := Nat.cast_nonneg k
  ell_pos i := (by norm_num [pieceLength] : 0 < pieceLength).trans_le (D.length_lower i)
  sigma_nonneg _ := ENNReal.toReal_nonneg
  sigma_le i := by
    apply (le_div_iff₀ (sq_pos_of_pos outerRadius_pos)).2
    exact pieceMeasure_mul_outerRadius_sq_le (by exact_mod_cast hk) h (D.partPiece i)
      ((by norm_num [outerRadius, mesh, pieceLength] : 2 * outerRadius ≤ pieceLength).trans
        (D.length_lower i)) hw i hprice
  mass_sum := by
    simp_rw [pieceMeasure_real_eq_sum (D.demand_subset _) hw]
    rw [← Fintype.sum_sigma']
    exact htotal
  length_sum := D.length_sum.trans_le D.total_bound

end Burning.FixedMesh

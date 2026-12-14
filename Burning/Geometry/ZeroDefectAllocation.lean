module

public import Burning.Geometry.OriginalPrivateTrees
public import Burning.Geometry.NearestTerminalSites
public import Burning.SeparatedProof

public section

namespace Burning.PendantExtension

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

attribute [local instance] metricSpace

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable (base : ι → X) (ell : ι → ℝ)
variable [CompactSpace (Carrier base ell)] [MeasurableSpace (Carrier base ell)]
variable [BorelSpace (Carrier base ell)]

/-- If the budget remaining after paying for the capped stems is too small
for an internal original mark, all original marks are leaves of the original
tree, by the maximality of their hull. -/
theorem original_leaves_of_small_defect (tree : TreeMetric X)
    (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) (hcard : 3 ≤ Fintype.card ι)
    {R oldR Δ tipBound : ℝ} (hOldR : 0 < oldR)
    (d : CappedTerminalSites (grownMark base ell) R)
    {S candidates : Set X} (hS : IsCompact S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hbase : ∀ i, base i ∈ S) (hcandidates : leaves S ⊆ candidates)
    (hOldSep : ∀ i j, i ≠ j → 2 * oldR < dist (base i) (base j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * oldR < dist (Function.update base i y j) (Function.update base i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal)
    {U : Set (Carrier base ell)} (hF : indexedTreeSpan (grownMark base ell) ⊆ U)
    (hUfin : RealTree.lengthMeasure (Carrier base ell) U ≠ ⊤)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (grownMark base ell i) (grownMark base ell j))
    (hBudget : (RealTree.lengthMeasure (Carrier base ell) U).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    (hTip : ∀ i, ell i ≤ tipBound) (hGap : Δ + tipBound < R) :
    ∀ i, base i ∈ leaves S := by
  let μ := RealTree.lengthMeasure (Carrier base ell)
  let F := indexedTreeSpan (grownMark base ell)
  obtain ⟨d₀⟩ := exists_cappedTerminalSites tree base hOldR.le
  have hBaseSpan : indexedTreeSpan base ⊆ S := by
    intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    exact hSconv _ (hbase i) _ (hbase j) hx
  have hLeafSubset :=
    (d₀.privateTree_height_and_leaf_subset_of_maximal tree hS hBaseSpan hcandidates hOldR.le hOldSep hmax).2
  obtain ⟨_, _, hZB, _⟩ := d.terminal_sites_length_budget grown hF hUfin hSep hBudget
  have hB : 0 ≤ (μ U).toReal - (μ F).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hUfin (measure_mono hF))
  intro i
  apply hLeafSubset
  by_contra hInternal
  have hZero := (d₀.stem_zero_iff_internal tree hOldR hOldSep i).mpr hInternal
  have hOldGate : d₀.gate i = base i := by
    have h := d₀.site_dist i
    change d₀.stemLength i = _ at h
    rw [hZero] at h
    rcases le_total oldR (dist (base i) (d₀.gate i)) with hle | hle
    · rw [min_eq_left hle] at h
      linarith only [h, hOldR]
    · rw [min_eq_right hle] at h
      exact (dist_eq_zero.mp h.symm).symm
  have hGate := grown_gate_eq_old_gate base ell tree grown hEll hcard d d₀ i
  have hStem : d.stemLength i ≤ ell i := by
    have h := d.site_dist i
    change d.stemLength i = _ at h
    rw [hGate, hOldGate, dist_grownMark_old base ell hEll, dist_self, zero_add] at h
    exact h.trans_le (min_le_right _ _)
  have hz : R - d.stemLength i ≤ ∑ j, (R - d.stemLength j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (d.stemLength_le j)) (Finset.mem_univ _)
  change (∑ j, (R - d.stemLength j)) + ((μ U).toReal - (μ F).toReal) ≤ Δ at hZB
  linarith only [hZB, hB, hz, hStem, hTip i, hGap]

/-- In the absence of a close original pair, the leaves identified by the
small-defect argument give the strict separated cover of the original span. -/
theorem covers_span_of_no_close_pair_under_small_defect
    (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) {n k : ℕ} (hk : 3 ≤ k) (hCard : Fintype.card ι = k)
    {R oldR Δ tipBound : ℝ} (hR : R = (k : ℝ) - 1 / 2) (hOldR : 0 < oldR)
    (d : CappedTerminalSites (grownMark base ell) R)
    (sample : Fin (n + 1) → X) (hLength : spanLength sample ≤ (k : ℝ)^2)
    (hbase : ∀ i, base i ∈ span sample) {candidates : Set X}
    (hcandidates : leaves (span sample) ⊆ candidates)
    (hOldSep : ∀ i j, i ≠ j → 2 * oldR < dist (base i) (base j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * oldR < dist (Function.update base i y j) (Function.update base i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal)
    {U : Set (Carrier base ell)} (hF : indexedTreeSpan (grownMark base ell) ⊆ U)
    (hUfin : RealTree.lengthMeasure (Carrier base ell) U ≠ ⊤)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (grownMark base ell i) (grownMark base ell j))
    (hBudget : (RealTree.lengthMeasure (Carrier base ell) U).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    (hTip : ∀ i, ell i ≤ tipBound) (hGap : Δ + tipBound < R)
    (hNoClose : ∀ i j, i ≠ j → 2 * R < dist (base i) (base j)) :
    Covers (span sample) k := by
  have hSpan := indexedTreeSpan_eq_span sample
  have hS : IsCompact (span sample) := hSpan ▸ indexedTreeSpan_isCompact tree sample
  have hConv := hSpan ▸ indexedTreeSpan_convex tree sample
  have hLeaf := original_leaves_of_small_defect base ell tree grown hEll (hCard.symm ▸ hk)
    hOldR d hS hConv hbase hcandidates hOldSep hmax hF hUfin hSep hBudget hTip hGap
  let e : Fin k ≃ ι := (Fintype.equivFinOfCardEq hCard).symm
  exact covers_span_of_separated_leaves tree hk sample hLength (base ∘ e)
    (fun i => hLeaf (e i)) (fun i j h => hR ▸ hNoClose (e i) (e j) (fun he => h (e.injective he)))

/-- The (M=A=0) branch of §7.5 either already has the strict separated
cover, or spends one largest radius on an original close pair and obtains
the smaller representative family for its remaining central points. -/
theorem zero_defect_cover_or_close_pair_at_packing_scale
    (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) {n k H : ℕ} (hk : 3 ≤ k) (hCard : Fintype.card ι = k)
    (hH : 1 ≤ H) (hBig : 10^12 * H ≤ k)
    {R oldR Δ : ℝ} (hR : R = (k : ℝ) - 1 / 2) (hOldR : 0 < oldR)
    (d : CappedTerminalSites (grownMark base ell) R)
    (sample : Fin (n + 1) → X) (hLength : spanLength sample ≤ (k : ℝ)^2)
    (hbase : ∀ i, base i ∈ span sample) {candidates : Set X}
    (hcandidates : leaves (span sample) ⊆ candidates)
    (hOldSep : ∀ i j, i ≠ j → 2 * oldR < dist (base i) (base j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * oldR < dist (Function.update base i y j) (Function.update base i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal)
    {U : Set (Carrier base ell)} (hF : indexedTreeSpan (grownMark base ell) ⊆ U)
    (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hUfin : RealTree.lengthMeasure (Carrier base ell) U ≠ ⊤)
    (hImage : old base ell '' span sample ⊆ U)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (grownMark base ell i) (grownMark base ell j))
    (hBudget : (RealTree.lengthMeasure (Carrier base ell) U).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    (hTip : ∀ i, ell i ≤ (12000 : ℝ) * H) (hΔ : Δ ≤ (505 / 1000 : ℝ) * k) :
    let T := old base ell '' span sample
    Covers (span sample) k ∨ ∃ i j : ι, i ≠ j ∧ dist (base i) (base j) ≤ 2 * R ∧
      ∃ (D : Finset ι), D ⊆ ({i, j} : Finset ι)ᶜ ∧ D.card < 10 ∧
        ∃ c ∈ T, ∃ rep : D → T,
          (T ⊆ (closedBall c R ∪ ⋃ l : D, closedBall (rep l).val (R - (2000 : ℝ) * H)) ∪
            ⋃ l : {l : ι // l ∉ ({i, j} : Finset ι) ∪ D}, d.privateTree grown T l) ∧
          (∀ l ∈ ({i, j} : Finset ι), d.privateTree grown T l ⊆ closedBall c R) ∧
          (∀ l x, x ∈ d.privateTree grown T l → ∀ y, y ∈ d.privateTree grown T l →
            dist x y ≤ 2 * (R - (2000 : ℝ) * H)) := by
  have hHN : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRealBig : (10 ^ 12 : ℝ) * H ≤ k := by exact_mod_cast hBig
  have hkLarge : (10 ^ 12 : ℝ) ≤ k := by linarith only [hRealBig, hHN]
  by_cases hNoClose : ∀ i j, i ≠ j → 2 * R < dist (base i) (base j)
  · have hGap : Δ + (12000 : ℝ) * H < R := by linarith only [hΔ, hR, hRealBig, hkLarge]
    exact Or.inl (covers_span_of_no_close_pair_under_small_defect base ell tree grown hEll hk hCard hR
      hOldR d sample hLength hbase hcandidates hOldSep hmax hF hUfin hSep hBudget hTip hGap hNoClose)
  · push Not at hNoClose
    obtain ⟨i, j, hij, hClose⟩ := hNoClose
    let T := old base ell '' span sample
    let w (i : ι) := old base ell (base i)
    have hSpan := indexedTreeSpan_eq_span sample
    have hS : IsCompact (span sample) := hSpan ▸ indexedTreeSpan_isCompact tree sample
    have hConv := hSpan ▸ indexedTreeSpan_convex tree sample
    have hT : IsCompact T := hS.image (isometry_old base ell).continuous
    have hTconv := image_old_segment_closed base ell tree grown hConv
    have hEllCap (i : ι) : ell i ≤ R := by linarith only [hTip i, hR, hRealBig, hkLarge]
    have hOriginal := original_privateTrees_height base ell tree grown hEll (hCard.symm ▸ hk)
      d hEllCap hS hConv hbase hcandidates hOldSep hmax
    have hOffsets (i : ι) : 0 ≤ d.stemLength i - dist (d.site i) (w i) ∧
        d.stemLength i - dist (d.site i) (w i) ≤ (12000 : ℝ) * H := by
      have h := (hOriginal i).2.2.1
      change dist (d.site i) (w i) + ell i = d.stemLength i at h
      exact ⟨by linarith only [h, hEll i], by linarith only [h, hTip i]⟩
    have hClose' : dist (w i) (w j) ≤ 2 * R := by
      change dist (old base ell (base i)) (old base ell (base j)) ≤ _
      rwa [dist_old]
    exact Or.inr ⟨i, j, hij, hClose,
      d.exists_close_pair_exceptional_cover_at_packing_scale grown hT hTconv hUconv hImage hF hUfin
        (fun i => (hOriginal i).1) hSep w (fun i => (hOriginal i).2.1)
        (fun i => (hOriginal i).2.2.2) hH hBig hR hΔ hBudget hOffsets hij hClose'⟩

/-- The zero-defect alternative at the original bounds. -/
theorem zero_defect_cover_or_close_pair
    (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) {n k H : ℕ} (hk : 3 ≤ k) (hCard : Fintype.card ι = k)
    (hH : 1 ≤ H) (hBig : 10^30 * H ≤ k)
    {R oldR Δ : ℝ} (hR : R = (k : ℝ) - 1 / 2) (hOldR : 0 < oldR)
    (d : CappedTerminalSites (grownMark base ell) R)
    (sample : Fin (n + 1) → X) (hLength : spanLength sample ≤ (k : ℝ)^2)
    (hbase : ∀ i, base i ∈ span sample) {candidates : Set X}
    (hcandidates : leaves (span sample) ⊆ candidates)
    (hOldSep : ∀ i j, i ≠ j → 2 * oldR < dist (base i) (base j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * oldR < dist (Function.update base i y j) (Function.update base i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal)
    {U : Set (Carrier base ell)} (hF : indexedTreeSpan (grownMark base ell) ⊆ U)
    (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hUfin : RealTree.lengthMeasure (Carrier base ell) U ≠ ⊤)
    (hImage : old base ell '' span sample ⊆ U)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (grownMark base ell i) (grownMark base ell j))
    (hBudget : (RealTree.lengthMeasure (Carrier base ell) U).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    (hTip : ∀ i, ell i ≤ (12000 : ℝ) * H) (hΔ : Δ ≤ (501 / 1000 : ℝ) * k) :
    let T := old base ell '' span sample
    Covers (span sample) k ∨ ∃ i j : ι, i ≠ j ∧ dist (base i) (base j) ≤ 2 * R ∧
      ∃ (D : Finset ι), D ⊆ ({i, j} : Finset ι)ᶜ ∧ D.card < 10 ∧
        ∃ c ∈ T, ∃ rep : D → T,
          (T ⊆ (closedBall c R ∪ ⋃ l : D, closedBall (rep l).val (R - (2000 : ℝ) * H)) ∪
            ⋃ l : {l : ι // l ∉ ({i, j} : Finset ι) ∪ D}, d.privateTree grown T l) ∧
          (∀ l ∈ ({i, j} : Finset ι), d.privateTree grown T l ⊆ closedBall c R) ∧
          (∀ l x, x ∈ d.privateTree grown T l → ∀ y, y ∈ d.privateTree grown T l →
            dist x y ≤ 2 * (R - (2000 : ℝ) * H)) := by
  have hScale : (10 : ℕ)^12 ≤ 10^30 := by norm_num
  have hBig' : 10^12 * H ≤ k := (Nat.mul_le_mul_right H hScale).trans hBig
  have hΔ' : Δ ≤ (505 / 1000 : ℝ) * k :=
    hΔ.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k))
  exact zero_defect_cover_or_close_pair_at_packing_scale base ell tree grown hEll hk hCard
    hH hBig' hR hOldR d sample hLength hbase hcandidates hOldSep hmax hF hUconv hUfin
    hImage hSep hBudget hTip hΔ'

end Burning.PendantExtension

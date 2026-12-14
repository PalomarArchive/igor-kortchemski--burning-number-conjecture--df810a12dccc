module

public import Burning.Explicit.Alternative
public import Burning.Explicit.PriceLong
public import Burning.Explicit.PriceShort

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees ExplicitAlternative

universe u

/-- Lemma `lem:price-long` in the form used by the assembly of Section 8. -/
theorem priceLongInput : PriceLongInput.{u} := by
  intro X _ _ _ _ P σ M tree hM hP
  obtain ⟨⟨n, x, hPx⟩, ⟨hfin, _, hprice⟩, h8, hLmax, hdef⟩ := hP
  have hseg (a b : X) := ((treeMetric_iff X).mp tree a b).1
  have hcompact : IsCompact P := hPx ▸ RealTree.isCompact_span tree.1 hseg x
  have hconv : ∀ a ∈ P, ∀ b ∈ P, RealTree.segment a b ⊆ P := by
    rw [hPx]; exact fun _ ha _ hb => RealTree.segment_subset_span tree.1 hseg x ha hb
  have hfinite : RealTree.lengthMeasure X P ≠ ⊤ := by
    rw [hPx, length_span tree]; exact ENNReal.ofReal_ne_top
  have hL : RealTree.lengthMeasure X P = ENNReal.ofReal (length P) := by
    rw [length, ENNReal.ofReal_toReal hfinite]
  let : IsFiniteMeasure σ := hfin
  let δ := max (BalancedRefinement.deficit σ P) 0
  have hδ0 : 0 ≤ δ := le_max_right _ _
  have hδmax : δ ≤ 10 ^ (-35 : ℤ) := by
    refine max_le (hdef.trans (le_of_eq ?_)) (by positivity)
    norm_num [FixedMesh.typicalDeficit]
  have hmass : length P - δ ≤ (σ P).toReal := by
    have : length P - BalancedRefinement.deficit σ P = (σ P).toReal := by
      simp only [BalancedRefinement.deficit, length]; ring
    linarith [le_max_left (BalancedRefinement.deficit σ P) 0]
  obtain ⟨h1, h2⟩ := PriceLong.price_long tree x hPx hcompact hconv hL h8 (by
      simpa [FixedMesh.pieceLength] using hLmax) hδ0 hδmax hmass hM.1 hM.2.2
    (fun c hc r hr => hprice c hc r hr)
  refine ⟨fun hd s hs => ?_, fun hd => h2 ((le_of_eq (by norm_num [FixedMesh.shortCoreScale])).trans hd)⟩
  have := h1 ((le_of_eq (by norm_num [longCoreScale])).trans hd) s hs
  simpa using this

/-- Lemma `lem:price-short` in the form used by the assembly of Section 8. -/
theorem priceShortInput : PriceShortInput.{u} := by
  intro X _ _ _ _ P σ M hh tree hM hP hscale hdiam
  obtain ⟨⟨n, x, hPx⟩, ⟨hfin, _, hprice⟩, h8, _, hdef⟩ := hP
  let : IsFiniteMeasure σ := hfin
  have hfinite : RealTree.lengthMeasure X P ≠ ⊤ := by
    rw [hPx, length_span tree]; exact ENNReal.ofReal_ne_top
  have hL : RealTree.lengthMeasure X P = ENNReal.ofReal (length P) := by
    rw [length, ENNReal.ofReal_toReal hfinite]
  let δ := max (BalancedRefinement.deficit σ P) 0
  have hδ0 : 0 ≤ δ := le_max_right _ _
  have hδmax : δ ≤ 10 ^ (-35 : ℤ) := by
    refine max_le (hdef.trans (le_of_eq ?_)) (by positivity)
    norm_num [FixedMesh.typicalDeficit]
  have hmass : length P - δ ≤ (σ P).toReal := by
    have : length P - BalancedRefinement.deficit σ P = (σ P).toReal := by
      simp only [BalancedRefinement.deficit, length]; ring
    linarith [le_max_left (BalancedRefinement.deficit σ P) 0]
  have hh' : hh = 10 ^ (-7 : ℤ) ∨ hh = 2 * 10 ^ (-15 : ℤ) := by
    rcases hscale with rfl | rfl
    · left; norm_num [longCoreScale]
    · right; norm_num [FixedMesh.shortCoreScale]
  obtain ⟨h1, h2⟩ := PriceShort.price_short tree σ x hPx hL h8 hδ0 hδmax hmass hM.1 hM.2.2
    (fun c hc r hr => hprice c hc r hr) hh' hdiam
  exact ⟨h1, fun hB => h2 (by simpa [FixedMesh.pieceLength] using hB)⟩

end Burning

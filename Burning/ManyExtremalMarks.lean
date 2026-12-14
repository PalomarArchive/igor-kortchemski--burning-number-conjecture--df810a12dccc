module

public import Burning.ManyRankInput

public section

namespace Burning

open Finset Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open scoped Classical

variable {X J : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The hull depends only on the range of its generators. -/
theorem indexedTreeSpan_eq_of_range_eq [Fintype J] {I : Type*} [Fintype I]
    {f : I → X} {g : J → X} (h : Set.range f = Set.range g) : indexedTreeSpan f = indexedTreeSpan g := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    have hi : f i ∈ Set.range g := h ▸ Set.mem_range_self i
    have hj : f j ∈ Set.range g := h ▸ Set.mem_range_self j
    obtain ⟨l, hl⟩ := hi
    obtain ⟨m, hm⟩ := hj
    exact (mem_indexedTreeSpan_iff _ _).mpr ⟨l, m, by rwa [hl, hm]⟩
  · intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    have hi : g i ∈ Set.range f := h.symm ▸ Set.mem_range_self i
    have hj : g j ∈ Set.range f := h.symm ▸ Set.mem_range_self j
    obtain ⟨l, hl⟩ := hi
    obtain ⟨m, hm⟩ := hj
    exact (mem_indexedTreeSpan_iff _ _).mpr ⟨l, m, by rwa [hl, hm]⟩

/-- The hull length of a tuple agrees with the hull length of its finite image. -/
theorem packingHullLength_image [Fintype J] (mark : J → X) :
    let P := Finset.univ.image mark
    packingHullLength P = (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal := by
  classical
  let P := Finset.univ.image mark
  have hr : Set.range (fun j : P => (j : X)) = Set.range mark := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨mark i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  change (RealTree.lengthMeasure X (indexedTreeSpan (fun j : P => (j : X)))).toReal = _
  rw [indexedTreeSpan_eq_of_range_eq hr]

/-- A hull-maximizing finite packing is maximal against every admissible
replacement of one of its marks. -/
theorem packingHull_update_le {D W : Finset X} {r : ℝ} (hr : 0 ≤ r)
    (hW : IsMaximumPacking D W r)
    (hmax : ∀ P, IsMaximumPacking D P r → packingHullLength P ≤ packingHullLength W)
    (i : W) {y : X} (hy : y ∈ D)
    (hsep : ∀ j k : W, j ≠ k → 2 * r < dist
      (Function.update (fun j : W => (j : X)) i y j) (Function.update (fun j : W => (j : X)) i y k)) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update (fun j : W => (j : X)) i y))).toReal ≤
      (RealTree.lengthMeasure X (indexedTreeSpan (fun j : W => (j : X)))).toReal := by
  classical
  let mark := Function.update (fun j : W => (j : X)) i y
  let P := Finset.univ.image mark
  have hinj : Function.Injective mark := by
    intro j k he
    by_contra hne
    have hd := hsep j k hne
    change 2 * r < dist (mark j) (mark k) at hd
    rw [he, dist_self] at hd
    linarith
  have hcard : P.card = W.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hP : IsMaximumPacking D P r := by
    refine ⟨?_, ?_, fun Q hQD hQsep => (hW.2.2 _ hQD hQsep).trans_eq hcard.symm⟩
    · intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      by_cases hj : j = i
      · subst j
        simpa [mark] using hy
      · simpa only [mark, Function.update_of_ne hj] using hW.1 j.property
    · intro a ha b hb hab
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact hsep j k (fun he => hab (congrArg mark he))
  have hh := hmax P hP
  rw [packingHullLength_image (J := W) mark] at hh
  exact hh

namespace ManyRankInput.ExtremalPackings

variable {T : Set X} {k : ℕ} {I : ManyRankInput T k}
variable (P : I.ExtremalPackings)

/-- The old and relaxed families satisfy the exact one-mark replacement
hypotheses of the terminal-branch height argument. -/
theorem old_hull_update_le (i : P.old) {y : X} (hy : y ∈ I.net)
    (hsep : ∀ j k : P.old, j ≠ k → 2 * I.thresholds.RStar < dist
      (Function.update (fun j : P.old => (j : X)) i y j)
      (Function.update (fun j : P.old => (j : X)) i y k)) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update (fun j : P.old => (j : X)) i y))).toReal ≤
      (RealTree.lengthMeasure X (indexedTreeSpan (fun j : P.old => (j : X)))).toReal :=
  packingHull_update_le I.thresholds.RStar_pos.le P.old_packing P.old_hull i hy hsep

theorem recent_hull_update_le (hpos : 0 ≤ I.relaxedRadius) (i : P.recent) {y : X} (hy : y ∈ I.net)
    (hsep : ∀ j k : P.recent, j ≠ k → 2 * I.relaxedRadius < dist
      (Function.update (fun j : P.recent => (j : X)) i y j)
      (Function.update (fun j : P.recent => (j : X)) i y k)) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update (fun j : P.recent => (j : X)) i y))).toReal ≤
      (RealTree.lengthMeasure X (indexedTreeSpan (fun j : P.recent => (j : X)))).toReal :=
  packingHull_update_le hpos P.recent_packing P.recent_hull i hy hsep

end ManyRankInput.ExtremalPackings
end Burning

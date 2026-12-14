module

public import Burning.InitialGroupAllocation
public import Burning.Explicit.PackingTripleSupply
public import Burning.ManyFinish

public section

namespace Burning.ManyRetainedRadii

open ManyLabels ManyFinish InitialGroupAllocation TripleRadii
open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

variable {b : Schedule}

/-- The compact schedule gives each arm its exact effective width from the
reserve calculation. -/
theorem effectiveWidth_compact (j : Fin b.triples) (a : Fin 2) :
    effectiveWidth true j a = augmentedWidth b.spare (2 * j.val + a.val) := by
  let i := smallOrCompact true j a
  have hi : i.val = 2 * j.val + a.val := rfl
  change 2 * ((b.label (.small i)).val : ℝ) + 1 + (match reserveFor true i with
    | none => 0
    | some _ => (b.spare : ℝ) / 2) = _
  unfold reserveFor augmentedWidth scheduledWidth
  have hBase : 2 * ((b.label (.small i)).val : ℝ) + 1 =
      2 * ((b.spare : ℝ) + ((2 * j.val + a.val : ℕ) : ℝ)) + 1 := by
    simp only [label_val, index, Nat.cast_add]
    rw [hi]
    push_cast
    ring
  rw [hBase]
  by_cases h : 2 * j.val + a.val < reserveCount b.spare
  · have hi' : true = true ∧ i.val < reserveCount b.spare := ⟨rfl, hi ▸ h⟩
    rw [dite_eq_left hi', ite_eq_left h]
  · have hi' : ¬ (true = true ∧ i.val < reserveCount b.spare) := fun ⟨_, hh⟩ => h (hi ▸ hh)
    rw [dite_eq_right hi', ite_eq_right h]

/-- The close-pair arm uses the first block and the third arm uses the second. -/
theorem effectiveWidth_pair_first (j : Fin b.triples) :
    effectiveWidth false j 0 = 2 * ((b.spare : ℝ) + j.val) + 1 := by
  simp [effectiveWidth, reserveFor, smallOrCompact, label_val, index]

theorem effectiveWidth_pair_third (j : Fin b.triples) :
    effectiveWidth false j 1 = 2 * ((b.spare : ℝ) + b.triples + j.val) + 1 := by
  simp [effectiveWidth, reserveFor, smallOrCompact, label_val, index]
  ring

/-- All effective widths fit the common (5n) bound in the manuscript. -/
theorem effectiveWidth_nonneg_and_le {H : ℕ} (hH : 1 ≤ H) (hn : b.triples = 1000 * H)
    (hC : b.spare ≤ 2 * H) (compact : Bool) (j : Fin b.triples) (a : Fin 2) :
    0 ≤ effectiveWidth compact j a ∧ effectiveWidth compact j a ≤ 5 * (b.triples : ℝ) := by
  let i := smallOrCompact compact j a
  let v : ℝ := match reserveFor compact i with
    | none => 0
    | some _ => (b.spare : ℝ) / 2
  have hv : 0 ≤ v ∧ v ≤ (b.spare : ℝ) / 2 := by
    cases he : reserveFor compact i <;> simp [v, he] <;> positivity
  have hi : (i.val : ℝ) < 2 * b.triples := by exact_mod_cast i.isLt
  have hC' : (b.spare : ℝ) ≤ 2 * H := by exact_mod_cast hC
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (b.triples : ℝ) = 1000 * H := by exact_mod_cast hn
  have he : effectiveWidth compact j a = 2 * ((b.spare : ℝ) + i.val) + 1 + v := by
    simp [effectiveWidth, i, v, label_val, index]
    rfl
  rw [he]
  constructor
  · linarith only [hv.1, Nat.cast_nonneg (α := ℝ) b.spare, Nat.cast_nonneg (α := ℝ) i.val]
  · linarith only [hv.2, hi, hC', hH', hn']

private theorem compact_width_enough (j : Fin b.triples) (a : Fin 2) (t : ℕ) {L : ℝ}
    (hL : L < gamma b.spare t + (b.spare : ℝ) / 2) :
    2 * tripleOffset t j + L ≤ effectiveWidth true j a := by
  have hIndex : (2 * j.val + a.val) / 2 = j.val := by have := a.isLt; omega
  rw [effectiveWidth_compact]
  simpa only [tripleShift, tripleOffset, hIndex] using
    augmentedWidth_meets_requirement b.spare hL (2 * j.val + a.val)

private theorem all_three_pairs {distance : Fin 3 → Fin 3 → ℝ} {cost : Fin 3 → ℝ} {B : ℝ}
    (hSym : ∀ i j, distance i j = distance j i)
    (h01 : distance 0 1 ≤ B + cost 0 + cost 1)
    (h02 : distance 0 2 ≤ B + cost 0 + cost 2)
    (h12 : distance 1 2 ≤ B + cost 1 + cost 2) :
    ∀ i j, i ≠ j → distance i j ≤ B + cost i + cost j := by
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact h01
  · exact h02
  · change distance 1 0 ≤ B + cost 1 + cost 0
    rw [hSym]; linarith only [h01]
  · exact (hne rfl).elim
  · exact h12
  · change distance 2 0 ≤ B + cost 2 + cost 0
    rw [hSym]; linarith only [h02]
  · change distance 2 1 ≤ B + cost 2 + cost 1
    rw [hSym]; linarith only [h12]
  · exact (hne rfl).elim

variable {I : Type*}

/-- Reorientation leaves the set of sites used by the triple unchanged. -/
private theorem tripleSites_perm (g : Fin 3 ↪ I) (perm : Equiv.Perm (Fin 3)) :
    tripleSites (perm.toEmbedding.trans g) = tripleSites g := by
  ext i
  simp only [mem_tripleSites, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨j, h⟩ => ⟨perm j, h⟩, fun ⟨j, h⟩ => ⟨perm.symm j, by simpa using h⟩⟩

private theorem orient_compact (RStar : ℝ) (d : I → I → ℝ)
    (charge : I → ℝ) {P beta : ℝ} (g : Fin 3 ↪ I) (hFit : PackingTripleSupply.TripleFits RStar d P beta true g) :
    ∃ o : Fin 3 ↪ I, tripleSites o = tripleSites g ∧ PackingTripleSupply.TripleFits RStar d P beta true o ∧
      charge (o 1) ≤ charge (o 0) ∧ charge (o 2) ≤ charge (o 0) := by
  obtain ⟨i, _, hMax⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
    (fun j => charge (g j)) ⟨0, Finset.mem_univ _⟩
  let perm := Equiv.swap 0 i
  let o := perm.toEmbedding.trans g
  have h0 : perm 0 = i := Equiv.swap_apply_left 0 i
  refine ⟨o, tripleSites_perm g perm, fun a b h => hFit (perm a) (perm b) (fun he => h (perm.injective he)), ?_, ?_⟩
  · change charge (g (perm 1)) ≤ charge (g (perm 0))
    rw [h0]
    exact hMax _ (Finset.mem_univ _)
  · change charge (g (perm 2)) ≤ charge (g (perm 0))
    rw [h0]
    exact hMax _ (Finset.mem_univ _)

private theorem orient_pair (RStar : ℝ) (d : I → I → ℝ)
    (hSym : ∀ i j, d i j = d j i) (charge : I → ℝ) {P beta : ℝ}
    (g : Fin 3 ↪ I) (hFit : PackingTripleSupply.TripleFits RStar d P beta false g) :
    ∃ o : Fin 3 ↪ I, tripleSites o = tripleSites g ∧ PackingTripleSupply.TripleFits RStar d P beta false o ∧
      charge (o 1) ≤ charge (o 0) := by
  by_cases h : charge (g 1) ≤ charge (g 0)
  · exact ⟨g, rfl, hFit, h⟩
  let perm := Equiv.swap (0 : Fin 3) 1
  let o := perm.toEmbedding.trans g
  have h0 : o 0 = g 1 := by simp [o, perm]
  have h1 : o 1 = g 0 := by simp [o, perm]
  have h2 : o 2 = g 2 := by
    change g (Equiv.swap (0 : Fin 3) 1 2) = g 2
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  refine ⟨o, tripleSites_perm g perm, ?_, ?_⟩
  · change d (o 0) (o 1) ≤ _ ∧ d (o 0) (o 2) ≤ _ ∧ d (o 1) (o 2) ≤ _
    rw [h0, h1, h2, hSym (g 1) (g 0)]
    exact ⟨hFit.1, hFit.2.2, hFit.2.1⟩
  · rw [h1, h0]
    exact le_of_not_ge h

private theorem compact_criterion (RStar : ℝ) (d : I → I → ℝ)
    (hSym : ∀ i j, d i j = d j i) (charge : I → ℝ) {P beta : ℝ} (t : ℕ) (j : Fin b.triples)
    (g : Fin 3 ↪ I) (hFit : PackingTripleSupply.TripleFits RStar d P beta true g)
    (hOrder₁ : charge (g 1) ≤ charge (g 0)) (hOrder₂ : charge (g 2) ≤ charge (g 0))
    (hCharge : charge (g 1) + charge (g 2) < compactL beta P)
    (hL : compactL beta P < gamma b.spare t + (b.spare : ℝ) / 2) :
    ∀ a c, a ≠ c → d (g a) (g c) ≤ 2 * RStar +
      armCharge (tripleOffset t j) (charge (g a)) (armWidths true j a) +
      armCharge (tripleOffset t j) (charge (g c)) (armWidths true j c) := by
  let θ := tripleOffset t j
  let p (i : Fin 3) := armCharge θ (charge (g i)) (armWidths true j i)
  have hθ : 0 ≤ θ := by unfold θ tripleOffset; positivity
  have h₀ : p 0 = armCharge θ (charge (g 0)) none := rfl
  have h₁ : p 1 = armCharge θ (charge (g 1)) (some (effectiveWidth true j 0)) := rfl
  have h₂ : p 2 = armCharge θ (charge (g 2)) (some (effectiveWidth true j 1)) := rfl
  obtain ⟨h01, h02, h12⟩ := compact_armCharge_bounds hθ hOrder₁ hOrder₂ hCharge
    (compact_width_enough j 0 t hL) (compact_width_enough j 1 t hL)
  have d01 := hFit 0 1 (by decide)
  have d02 := hFit 0 2 (by decide)
  have d12 := hFit 1 2 (by decide)
  refine all_three_pairs (fun i j => hSym (g i) (g j))
    (cost := p) (B := 2 * RStar) (show d (g 0) (g 1) ≤ _ from ?_)
    (show d (g 0) (g 2) ≤ _ from ?_) (show d (g 1) (g 2) ≤ _ from ?_)
  · rw [h₀, h₁]
    unfold compactL at h01
    linarith only [h01, d01]
  · rw [h₀, h₂]
    unfold compactL at h02
    linarith only [h02, d02]
  · rw [h₁, h₂]
    unfold compactL at h12
    linarith only [h12, d12]

private theorem pair_criterion (RStar : ℝ) (H : ℕ) (d : I → I → ℝ)
    (hSym : ∀ i j, d i j = d j i) (charge : I → ℝ) {P beta : ℝ} (t : ℕ) (j : Fin b.triples)
    (g : Fin 3 ↪ I) (hFit : PackingTripleSupply.TripleFits RStar d P beta false g)
    (hOrder : charge (g 1) ≤ charge (g 0)) (hB : ∀ i, charge (g i) < 100 * P)
    (hB₀ : 0 ≤ charge (g 0)) (hβ : 0 ≤ beta) (hBeta : beta ≤ gamma b.spare t)
    (hP : P ≤ 2 * (H : ℝ)) (hN : b.triples = 1000 * H) :
    ∀ a c, a ≠ c → d (g a) (g c) ≤ 2 * RStar +
      armCharge (tripleOffset t j) (charge (g a)) (armWidths false j a) +
      armCharge (tripleOffset t j) (charge (g c)) (armWidths false j c) := by
  let θ := tripleOffset t j
  let p (i : Fin 3) := armCharge θ (charge (g i)) (armWidths false j i)
  have h₀ : p 0 = charge (g 0) - θ := rfl
  have h₁ : p 1 = 2 * ((b.spare : ℝ) + j.val) + 1 - charge (g 1) - θ := by
    change effectiveWidth false j 0 - charge (g 1) - θ = _
    rw [effectiveWidth_pair_first]
  have h₂ : p 2 = 2 * ((b.spare : ℝ) + b.triples + j.val) + 1 - charge (g 2) - θ := by
    change effectiveWidth false j 1 - charge (g 2) - θ = _
    rw [effectiveWidth_pair_third]
  have hN' : (b.triples : ℝ) = 1000 * H := by exact_mod_cast hN
  have hn : (0 : ℝ) ≤ H := by positivity
  have hj : (0 : ℝ) ≤ j.val := by positivity
  have hC : (0 : ℝ) ≤ b.spare := by positivity
  have h01 : d (g 0) (g 1) ≤ 2 * RStar + beta := hFit.1
  have h02 : d (g 0) (g 2) ≤ 2 * RStar + 100 * P := hFit.2.1
  have h12 : d (g 1) (g 2) ≤ 2 * RStar + 100 * P := hFit.2.2
  unfold gamma at hBeta
  refine all_three_pairs (fun i j => hSym (g i) (g j))
    (cost := p) (B := 2 * RStar) (show d (g 0) (g 1) ≤ _ from ?_)
    (show d (g 0) (g 2) ≤ _ from ?_) (show d (g 1) (g 2) ≤ _ from ?_)
  · rw [h₀, h₁]
    unfold θ tripleOffset
    linarith only [h01, hBeta, hOrder]
  · rw [h₀, h₂]
    unfold θ tripleOffset
    linarith only [h02, hB 2, hBeta, hβ, hN', hP, hB₀, hn]
  · rw [h₁, h₂]
    unfold θ tripleOffset
    linarith only [h12, hB 1, hB 2, hBeta, hβ, hN', hP, hj, hC, hn]

section Geometry

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] [Nonempty I]

/-- Distance between distinct tips after putting their respective charges
on their new pendant segments. -/
@[expose] noncomputable def chargedTipDistance (tip : I → X) (charge : I → ℝ) (i j : I) : ℝ :=
  dist (tip i) (tip j) + charge i + charge j

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- Distance bounds on the selected triple give an individual charge
bound at each of its arms. -/
private theorem charge_lt_of_triple_fit (RStar : ℝ) (tip : I → X)
    (charge : I → ℝ) (hb : ∀ i, 0 ≤ charge i)
    (hSep : ∀ i j, i ≠ j → 2 * RStar < dist (tip i) (tip j))
    {P beta : ℝ} (hP : 0 ≤ P) (hβ : beta ≤ 3 * P) {compact : Bool}
    (g : Fin 3 ↪ I) (hFit : PackingTripleSupply.TripleFits RStar (chargedTipDistance tip charge) P beta compact g) :
    ∀ i, charge (g i) < 100 * P := by
  let D := chargedTipDistance tip charge
  have hSym (i j : I) : D i j = D j i := by
    unfold D chargedTipDistance
    rw [dist_comm (tip i) (tip j)]
    ring
  have hBound : ∀ i j, i ≠ j → D (g i) (g j) ≤ 2 * RStar + 100 * P := by
    cases compact
    · have h01 : D (g 0) (g 1) ≤ 2 * RStar + beta := hFit.1
      have h02 : D (g 0) (g 2) ≤ 2 * RStar + 100 * P := hFit.2.1
      have h12 : D (g 1) (g 2) ≤ 2 * RStar + 100 * P := hFit.2.2
      intro i j hne
      have h := all_three_pairs (fun i j => hSym (g i) (g j)) (cost := fun _ => 0)
        (B := 2 * RStar + 100 * P) (show D (g 0) (g 1) ≤ _ from by linarith only [h01, hβ, hP])
        (show D (g 0) (g 2) ≤ _ from by simpa using h02)
        (show D (g 1) (g 2) ≤ _ from by simpa using h12) i j hne
      simpa only [add_zero] using h
    · intro i j hne
      have h := hFit i j hne
      change D (g i) (g j) ≤ _ at h ⊢
      linarith only [h, hβ, hP]
  intro i
  obtain ⟨j, hne⟩ := exists_ne i
  have hd := hBound i j hne.symm
  unfold D chargedTipDistance at hd
  linarith only [hd, hSep (g i) (g j) (fun h => hne (g.injective h).symm), hb (g j)]

/-- Orient the retained triples and cover the unsplit arm of each with its
actual large label. The remaining arms have the exact effective widths
implemented by the schedule, including the compact reserve labels. -/
theorem exists_oriented_retained_covers_at (RStar : ℝ) {H : ℕ}
    (hH₁ : 1 ≤ H) (hRoom : (6201 : ℝ) * H ≤ RStar)
    (h : TreeMetric X) {U : Set X} (tip : I → X) (d : CappedTerminalSites tip RStar)
    (hF : indexedTreeSpan tip ⊆ U) (hU : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hSep : ∀ i j, i ≠ j → 2 * RStar < dist (tip i) (tip j))
    (charge : I → ℝ) (hb : ∀ i, 0 ≤ charge i)
    (hOff : ∀ i, RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal (charge i))
    (hHeight : ∀ i z, z ∈ d.privateTree h U i → dist (d.site i) z ≤ d.stemLength i)
    (hn : b.triples = 1000 * H) (hC : b.spare ≤ 2 * H) {t : ℕ} (ht : t ≤ H)
    {P beta : ℝ} (hP₀ : 0 ≤ P) (hP : P ≤ 2 * (H : ℝ)) (hβ₀ : 0 ≤ beta) (hβ : beta ≤ 3 * P)
    (compact : Bool) (hSlack : if compact then compactL beta P < gamma b.spare t + (b.spare : ℝ) / 2
      else beta ≤ gamma b.spare t)
    (triple : Fin b.triples → Fin 3 ↪ I)
    (hFit : ∀ j, PackingTripleSupply.TripleFits RStar (chargedTipDistance tip charge) P beta compact (triple j)) :
    ∃ oriented : Fin b.triples → Fin 3 ↪ I,
      (∀ j, tripleSites (oriented j) = tripleSites (triple j)) ∧
      ∀ j : Fin b.triples, ∃ c : X,
        d.privateTree h U (oriented j 0) ⊆ closedBall c (RStar - tripleOffset t j) ∧
        ∀ a : Fin 2, LengthLE {z ∈ d.privateTree h U (oriented j a.succ) |
          RStar - tripleOffset t j < dist c z} (effectiveWidth compact j a) := by
  let : Nonempty X := ⟨tip (Classical.choice ‹Nonempty I›)⟩
  let D := chargedTipDistance tip charge
  have hSym (i j : I) : D i j = D j i := by
    unfold D chargedTipDistance
    rw [dist_comm (tip i) (tip j)]
    ring
  have prepare (j : Fin b.triples) :
      ∃ g : Fin 3 ↪ I, tripleSites g = tripleSites (triple j) ∧
        PackingTripleSupply.TripleFits RStar D P beta compact g ∧
        ∀ i k, i ≠ k → D (g i) (g k) ≤ 2 * RStar +
          armCharge (tripleOffset t j) (charge (g i)) (armWidths compact j i) +
          armCharge (tripleOffset t j) (charge (g k)) (armWidths compact j k) := by
    cases compact
    · obtain ⟨g, hg, hFit', hOrder⟩ := orient_pair RStar D hSym charge (triple j) (hFit j)
      have hB := charge_lt_of_triple_fit RStar tip charge hb hSep hP₀ hβ g hFit'
      exact ⟨g, hg, hFit', pair_criterion RStar H D hSym charge t j g hFit' hOrder hB (hb _) hβ₀ hSlack hP hn⟩
    · obtain ⟨g, hg, hFit', hOrder₁, hOrder₂⟩ := orient_compact RStar D charge (triple j) (hFit j)
      have h : D (g 1) (g 2) ≤ 2 * RStar + compactL beta P := by
        simpa [compactL, add_assoc] using hFit' 1 2 (by decide)
      have hSmall : charge (g 1) + charge (g 2) < compactL beta P := by
        unfold D chargedTipDistance at h
        linarith only [h, hSep _ _ (fun he => (by decide : (1 : Fin 3) ≠ 2) (g.injective he))]
      exact ⟨g, hg, hFit', compact_criterion RStar D hSym charge t j g hFit' hOrder₁ hOrder₂ hSmall hSlack⟩
  choose oriented hSame hOriented hCriterion using prepare
  refine ⟨oriented, hSame, fun j => ?_⟩
  have hCharge := charge_lt_of_triple_fit RStar tip charge hb hSep hP₀ hβ (oriented j) (hOriented j)
  let W : ℝ := 5 * (b.triples : ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hWidth (i : Fin 3) (a : ℝ) (he : armWidths compact j i = some a) : 0 ≤ a ∧ a ≤ W := by
    refine Fin.cases ?_ (fun u => ?_) i he
    · intro he
      simp at he
    · intro he
      have hh : effectiveWidth compact j u = a := Option.some.inj he
      rw [← hh]
      exact effectiveWidth_nonneg_and_le hH₁ hn hC compact j u
  have hs : 0 ≤ tripleOffset t j := by unfold tripleOffset; positivity
  have hSize (i : Fin 3) :
      W + charge (oriented j i) ≤ RStar - tripleOffset t j ∧
      2 * charge (oriented j i) ≤ RStar - tripleOffset t j := by
    have hN : (b.triples : ℝ) = 1000 * H := by exact_mod_cast hn
    have hT : (t : ℝ) ≤ H := by exact_mod_cast ht
    have hJ : (j.val : ℝ) ≤ b.triples := by exact_mod_cast j.isLt.le
    have hH : (0 : ℝ) ≤ H := by positivity
    dsimp only [W, tripleOffset]
    constructor <;> linarith only [hCharge i, hN, hT, hJ, hRoom, hH, hP]
  obtain ⟨c, hLarge, hSmall⟩ := d.exists_retained_triple_cover h hF hU hSep (oriented j)
    charge hb hOff hHeight hs hW hSize (armWidths compact j) hWidth (hCriterion j)
  exact ⟨c, hLarge 0 rfl, fun a => hSmall a.succ _ rfl⟩

/-- The original retained-triple interface for the eventual covering proof. -/
theorem exists_oriented_retained_covers (s : SeparationThresholds.Input)
    (h : TreeMetric X) {U : Set X} (tip : I → X) (d : CappedTerminalSites tip s.RStar)
    (hF : indexedTreeSpan tip ⊆ U) (hU : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < dist (tip i) (tip j))
    (charge : I → ℝ) (hb : ∀ i, 0 ≤ charge i)
    (hOff : ∀ i, RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal (charge i))
    (hHeight : ∀ i z, z ∈ d.privateTree h U i → dist (d.site i) z ≤ d.stemLength i)
    (hn : b.triples = 1000 * s.H) (hC : b.spare ≤ 2 * s.H) {t : ℕ} (ht : t ≤ s.H)
    {P beta : ℝ} (hP₀ : 0 ≤ P) (hP : P ≤ 2 * (s.H : ℝ)) (hβ₀ : 0 ≤ beta) (hβ : beta ≤ 3 * P)
    (compact : Bool) (hSlack : if compact then compactL beta P < gamma b.spare t + (b.spare : ℝ) / 2
      else beta ≤ gamma b.spare t)
    (triple : Fin b.triples → Fin 3 ↪ I)
    (hFit : ∀ j, TripleFits s (chargedTipDistance tip charge) P beta compact (triple j)) :
    ∃ oriented : Fin b.triples → Fin 3 ↪ I,
      (∀ j, tripleSites (oriented j) = tripleSites (triple j)) ∧
      ∀ j : Fin b.triples, ∃ c : X,
        d.privateTree h U (oriented j 0) ⊆ closedBall c (s.RStar - tripleOffset t j) ∧
        ∀ a : Fin 2, LengthLE {z ∈ d.privateTree h U (oriented j a.succ) |
          s.RStar - tripleOffset t j < dist c z} (effectiveWidth compact j a) := by
  have hScale : (10 ^ 30 : ℝ) * s.H ≤ s.k := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 30)).mp s.H_le_k_real
    simpa only [mul_comm] using h
  have hRoom : (6201 : ℝ) * s.H ≤ s.RStar := by
    linarith only [hScale, s.half_k_le_RStar, Nat.cast_nonneg (α := ℝ) s.H]
  exact exists_oriented_retained_covers_at s.RStar s.one_le_H hRoom h tip d hF hU hSep
    charge hb hOff hHeight hn hC ht hP₀ hP hβ₀ hβ compact hSlack triple hFit

/-- The V3 packing scale leaves room for the largest retained-arm width,
its charge, and the offset of the corresponding large ball. -/
theorem retained_radius_room_v3 (s : PackingThresholds.Input) :
    (6201 : ℝ) * s.H ≤ s.RStar := by
  have hScale : (10 ^ 12 : ℝ) * s.H ≤ s.k := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)).mp s.H_le_k_real
    simpa only [mul_comm] using h
  linarith only [hScale, s.half_k_le_RStar, Nat.cast_nonneg (α := ℝ) s.H]


omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The auxiliary tree and its charged distance have the same triple tests,
since those tests compare only distinct sites. -/
theorem tripleFits_at_of_auxiliary_distance (RStar : ℝ) (tip : I → X)
    (charge : I → ℝ) (aux : I → I → ℝ)
    (hAux : ∀ i j, i ≠ j → aux i j = chargedTipDistance tip charge i j)
    {P beta : ℝ} {compact : Bool} (g : Fin 3 ↪ I)
    (hFit : PackingTripleSupply.TripleFits RStar aux P beta compact g) :
    PackingTripleSupply.TripleFits RStar (chargedTipDistance tip charge) P beta compact g := by
  have h (i j : Fin 3) (hne : i ≠ j) : aux (g i) (g j) = chargedTipDistance tip charge (g i) (g j) :=
    hAux _ _ (fun he => hne (g.injective he))
  cases compact
  · refine ⟨?_, ?_, ?_⟩
    · exact (h 0 1 (by decide)).symm.trans_le hFit.1
    · exact (h 0 2 (by decide)).symm.trans_le hFit.2.1
    · exact (h 1 2 (by decide)).symm.trans_le hFit.2.2
  · intro i j hne
    exact (h i j hne).symm.trans_le (hFit i j hne)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [Nonempty I] in
/-- The V3 stock uses the auxiliary tree distance, which agrees with the
charged distance in every comparison within a triple. -/
theorem tripleFits_at_of_chargedDist (RStar : ℝ) (tip : I → X) (charge : I → ℝ)
    {P beta : ℝ} {compact : Bool} (g : Fin 3 ↪ I)
    (hFit : PackingTripleSupply.TripleFits RStar
      (PackingTripleSupply.chargedDist tip charge) P beta compact g) :
    PackingTripleSupply.TripleFits RStar (chargedTipDistance tip charge) P beta compact g := by
  refine tripleFits_at_of_auxiliary_distance RStar tip charge _ (fun i j hij => ?_) g hFit
  simp only [PackingTripleSupply.chargedDist, chargedTipDistance, ite_eq_right hij]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The auxiliary-distance comparison at the eventual packing thresholds. -/
theorem tripleFits_of_auxiliary_distance (s : SeparationThresholds.Input) (tip : I → X)
    (charge : I → ℝ) (aux : I → I → ℝ)
    (hAux : ∀ i j, i ≠ j → aux i j = chargedTipDistance tip charge i j)
    {P beta : ℝ} {compact : Bool} (g : Fin 3 ↪ I)
    (hFit : TripleFits s aux P beta compact g) :
    TripleFits s (chargedTipDistance tip charge) P beta compact g :=
  tripleFits_at_of_auxiliary_distance s.RStar tip charge aux hAux g hFit

/-- In the regular rows, the initial allocation supplies all parameters
and charged-distance tests for the retained-triple cover. -/
theorem exists_oriented_retained_covers_of_allocation (s : SeparationThresholds.Input)
    (h : TreeMetric X) {U : Set X} (tip : I → X) (d : CappedTerminalSites tip s.RStar)
    (hF : indexedTreeSpan tip ⊆ U) (hU : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < dist (tip i) (tip j))
    (charge : I → ℝ) (hb : ∀ i, 0 ≤ charge i)
    (hOff : ∀ i, RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal (charge i))
    (hHeight : ∀ i z, z ∈ d.privateTree h U i → dist (d.site i) z ≤ d.stemLength i)
    {dist₀ aux : I → I → ℝ} {except : Finset I}
    (allocation : Allocation s dist₀ aux except)
    (hAux : ∀ i j, i ≠ j → aux i j = chargedTipDistance tip charge i j)
    (hn : b.triples = 1000 * s.H) (hC : b.spare = allocation.C) :
    ∃ oriented : Fin b.triples → Fin 3 ↪ I,
      (∀ j, tripleSites (oriented j) = tripleSites (allocation.retained (Fin.cast hn j))) ∧
      ∀ j : Fin b.triples, ∃ c : X,
        d.privateTree h U (oriented j 0) ⊆ closedBall c (s.RStar - tripleOffset allocation.t j) ∧
        ∀ a : Fin 2, LengthLE {z ∈ d.privateTree h U (oriented j a.succ) |
          s.RStar - tripleOffset allocation.t j < dist c z} (effectiveWidth allocation.compact j a) := by
  let row := LargeLabelGroups.parameters s allocation.row
  have hValid : row.Valid s.H := allocation.valid
  obtain ⟨hP₀, hP, hβ₀, hβ, _, _, _, _⟩ := hValid
  have hType : if allocation.compact then compactL row.beta row.P < gamma b.spare allocation.t + (b.spare : ℝ) / 2
      else row.beta ≤ gamma b.spare allocation.t := by
    rw [hC]
    have ht := allocation.type_slack
    cases hp : allocation.compact
    · simpa [hp, row, gamma] using ht
    · simp only [hp] at ht
      simpa [hp, row, compactL, gamma] using ht.2
  exact exists_oriented_retained_covers s h tip d hF hU hSep charge hb hOff hHeight hn
    (hC.symm ▸ allocation.C_le_two_H) allocation.t_le_H (zero_le_one.trans hP₀) hP hβ₀ hβ
    allocation.compact hType (fun j => allocation.retained (Fin.cast hn j))
    (fun j => tripleFits_of_auxiliary_distance s tip charge aux hAux _
      (allocation.retained_fit (Fin.cast hn j)))

end Geometry

end Burning.ManyRetainedRadii

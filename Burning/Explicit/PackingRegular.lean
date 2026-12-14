module

public import Burning.Explicit.PackingRaised
public import Burning.Explicit.PackingAllocation
public import Burning.Explicit.PackingCases

public section

namespace Burning.PackingRegular

open Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open LargeLabelGroups (largestRadius)
open PackingRaised PackingAllocation PackingPairReservation PackingTripleSupply
open InitialGroupAllocation (tripleSites mem_tripleSites)
open ManyFinish.EarlySites
open scoped Classical

section Allocation

variable {ι : Type*} [DecidableEq ι]

private theorem stock_for_reservation (s : PackingThresholds.Input) {d : ι → ι → ℝ}
    {ell : ℝ} {E : Finset ι} {L : ℕ} (reservation : Reservation L E)
    (hL : L ≤ s.H) (hE : E.card ≤ 100 * s.H) (supply : TripleSupply s d ell E)
    {P beta : ℝ} (hP : 1 ≤ P) (hPH : P ≤ 2 * (s.H : ℝ))
    (hβ : 0 ≤ beta) (hβP : beta ≤ 3 * P)
    (hLength : ell - s.r * (s.RStar + beta / 2) < (62 / 10000 : ℝ) * P * s.k) :
    ∃ (compact : Bool) (stock : Fin (1000 * s.H + s.H) → Fin 3 ↪ ι),
      (∀ i j, i ≠ j → Disjoint (tripleSites (stock i)) (tripleSites (stock j))) ∧
      (∀ i, Disjoint (tripleSites (stock i)) (E ∪ reservation.sites)) ∧
      ∀ i, TripleFits s.RStar d P beta compact (stock i) := by
  have hBlocked : reservation.sites.card ≤ 2 * s.H := by
    rw [reservation.sites_card]
    omega
  have hRoom : (E ∪ reservation.sites).card ≤ 102 * s.H := by
    have := reservation.union_card_le
    omega
  have hk : (0 : ℝ) < s.k := by exact_mod_cast (show 0 < s.k from s.one_le_k)
  have hPk : 0 < P * (s.k : ℝ) := mul_pos (by linarith only [hP]) hk
  exact supply P beta reservation.sites hP hPH hβ hβP hBlocked hRoom (by
    nlinarith only [hLength, hPk])

private theorem allocation_of_row (s : PackingThresholds.Input) {d d' : ι → ι → ℝ}
    (hTransfer : ∀ i j, i ≠ j → d i j ≤ d' i j) {E : Finset ι}
    {P beta : ℝ} {compact : Bool} {t spent : ℕ} (row : PackingCases.Row s P beta compact t spent)
    (hCompact : Fin spent → compact = true)
    (reservation : Reservation (s.M + t) E)
    (hPair : ∀ j, ∀ x ∈ reservation.pair j, ∀ y ∈ reservation.pair j,
      x ≠ y → d x y ≤ 2 * largestRadius s.R j.val)
    (stock : Fin (1000 * s.H + s.H) → Fin 3 ↪ ι)
    (hStock : ∀ i j, i ≠ j → Disjoint (tripleSites (stock i)) (tripleSites (stock j)))
    (hAvoid : ∀ i, Disjoint (tripleSites (stock i)) (E ∪ reservation.sites))
    (hFit : ∀ i, TripleFits s.RStar d' P beta compact (stock i)) :
    Nonempty (Allocation s d d' E) := by
  obtain ⟨hP, hPH, hβ, hβP, _, hC, _, ht⟩ := row.valid
  change (row.C : ℝ) ≤ 2 * (s.H : ℝ) at hC
  change (t : ℝ) ≤ (s.H : ℝ) at ht
  have hSpent := row.spent_le_stock
  refine exists_allocation_of_reservations s d d' E (C := row.C) (spent := spent)
    hP hPH hβ hβP (by exact_mod_cast ht) (by exact_mod_cast hC)
    row.spent_le_initial hSpent row.spare_eq row.type_slack
    reservation stock hStock hAvoid hFit hPair ?_
  intro j x hx y hy hne
  let g := stock (Fin.castLE (by omega) j)
  obtain ⟨u, rfl⟩ := mem_tripleSites.mp hx
  obtain ⟨v, rfl⟩ := mem_tripleSites.mp hy
  have hne' : u ≠ v := fun h => hne (congrArg g h)
  have hBound : TripleFits s.RStar d' P beta compact g := hFit _
  simp only [TripleFits, hCompact j, ite_true] at hBound
  have hDistance := (hTransfer _ _ hne).trans (hBound u v hne')
  have hRadius := row.spent_fit j
  unfold TripleRadii.compactL at hRadius
  linarith only [hRadius, hDistance]

variable [Fintype ι]

/-- The regular branches first reserve the prescribed pairs, then select the
charged stock and allocate the largest labels according to the numerical row. -/
theorem exists_regular_allocation (s : PackingThresholds.Input) (d d' : ι → ι → ℝ)
    (hSym : ∀ i j, d i j = d j i) (hPack : PackingCountBound s d)
    (hCard : Fintype.card ι = s.q (6000 * s.H))
    (hTransfer : ∀ i j, i ≠ j → d i j ≤ d' i j)
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < d' i j)
    {ell : ℝ} (hLength : ell ≤ (s.k : ℝ)^2 + s.slack)
    (hPositive : s.r * s.RStar < (s.k : ℝ)^2 + s.slack)
    (E : Finset ι) (hE : E.card ≤ 100 * s.H)
    (hEExact : (E.card : ℝ) ≤ 1 + 14 * s.delta / s.k)
    (supply : TripleSupply s d' ell E)
    (hRegular : (7 / 10000 : ℝ) * s.H ≤ s.A ∨ 1000 < s.H ∨ 0 < s.M) :
    Nonempty (Allocation s d d' E) := by
  by_cases hOne : (7 / 10000 : ℝ) * s.H ≤ s.A
  · obtain ⟨reservation, hPair⟩ := exists_first_reservation s d hSym hPack hCard E hE
    obtain ⟨predicted⟩ := PackingCases.caseOne_row s true hOne
    obtain ⟨hp₀, hpH, hβ₀, hβP, _, _, _, _⟩ := predicted.valid
    obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := stock_for_reservation s reservation
      s.M_le_H hE supply hp₀ hpH hβ₀ hβP (PackingCases.caseOne_length_bound s hOne hLength)
    obtain ⟨row⟩ := PackingCases.caseOne_row s compact hOne
    exact allocation_of_row s hTransfer row (fun j => j.elim0) reservation hPair stock hStock hAvoid hFit
  have hA := lt_of_not_ge hOne
  by_cases hH : 1000 < s.H
  · let P := s.A + caseTwoB s
    obtain ⟨hLower, hUpper⟩ := PackingCases.caseTwo_P_bounds s hH hA hPositive
    have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
    have hp₀ : 1 ≤ P := by dsimp only [P]; linarith only [hLower, hHR]
    have hpH : P ≤ 2 * (s.H : ℝ) := by dsimp only [P]; linarith only [hUpper, hHR]
    have hβP : 0 ≤ 3 * P := by linarith only [hp₀]
    have hLength' : ell - s.r * (s.RStar + 0 / 2) < (62 / 10000 : ℝ) * P * s.k := by
      simpa only [zero_div, add_zero, P] using PackingCases.caseTwo_length_bound s hH hA hPositive hLength
    have hFirst : 0 < 1000 * s.H + s.H := by have := s.one_le_H; omega
    by_cases hHM : s.H < 2 * s.M
    · obtain ⟨reservation, hPair⟩ := exists_first_reservation s d hSym hPack hCard E hE
      obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := stock_for_reservation s reservation
        s.M_le_H hE supply hp₀ hpH le_rfl hβP hLength'
      have hCompact := PackingCases.compact_of_beta_zero hSep (stock ⟨0, hFirst⟩) (hFit ⟨0, hFirst⟩)
      subst compact
      obtain ⟨row⟩ := PackingCases.caseTwo_first_row s hH hA hHM hPositive
      exact allocation_of_row s hTransfer row (fun _ => rfl) reservation hPair stock hStock hAvoid hFit
    · have hHM' := le_of_not_gt hHM
      have hD := PackingCases.caseTwo_excluded_upper s hH hA hPositive hEExact
      obtain ⟨reservation, hPair⟩ :=
        exists_second_reservation s d hSym hPack hCard E hH hHM' hA hD
      have hL : s.M + caseTwoB s ≤ s.H := by have := second_reserved_indices s hHM'; omega
      obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := stock_for_reservation s reservation
        hL hE supply hp₀ hpH le_rfl hβP hLength'
      have hCompact := PackingCases.compact_of_beta_zero hSep (stock ⟨0, hFirst⟩) (hFit ⟨0, hFirst⟩)
      subst compact
      obtain ⟨row⟩ := PackingCases.caseTwo_second_row s hH hA hPositive
      exact allocation_of_row s hTransfer row (fun j => j.elim0) reservation hPair stock hStock hAvoid hFit
  · have hM : 0 < s.M := (hRegular.resolve_left hOne).resolve_left hH
    have hSmall := le_of_not_gt hH
    have hAZero := PackingCases.caseThree_A_eq_zero s hSmall hA hPositive
    have hHR : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
    have hLen : ell - s.r * (s.RStar + 1 / 2) < (62 / 10000 : ℝ) * 1 * s.k := by
      simpa only [mul_one] using PackingCases.caseThree_length_bound s hSmall hAZero hLength
    obtain ⟨reservation, hPair⟩ := exists_first_reservation s d hSym hPack hCard E hE
    obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := stock_for_reservation s reservation
      s.M_le_H hE supply le_rfl (by linarith only [hHR]) zero_le_one (by norm_num) hLen
    cases compact
    · obtain ⟨row⟩ := PackingCases.caseThree_positive_row s false hAZero hM
      exact allocation_of_row s hTransfer row (fun j => j.elim0) reservation hPair stock hStock hAvoid hFit
    · obtain ⟨row⟩ := PackingCases.caseThree_positive_row s true hAZero hM
      exact allocation_of_row s hTransfer row (fun _ => rfl) reservation hPair stock hStock hAvoid hFit

end Allocation

attribute [local instance] PendantExtension.metricSpace PackingRaised.space_compact

private theorem packing_count_bound {X ι : Type*} [MetricSpace X]
    (s : PackingThresholds.Input) (net : Finset X) (mark : ι ↪ X) (hMark : ∀ i, mark i ∈ net)
    (hCount : ∀ j : ℕ, s.q j = packingCount net (s.R - j)) :
    PackingCountBound s (fun i j => dist (mark i) (mark j)) := by
  intro j W hSep
  let points := W.map mark
  have hSub : points ⊆ net := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hMark i
  have hSeparated : (points : Set X).Pairwise fun x y => 2 * (s.R - j) < dist x y := by
    intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hSep i hi l hl (fun he => hne (congrArg mark he))
  obtain ⟨M, hM, hMCard⟩ := exists_maximumPacking net (s.R - j)
  rw [hCount j, ← hMCard]
  simpa only [points, Finset.card_map] using hM.2.2 points hSub hSeparated

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : PackingExtremal.Input T k} (P : I.ExtremalPackings)
variable [Nonempty ↥P.recent] [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
variable [BorelSpace (Space I.thresholds P.recent P.appendSet)]

/-- The five regular rows supply initial groups and the exceptional demands
from the actual augmented piece. All private demands are restricted to the
original tree. -/
theorem exists_demands (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k)
    (hRegular : (7 / 10000 : ℝ) * I.thresholds.H ≤ I.thresholds.A ∨
      1000 < I.thresholds.H ∨ 0 < I.thresholds.M) :
    let s := I.thresholds
    let T₀ := original s P.recent P.appendSet T
    let U := enlarged s P.recent P.appendSet T
    ∃ (E : Finset ↥P.recent), E.card ≤ 100 * s.H ∧
      ∃ (p : Allocation s (fun i j : ↥P.recent => dist (i : X) (j : X))
        (chargedDist (marks s P.recent P.appendSet) (A.sites.charge A.tree U)) E),
      ∃ (initialDemand : Fin (s.M + p.t) → Set (Space s P.recent P.appendSet))
        (exceptionalDemand : Fin E.card → Set (Space s P.recent P.appendSet)),
      (∀ j i, i ∈ p.initial j → A.sites.privateTree A.tree T₀ i ⊆ initialDemand j) ∧
      (∀ j x, x ∈ initialDemand j → ∀ y, y ∈ initialDemand j →
        dist x y ≤ 2 * ((s.k : ℝ) - 1 / 2 - j.val)) ∧
      (∀ j x, x ∈ exceptionalDemand j → ∀ y, y ∈ exceptionalDemand j →
        dist x y ≤ 2 * (s.RStar - exceptionalSlack s)) ∧
      (∀ i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : ↥P.recent)),
        ∀ x ∈ A.sites.privateTree A.tree T₀ i, ∀ y ∈ A.sites.privateTree A.tree T₀ i,
          dist x y ≤ 2 * (s.RStar - exceptionalSlack s)) ∧
      T₀ ⊆ (⋃ j, initialDemand j) ∪ (⋃ j, exceptionalDemand j) ∪
        ⋃ i : {i : ↥P.recent // i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : ↥P.recent))},
          A.sites.privateTree A.tree T₀ i.val := by
  classical
  let s := I.thresholds
  let T₀ := original s P.recent P.appendSet T
  let U := enlarged s P.recent P.appendSet T
  let e := embed s P.recent P.appendSet
  let tip := marks s P.recent P.appendSet
  let charge := A.sites.charge A.tree U
  let : Nontrivial ↥P.recent := recent_nontrivial P
  have hCard : Fintype.card ↥P.recent = s.q (6000 * s.H) :=
    (Fintype.card_coe P.recent).trans P.recent_card
  have hPack : PackingCountBound s (fun i j : ↥P.recent => dist (i : X) (j : X)) := by
    let mark : ↥P.recent ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    have hK : s.k = k := I.rank_eq
    exact packing_count_bound s I.net mark (fun i => P.recent_packing.1 i.property)
      (fun j => by simpa only [PackingThresholds.Input.R, hK] using I.count_eq j)
  have hPositive : s.r * s.RStar < (s.k : ℝ)^2 + s.slack := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ↥P.recent
    have hHull := ThresholdMarkBudget.card_mul_lt_hullLength A.tree tip s.RStar_pos A.mark_separated hij
    change _ < (RealTree.lengthMeasure _ (indexedTreeSpan tip)).toReal at hHull
    have hU := ENNReal.toReal_mono A.length_ne_top (measure_mono A.mark_subset)
    simpa only [PackingThresholds.Input.r, hCard] using hHull.trans_le (hU.trans A.length_bound)
  have hCharge (i : ↥P.recent) : 0 ≤ charge i :=
    A.sites.charge_nonneg A.tree A.mark_subset A.length_ne_top i
  have hTransfer (i j : ↥P.recent) (hne : i ≠ j) :
      dist (i : X) (j : X) ≤ chargedDist tip charge i j := by
    rw [chargedDist, ite_eq_right hne]
    dsimp only [tip]
    rw [dist_marks_of_ne s P.recent P.appendSet hne]
    linarith only [hCharge i, hCharge j, extensionHeight_nonneg s P.recent P.appendSet i,
      extensionHeight_nonneg s P.recent P.appendSet j]
  have hSeparated (i j : ↥P.recent) (hne : i ≠ j) :
      2 * s.RStar < chargedDist tip charge i j := by
    rw [chargedDist, ite_eq_right hne]
    linarith only [hCharge i, hCharge j, A.mark_separated i j hne]
  obtain ⟨E, assigned, hE, hEExact, _, hEDiam, hSmall, hCov⟩ :=
    A.exists_central_assignment P tree hT
  obtain ⟨ell, hLength, supply⟩ := exists_charged_triple_supply s A.tree tip A.sites
    A.enlarged_compact A.mark_subset A.length_ne_top A.mark_separated A.length_bound hCard E
  obtain ⟨p⟩ := exists_regular_allocation s (fun i j : ↥P.recent => dist (i : X) (j : X))
    (chargedDist tip charge) (fun _ _ => dist_comm _ _) hPack hCard hTransfer hSeparated
    hLength hPositive E hE hEExact supply hRegular
  let radius (j : Fin (s.M + p.t)) := (s.k : ℝ) - 1 / 2 - j.val
  let enumerate := exceptionalEquiv E
  let initialDemand (j : Fin (s.M + p.t)) := ⋃ i : ↥(p.initial j), A.sites.privateTree A.tree T₀ i.val
  let exceptionalDemand (j : Fin E.card) := assigned (enumerate j).val
  have hRange : range (fun j : Fin E.card => (enumerate j : ↥P.recent)) = (E : Set ↥P.recent) :=
    exceptional_range (E := E)
  have hRadius (j : Fin (s.M + p.t)) : s.RStar - exceptionalSlack s ≤ radius j := by
    have hJ : (j.val : ℝ) ≤ (s.M : ℝ) + p.t := by exact_mod_cast j.isLt.le
    have hTBound : (p.t : ℝ) ≤ s.H := by exact_mod_cast p.t_le
    unfold radius exceptionalSlack PackingThresholds.Input.RStar PackingThresholds.Input.R
    linarith only [hJ, hTBound, Nat.cast_nonneg (α := ℝ) s.H]
  refine ⟨E, hE, p, initialDemand, exceptionalDemand, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hi z hz
    exact mem_iUnion_of_mem ⟨i, hi⟩ hz
  · intro j
    have hWithin : ∀ i ∈ p.initial j, ∀ x ∈ A.sites.privateTree A.tree T₀ i,
        ∀ y ∈ A.sites.privateTree A.tree T₀ i, dist x y ≤ 2 * radius j := by
      intro i hi x hx y hy
      have hNot : i ∉ E := fun he => Finset.disjoint_left.mp (p.initial_avoid j) hi he
      exact (hSmall i hNot x hx y hy).trans (by linarith only [hRadius j])
    have hBetween : ∀ i ∈ p.initial j, ∀ l ∈ p.initial j, i ≠ l →
        dist (e i) (e l) ≤ 2 * radius j := by
      intro i hi l hl hne
      have he : Isometry e := isometry_embed s P.recent P.appendSet
      rw [he.dist_eq]
      simpa only [radius, largestRadius, PackingThresholds.Input.R] using p.initial_dist j i hi l hl hne
    exact A.sites.pairwise_dist_le_group_original_private A.tree A.mark_separated
      (p.initial j) (fun i => e i) A.original_marks A.original_height hWithin hBetween
  · exact fun j => hEDiam (enumerate j).val (enumerate j).property
  · intro i hi
    rw [hRange] at hi
    exact hSmall i hi
  · intro z hz
    rcases hCov hz with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have he : z ∈ exceptionalDemand (enumerate.symm i) := by
        simpa only [exceptionalDemand, Equiv.apply_symm_apply] using hi
      exact Or.inl (Or.inr (mem_iUnion_of_mem _ he))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion_of_mem ⟨i.val, hRange.symm ▸ i.property⟩ hi)

end Burning.PackingRegular

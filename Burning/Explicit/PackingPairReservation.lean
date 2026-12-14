/-
Reservation of disjoint pairs before triple selection in §7.5 of V3.

The only geometric input is the original packing-count bound.  Maximal finite
matchings supply pairs outside the excluded set; their sites are occupied
before any triples are chosen and unused pairs can be returned afterwards.
-/
module

public import Burning.Explicit.PackingThresholds
public import Burning.LargeLabelGroups
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Burning.PackingPairReservation

open Finset LargeLabelGroups

variable {I : Type*} [DecidableEq I]

/-- The original packing-count hypothesis at every radius. -/
def PackingCountBound (s : PackingThresholds.Input) (d : I → I → ℝ) : Prop :=
  ∀ (j : ℕ) (W : Finset I),
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 2 * (s.R - j) < d x y) → W.card ≤ s.q j

/-- Sites occupied by an indexed family of groups. -/
def occupied {L : ℕ} (pair : Fin L → Finset I) : Finset I := univ.biUnion pair

@[simp] theorem mem_occupied {L : ℕ} {pair : Fin L → Finset I} {x : I} :
    x ∈ occupied pair ↔ ∃ i, x ∈ pair i := by
  simp [occupied]

/-- Actual disjoint two-element reservations outside an excluded set. -/
structure Reservation (L : ℕ) (excluded : Finset I) where
  pair : Fin L → Finset I
  pair_card : ∀ i, (pair i).card = 2
  pair_disjoint : ∀ i j, i ≠ j → Disjoint (pair i) (pair j)
  pair_avoid : ∀ i, Disjoint (pair i) excluded

namespace Reservation

variable {L : ℕ} {excluded : Finset I}

/-- The union used by the reservation. -/
def sites (r : Reservation L excluded) : Finset I := occupied r.pair

/-- The sites belonging to reservations which were not used. -/
def unused (r : Reservation L excluded) (used : Finset (Fin L)) : Finset I :=
  r.sites \ used.biUnion r.pair

lemma sites_card (r : Reservation L excluded) : r.sites.card = 2 * L := by
  rw [sites, occupied, card_biUnion (fun i _ j _ hij => r.pair_disjoint i j hij)]
  simp [r.pair_card, mul_comm]

lemma disjoint_sites (r : Reservation L excluded) : Disjoint r.sites excluded := by
  apply disjoint_left.mpr
  intro x hx hxD
  obtain ⟨i, hi⟩ := mem_occupied.mp hx
  exact disjoint_left.mp (r.pair_avoid i) hi hxD

lemma union_card_le (r : Reservation L excluded) :
    (excluded ∪ r.sites).card ≤ excluded.card + 2 * L := by
  rw [← r.sites_card]
  exact card_union_le excluded r.sites

/-- Reserving at most `H` pairs outside `D` leaves the V3 triple-selection
exclusion well below its `101 H` allowance. -/
lemma triple_room (r : Reservation L excluded) {H : ℕ}
    (hD : excluded.card ≤ 37 * H) (hL : L ≤ H) :
    (excluded ∪ r.sites).card ≤ 39 * H := by
  have h := r.union_card_le
  omega

lemma triple_supply_room (r : Reservation L excluded) {H : ℕ}
    (hD : excluded.card ≤ 37 * H) (hL : L ≤ H) :
    (excluded ∪ r.sites).card ≤ 101 * H := by
  have h := r.triple_room hD hL
  omega

lemma unused_subset (r : Reservation L excluded) (used : Finset (Fin L)) :
    r.unused used ⊆ r.sites := sdiff_subset

lemma unused_avoid (r : Reservation L excluded) (used : Finset (Fin L)) :
    Disjoint (r.unused used) excluded :=
  r.disjoint_sites.mono_left (r.unused_subset used)

lemma unused_disjoint_used (r : Reservation L excluded) (used : Finset (Fin L)) :
    Disjoint (r.unused used) (used.biUnion r.pair) := sdiff_disjoint

end Reservation

/-- `b = ⌊H/5⌋`, the extra reservation in the large-`H` second case. -/
noncomputable def caseTwoB (s : PackingThresholds.Input) : ℕ := s.H / 5

lemma five_mul_caseTwoB_le (s : PackingThresholds.Input) :
    5 * caseTwoB s ≤ s.H := by
  have h := Nat.div_mul_le_self s.H 5
  dsimp only [caseTwoB]
  omega

/-- First-threshold matching supply outside `D`, using `D₀ = 105d`. -/
theorem first_threshold_pair_supply
    (s : PackingThresholds.Input) {sites : Finset I} {close : I → I → Prop}
    (m : MaximalPairMatching sites close) (hM : 0 < s.M) {D : ℕ}
    (hD : D ≤ 100 * s.H)
    (havailable : s.k ≤ sites.card + D + s.H)
    (hunmatched : m.unmatched.card ≤ s.q (s.M - 1)) :
    2 * s.H < m.pairs.card := by
  apply pair_card_lower_bound m hunmatched
  have hq := s.q_M_lt_of_pos hM
  have hD0 := s.H_mul_105_le_D0
  have hDk := s.D0_le_k
  omega

/-- Second-threshold supply in the small-`A`, large-`H`, `H ≥ 2M` case. -/
theorem second_threshold_pair_supply
    (s : PackingThresholds.Input) {sites : Finset I} {close : I → I → Prop}
    (m : MaximalPairMatching sites close)
    (hH : 1000 < s.H) (hHM : 2 * s.M ≤ s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H) {D : ℕ}
    (hD : (D : ℝ) < (49 / 1000 : ℝ) * s.H)
    (havailable : s.r - D ≤ (sites.card : ℝ))
    (hunmatched : m.unmatched.card ≤ s.q (6000 * (s.H - 1))) :
    s.M + caseTwoB s < m.pairs.card := by
  have hlt : max 1 s.M < s.H := by
    have h1 := s.one_le_H
    omega
  have hqNat := s.q_H_lt_of_gt_max hlt
  have hq : (s.q (6000 * (s.H - 1)) : ℝ) < ((s.k - (s.H - 1) : ℕ) : ℝ) := by
    exact_mod_cast hqNat
  have hHsub : ((s.k - (s.H - 1) : ℕ) : ℝ) = (s.k : ℝ) - ((s.H : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : s.H - 1 ≤ s.k), Nat.cast_sub s.one_le_H, Nat.cast_one]
  rw [hHsub] at hq
  have hr : s.r = (s.k : ℝ) + s.M - s.A := by
    dsimp only [PackingThresholds.Input.A]
    ring
  have hu : (m.unmatched.card : ℝ) ≤ (s.q (6000 * (s.H - 1)) : ℝ) := by
    exact_mod_cast hunmatched
  have hs := m.site_card_eq
  have hsR : (sites.card : ℝ) = 2 * (m.pairs.card : ℝ) + m.unmatched.card := by
    exact_mod_cast hs
  have hbNat := five_mul_caseTwoB_le s
  have hb : 5 * ((caseTwoB s : ℝ)) ≤ (s.H : ℝ) := by exact_mod_cast hbNat
  have hHMR : 2 * (s.M : ℝ) ≤ (s.H : ℝ) := by exact_mod_cast hHM
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hreal : 2 * ((s.M : ℝ) + caseTwoB s) < 2 * (m.pairs.card : ℝ) := by
    rw [hr] at havailable
    nlinarith
  have hcast : (s.M : ℝ) + caseTwoB s < (m.pairs.card : ℝ) := by nlinarith
  exact_mod_cast hcast

/-- The second reservation consumes at most the allowed `2H` indices. -/
lemma second_reserved_indices (s : PackingThresholds.Input) (hHM : 2 * s.M ≤ s.H) :
    2 * (s.M + caseTwoB s) ≤ 2 * s.H := by
  have hb := five_mul_caseTwoB_le s
  omega

/-- The second threshold is above all of the `M+b` reserved radii. -/
lemma second_pair_scale (s : PackingThresholds.Input)
    (hH : 1000 < s.H) (hHM : 2 * s.M ≤ s.H) :
    s.M + caseTwoB s ≤ 6000 * (s.H - 1) := by
  have hb := five_mul_caseTwoB_le s
  omega

private theorem matching_pairs_fit {a : ℝ} (d : I → I → ℝ)
    (hSym : ∀ x y, d x y = d y x) {sites : Finset I}
    {m : MaximalPairMatching sites (fun x y => d x y ≤ a)}
    {L : ℕ} (p : PairAllocation m.pairs L) (i : Fin L)
    {x y : I} (hx : x ∈ p.pair i) (hy : y ∈ p.pair i) (hne : x ≠ y) : d x y ≤ a := by
  obtain ⟨u, hu, v, hv, huv, hFit⟩ := m.pair_close _ (p.pair_mem i)
  have he : ({u, v} : Finset I) = p.pair i := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu
      · exact hv
    · rw [card_pair huv, p.pair_card]
  rw [← he] at hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact hFit
  · rw [hSym]
    exact hFit
  · exact (hne rfl).elim

/-- Reserve `M` disjoint pairs at the first threshold, before choosing any
triples.  Their indices fit the `M` largest balls. -/
theorem exists_first_reservation [Fintype I]
    (s : PackingThresholds.Input) (d : I → I → ℝ)
    (hSym : ∀ x y, d x y = d y x) (hPack : PackingCountBound s d)
    (hCard : Fintype.card I = s.q (6000 * s.H)) (excluded : Finset I)
    (hExcluded : excluded.card ≤ 100 * s.H) :
    ∃ r : Reservation s.M excluded,
      ∀ i, ∀ x ∈ r.pair i, ∀ y ∈ r.pair i, x ≠ y →
        d x y ≤ 2 * largestRadius s.R i.val := by
  classical
  let available : Finset I := univ \ excluded
  obtain ⟨m⟩ := exists_maximal_closePairMatching available
    (fun x y => d x y ≤ 2 * (s.R - s.M + 1))
  have hAvail : s.k ≤ available.card + excluded.card + s.H := by
    have hc := card_sdiff_add_card_eq_card (subset_univ excluded)
    change available.card + excluded.card = _ at hc
    rw [card_univ, hCard] at hc
    have hq := s.H_spec.2
    have hH := s.H_le_k
    omega
  have hUnmatched : m.unmatched.card ≤ s.q (s.M - 1) := by
    apply hPack
    intro x hx y hy hne
    have h := unmatched_dist_gt m hx hy hne
    have hM : ((s.M - 1 : ℕ) : ℝ) ≤ (s.M : ℝ) := by exact_mod_cast Nat.sub_le s.M 1
    by_cases hz : 0 < s.M
    · rw [Nat.cast_sub hz, Nat.cast_one]
      linarith only [h]
    · have hFalse : s.M = 0 := by omega
      simp only [hFalse, Nat.zero_sub, Nat.cast_zero, sub_zero] at h ⊢
      linarith only [h]
  have hEnough : s.M ≤ m.pairs.card := by
    by_cases h : 0 < s.M
    · have hsupply := first_threshold_pair_supply s m h hExcluded hAvail hUnmatched
      have hMH := s.M_le_H
      omega
    · omega
  obtain ⟨p⟩ := exists_pairAllocation m.pair_card m.pairwise_disjoint hEnough
  let r : Reservation s.M excluded := {
    pair := p.pair
    pair_card := p.pair_card
    pair_disjoint := p.pair_disjoint
    pair_avoid := fun i => disjoint_left.mpr fun x hx hf =>
      (mem_sdiff.mp (m.pairs_subset _ (p.pair_mem i) hx)).2 hf }
  refine ⟨r, fun i x hx y hy hne => ?_⟩
  exact first_threshold_radius_fit i.isLt (matching_pairs_fit d hSym p i hx hy hne)

/-- Reserve `M+b` disjoint pairs at the second threshold.  No triple sites are
removed first, so the reservation can be passed directly to triple selection. -/
theorem exists_second_reservation [Fintype I]
    (s : PackingThresholds.Input) (d : I → I → ℝ)
    (hSym : ∀ x y, d x y = d y x) (hPack : PackingCountBound s d)
    (hCard : Fintype.card I = s.q (6000 * s.H)) (excluded : Finset I)
    (hH : 1000 < s.H) (hHM : 2 * s.M ≤ s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hExcluded : (excluded.card : ℝ) < (49 / 1000 : ℝ) * s.H) :
    ∃ r : Reservation (s.M + caseTwoB s) excluded,
      ∀ i, ∀ x ∈ r.pair i, ∀ y ∈ r.pair i, x ≠ y →
        d x y ≤ 2 * largestRadius s.R i.val := by
  classical
  let available : Finset I := univ \ excluded
  obtain ⟨m⟩ := exists_maximal_closePairMatching available
    (fun x y => d x y ≤ 2 * (s.R - 6000 * (s.H - 1)))
  have hAvail : s.r - excluded.card ≤ (available.card : ℝ) := by
    have h := card_sdiff_add_card_eq_card (subset_univ excluded)
    change available.card + excluded.card = _ at h
    rw [card_univ, hCard] at h
    have hr : (available.card : ℝ) + (excluded.card : ℝ) = s.r := by
      unfold PackingThresholds.Input.r
      exact_mod_cast h
    linarith only [hr]
  have hUnmatched : m.unmatched.card ≤ s.q (6000 * (s.H - 1)) := by
    apply hPack
    intro x hx y hy hne
    have h := unmatched_dist_gt m hx hy hne
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub s.one_le_H, Nat.cast_one] using h
  have hEnough := second_threshold_pair_supply s m hH hHM hA hExcluded hAvail hUnmatched
  obtain ⟨p⟩ := exists_pairAllocation m.pair_card m.pairwise_disjoint hEnough.le
  let r : Reservation (s.M + caseTwoB s) excluded := {
    pair := p.pair
    pair_card := p.pair_card
    pair_disjoint := p.pair_disjoint
    pair_avoid := fun i => disjoint_left.mpr fun x hx hf =>
      (mem_sdiff.mp (m.pairs_subset _ (p.pair_mem i) hx)).2 hf }
  refine ⟨r, fun i x hx y hy hne => ?_⟩
  apply second_threshold_radius_fit i.isLt (second_pair_scale s hH hHM)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub s.one_le_H, Nat.cast_one] using
    matching_pairs_fit d hSym p i hx hy hne

end Burning.PackingPairReservation

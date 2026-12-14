module

public import Burning.Explicit.PackingPairReservation
public import Burning.Explicit.PackingTripleSupply
public import Burning.ManyFinishPlan

public section

namespace Burning.PackingAllocation

open Finset Set
open LargeLabelGroups (largestRadius)
open InitialGroupAllocation (occupied mem_occupied tripleSites mem_tripleSites)
open ManyFinish ManyLabels
open PackingTripleSupply (TripleFits)

variable {I : Type*} [DecidableEq I]

/-- Initial groups and retained triples, with the size and distance bounds
needed for the remaining labels. -/
structure Allocation (s : PackingThresholds.Input) (dist₀ dist₁ : I → I → ℝ)
    (except : Finset I) where
  P : ℝ
  beta : ℝ
  compact : Bool
  t : ℕ
  C : ℕ
  spentTriples : ℕ
  P_pos : 1 ≤ P
  P_le : P ≤ 2 * (s.H : ℝ)
  beta_nonneg : 0 ≤ beta
  beta_le : beta ≤ 3 * P
  t_le : t ≤ s.H
  C_le : C ≤ 2 * s.H
  spent_le : spentTriples ≤ s.M + t
  spare_eq : (C : ℝ) = s.A + t + spentTriples
  type_slack : if compact then
    0 < C ∧ TripleRadii.compactL beta P < TripleRadii.gamma C t + (C : ℝ) / 2
    else beta ≤ TripleRadii.gamma C t
  initial : Fin (s.M + t) → Finset I
  initial_card : ∀ i, (initial i).card = if i.val < spentTriples then 3 else 2
  initial_disjoint : ∀ i j, i ≠ j → Disjoint (initial i) (initial j)
  initial_avoid : ∀ i, Disjoint (initial i) except
  initial_dist : ∀ i, ∀ x ∈ initial i, ∀ y ∈ initial i, x ≠ y →
    dist₀ x y ≤ 2 * largestRadius s.R i.val
  retained : Fin (1000 * s.H) → Fin 3 ↪ I
  retained_disjoint : ∀ i j, i ≠ j → Disjoint (tripleSites (retained i)) (tripleSites (retained j))
  retained_avoid : ∀ i, Disjoint (tripleSites (retained i)) except
  retained_initial : ∀ i j, Disjoint (initial i) (tripleSites (retained j))
  retained_fit : ∀ i, TripleFits s.RStar dist₁ P beta compact (retained i)

/-- Spend the first `spent` triples and use pairs on the remaining initial
labels. The reservations assigned to the first labels are released. The next
`1000 H` triples are retained for the small labels. -/
theorem exists_allocation_of_reservations
    (s : PackingThresholds.Input) (dist₀ dist₁ : I → I → ℝ) (except : Finset I)
    {P beta : ℝ} {compact : Bool} {t C spent : ℕ}
    (hP : 1 ≤ P) (hPH : P ≤ 2 * (s.H : ℝ)) (hβ : 0 ≤ beta) (hβP : beta ≤ 3 * P)
    (ht : t ≤ s.H) (hC : C ≤ 2 * s.H) (hSpentInitial : spent ≤ s.M + t)
    (hSpentStock : spent ≤ s.H) (hSpare : (C : ℝ) = s.A + t + spent)
    (hType : if compact then
      0 < C ∧ TripleRadii.compactL beta P < TripleRadii.gamma C t + (C : ℝ) / 2
      else beta ≤ TripleRadii.gamma C t)
    (reservation : PackingPairReservation.Reservation (s.M + t) except)
    (stock : Fin (1000 * s.H + s.H) → Fin 3 ↪ I)
    (hStockDisjoint : ∀ i j, i ≠ j → Disjoint (tripleSites (stock i)) (tripleSites (stock j)))
    (hStockAvoid : ∀ i, Disjoint (tripleSites (stock i)) (except ∪ reservation.sites))
    (hStockFit : ∀ i, TripleFits s.RStar dist₁ P beta compact (stock i))
    (hPairFit : ∀ j, ∀ x ∈ reservation.pair j, ∀ y ∈ reservation.pair j,
      x ≠ y → dist₀ x y ≤ 2 * largestRadius s.R j.val)
    (hSpentFit : ∀ j : Fin spent,
      ∀ x ∈ tripleSites (stock (Fin.castLE (by omega) j)),
      ∀ y ∈ tripleSites (stock (Fin.castLE (by omega) j)), x ≠ y →
        dist₀ x y ≤ 2 * largestRadius s.R j.val) :
    Nonempty (Allocation s dist₀ dist₁ except) := by
  let initial (i : Fin (s.M + t)) : Finset I :=
    if h : i.val < spent then tripleSites (stock ⟨i.val, by omega⟩)
    else reservation.pair i
  let tailIndex (i : Fin (1000 * s.H)) : Fin (1000 * s.H + s.H) :=
    ⟨spent + i.val, by have := i.isLt; omega⟩
  let retained (i : Fin (1000 * s.H)) := stock (tailIndex i)
  have hFirst (i : Fin (s.M + t)) (hi : i.val < spent) :
      initial i = tripleSites (stock ⟨i.val, by omega⟩) := dite_eq_left hi
  have hLater (i : Fin (s.M + t)) (hi : ¬ i.val < spent) :
      initial i = reservation.pair i := dite_eq_right hi
  have hStockAway (i : Fin (1000 * s.H + s.H)) : Disjoint (tripleSites (stock i)) except :=
    (hStockAvoid i).mono_right subset_union_left
  have hPairStock (i : Fin (s.M + t)) (j : Fin (1000 * s.H + s.H)) :
      Disjoint (reservation.pair i) (tripleSites (stock j)) :=
    ((hStockAvoid j).mono_right
      (fun x hx => mem_union_right except (PackingPairReservation.mem_occupied.mpr ⟨i, hx⟩))).symm
  refine ⟨{
    P := P
    beta := beta
    compact := compact
    t := t
    C := C
    spentTriples := spent
    P_pos := hP
    P_le := hPH
    beta_nonneg := hβ
    beta_le := hβP
    t_le := ht
    C_le := hC
    spent_le := hSpentInitial
    spare_eq := hSpare
    type_slack := hType
    initial := initial
    initial_card := ?_
    initial_disjoint := ?_
    initial_avoid := ?_
    initial_dist := ?_
    retained := retained
    retained_disjoint := ?_
    retained_avoid := fun i => hStockAway (tailIndex i)
    retained_initial := ?_
    retained_fit := fun i => hStockFit (tailIndex i) }⟩
  · intro i
    by_cases hi : i.val < spent
    · rw [hFirst i hi, ite_eq_left hi]
      simp [tripleSites]
    · rw [hLater i hi, ite_eq_right hi]
      exact reservation.pair_card _
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val < spent <;> by_cases hj : j.val < spent
    · rw [hFirst i hi, hFirst j hj]
      exact hStockDisjoint _ _ (fun h =>
        hne (congrArg (fun a : Fin (1000 * s.H + s.H) => a.val) h))
    · rw [hFirst i hi, hLater j hj]
      exact (hPairStock _ _).symm
    · rw [hLater i hi, hFirst j hj]
      exact hPairStock _ _
    · rw [hLater i hi, hLater j hj]
      exact reservation.pair_disjoint i j hij
  · intro i
    by_cases hi : i.val < spent
    · rw [hFirst i hi]
      exact hStockAway _
    · rw [hLater i hi]
      exact reservation.pair_avoid _
  · intro i x hx y hy hne
    by_cases hi : i.val < spent
    · rw [hFirst i hi] at hx hy
      exact hSpentFit ⟨i.val, hi⟩ x hx y hy hne
    · rw [hLater i hi] at hx hy
      exact hPairFit i x hx y hy hne
  · intro i j hij
    apply hStockDisjoint
    intro he
    exact hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  · intro i j
    by_cases hi : i.val < spent
    · rw [hFirst i hi]
      apply hStockDisjoint
      intro he
      have hv : i.val = spent + j.val := congrArg Fin.val he
      omega
    · rw [hLater i hi]
      exact hPairStock _ (tailIndex j)

namespace Allocation

variable {s : PackingThresholds.Input} {d₀ d₁ : I → I → ℝ} {except : Finset I}
variable (allocation : Allocation s d₀ d₁ except)

/-- An initial group uses two sites and one extra site for every spent triple. -/
theorem initial_sites_card :
    (occupied allocation.initial).card = 2 * (s.M + allocation.t) + allocation.spentTriples := by
  classical
  let L := s.M + allocation.t
  let p := allocation.spentTriples
  let early := (Finset.univ : Finset (Fin L)).filter fun i => i.val < p
  have hEarly : early = (Finset.univ : Finset (Fin p)).map (Fin.castLEEmb allocation.spent_le) := by
    ext i
    simp only [early, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, h⟩ => h ▸ j.isLt⟩
  have hEarlyCard : early.card = p := by simp [hEarly, p]
  have hSum : (∑ i : Fin L, if i.val < p then (1 : ℕ) else 0) = p := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simpa [early] using hEarlyCard
  have hRecode (i : Fin L) : (if i.val < p then 3 else 2) = 2 + (if i.val < p then 1 else 0) := by
    by_cases h : i.val < p <;> simp [h]
  rw [occupied, card_biUnion (fun i _ j _ h => allocation.initial_disjoint i j h)]
  change (∑ i : Fin L, (allocation.initial i).card) = 2 * L + p
  calc
    _ = ∑ i : Fin L, (2 + if i.val < p then 1 else 0) :=
      Finset.sum_congr rfl (fun i _ => (allocation.initial_card i).trans (hRecode i))
    _ = _ := by rw [Finset.sum_add_distrib, hSum]; simp [mul_comm]

variable [Fintype I]

/-- The exact equality between the unused labels and the unused sites with the
spare labels reserved. -/
theorem remaining_label_accounting (hCard : Fintype.card I = s.q (6000 * s.H)) :
    Fintype.card I + (s.M + allocation.t) + allocation.C =
      s.k + (occupied allocation.initial).card := by
  rw [allocation.initial_sites_card, hCard]
  have h := allocation.spare_eq
  unfold PackingThresholds.Input.A PackingThresholds.Input.r at h
  have hCalc : (s.q (6000 * s.H) : ℝ) + (s.M + allocation.t : ℕ) + allocation.C =
      (s.k : ℝ) + (2 * (s.M + allocation.t) + allocation.spentTriples : ℕ) := by
    push_cast
    linarith only [h]
  exact_mod_cast hCalc

/-- The final groups use precisely the sites outside the initial groups,
retained triples and central exceptions. -/
noncomputable def leftover : Finset I :=
  univ \ (occupied allocation.initial ∪ (occupied (fun j => tripleSites (allocation.retained j)) ∪ except))

theorem leftover_card (hCard : Fintype.card I = s.q (6000 * s.H)) :
    allocation.leftover.card + ((s.M + allocation.t) + 3 * (1000 * s.H) + allocation.C +
      except.card) = s.k := by
  let Q := occupied (fun j => tripleSites (allocation.retained j))
  let P := occupied allocation.initial
  have hP (i : I) (hi : i ∈ P) : ∃ j, i ∈ allocation.initial j := mem_occupied.mp hi
  have hQ (i : I) (hi : i ∈ Q) : ∃ j, i ∈ tripleSites (allocation.retained j) := mem_occupied.mp hi
  have hQE : Disjoint Q except := disjoint_left.mpr fun i hi hiE => by
    obtain ⟨j, hj⟩ := hQ i hi
    exact (disjoint_left.mp (allocation.retained_avoid j)) hj hiE
  have hPall : Disjoint P (Q ∪ except) := disjoint_left.mpr fun i hi hiE => by
    obtain ⟨j, hj⟩ := hP i hi
    rcases mem_union.mp hiE with hiQ | hiE
    · obtain ⟨v, hv⟩ := hQ i hiQ
      exact disjoint_left.mp (allocation.retained_initial j v) hj hv
    · exact disjoint_left.mp (allocation.initial_avoid j) hj hiE
  have hCardQ : Q.card = 3 * (1000 * s.H) := by
    change (Finset.univ.biUnion (fun j => tripleSites (allocation.retained j))).card = _
    rw [Finset.card_biUnion (fun i _ j _ hij => allocation.retained_disjoint i j hij)]
    simp [tripleSites, mul_comm]
  have hsum := card_sdiff_add_card_eq_card (subset_univ (P ∪ (Q ∪ except)))
  change allocation.leftover.card + (P ∪ (Q ∪ except)).card = _ at hsum
  rw [card_union_of_disjoint hPall, card_union_of_disjoint hQE, hCardQ, card_univ] at hsum
  have hBalance := allocation.remaining_label_accounting hCard
  change Fintype.card I + (s.M + allocation.t) + allocation.C = s.k + P.card at hBalance
  omega

theorem leftover_large (hCard : Fintype.card I = s.q (6000 * s.H))
    (hE : except.card ≤ 100 * s.H) : (99 / 100 : ℝ) * s.k ≤ allocation.leftover.card := by
  have hc : (allocation.leftover.card : ℝ) +
      ((s.M + allocation.t) + 3 * (1000 * s.H) + allocation.C + except.card) = s.k := by
    exact_mod_cast allocation.leftover_card hCard
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have ht : (allocation.t : ℝ) ≤ s.H := by exact_mod_cast allocation.t_le
  have hC : (allocation.C : ℝ) ≤ 2 * s.H := by exact_mod_cast allocation.C_le
  have hER : (except.card : ℝ) ≤ 100 * s.H := by exact_mod_cast hE
  have hHR := s.H_le_k_real
  norm_num at hHR
  linarith

/-- A partition of the remaining sites into leading and later sites uses
exactly the remaining labels. -/
@[expose, reducible] noncomputable def schedule (hCard : Fintype.card I = s.q (6000 * s.H))
    {g v : ℕ} (hcount : g + v = allocation.leftover.card) : Schedule where
  k := s.k
  initial := s.M + allocation.t
  triples := 1000 * s.H
  spare := allocation.C
  exceptional := except.card
  leaders := g
  remaining := v
  balance := by have h := allocation.leftover_card hCard; omega

/-- The ordered leftover sites and the earlier allocation give the full
plan consumed by the cover assembly. -/
@[expose] noncomputable def plan (hCard : Fintype.card I = s.q (6000 * s.H))
    {g v : ℕ} (hcount : g + v = allocation.leftover.card)
    (leader : Fin g → ↥allocation.leftover) (other : Fin v → ↥allocation.leftover)
    (leaderOf : Fin v → Fin g) (hComplete : ∀ i : ↥allocation.leftover, i ∈ range leader ∨ i ∈ range other) :
    Plan (allocation.schedule hCard hcount) I where
  initial := allocation.initial
  retained := allocation.retained
  exceptional j := (EarlySites.exceptionalEquiv except j : I)
  leader j := leader j
  other j := other j
  leaderOf := leaderOf
  leader_nonexceptional j := by
    change (leader j : I) ∉ range (fun j : Fin except.card => (EarlySites.exceptionalEquiv except j : I))
    rw [EarlySites.exceptional_range]
    have he := (mem_sdiff.mp (leader j).property).2
    exact fun h => he (mem_union_right _ (mem_union_right _ h))
  site_cases i hi := by
    change i ∉ range (fun j : Fin except.card => (EarlySites.exceptionalEquiv except j : I)) at hi
    rw [EarlySites.exceptional_range] at hi
    by_cases hP : i ∈ occupied allocation.initial
    · exact Or.inl (mem_occupied.mp hP)
    · by_cases hQ : i ∈ occupied (fun j => tripleSites (allocation.retained j))
      · obtain ⟨j, hj⟩ := mem_occupied.mp hQ
        obtain ⟨x, hx⟩ := mem_tripleSites.mp hj
        exact Or.inr (Or.inl ⟨j, x, hx⟩)
      · have hleft : i ∈ allocation.leftover := mem_sdiff.mpr ⟨mem_univ _, fun h => by
          rcases mem_union.mp h with h | h
          · exact hP h
          · exact (mem_union.mp h).elim hQ hi⟩
        rcases hComplete ⟨i, hleft⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact Or.inr (Or.inr (Or.inl ⟨j, congrArg Subtype.val hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j, congrArg Subtype.val hj⟩))

end Allocation
end Burning.PackingAllocation

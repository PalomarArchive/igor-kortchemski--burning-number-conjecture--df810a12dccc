module

public import Burning.ManyFinish
public import Burning.InitialGroupAllocation

@[expose] public section

namespace Burning.ManyFinish

open Finset Set Metric MeasureTheory BGW.ContinuumTrees ManyLabels InitialGroupAllocation
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Changing the arm order in a triple preserves the completion of the site cover. -/
def Plan.orientRetained {b : Schedule} (p : Plan b I) (retained : Fin b.triples → Fin 3 ↪ I)
    (he : ∀ j, tripleSites (retained j) = tripleSites (p.retained j)) : Plan b I where
  __ := p
  retained := retained
  site_cases i hi := by
    rcases p.site_cases i hi with h | h | h | h
    · exact Or.inl h
    · obtain ⟨j, a, rfl⟩ := h
      have hmem : p.retained j a ∈ tripleSites (retained j) := by
        rw [he]
        exact mem_tripleSites.mpr ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := mem_tripleSites.mp hmem
      exact Or.inr (Or.inl ⟨j,c,hc⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The used sites after the largest balls and the retained triples, together
with the exceptional sites removed before ordering the final groups. -/
structure EarlySites (s : SeparationThresholds.Input) (E : Finset I) where
  t : ℕ
  C : ℕ
  t_le : t ≤ s.H
  C_le : C ≤ 2*s.H
  initial : Fin (s.M+t) → Finset I
  retained : Fin (1000*s.H) → Fin 3 ↪ I
  initial_avoid : ∀ i, Disjoint (initial i) E
  retained_avoid : ∀ i, Disjoint (tripleSites (retained i)) E
  initial_retained : ∀ i j, Disjoint (initial i) (tripleSites (retained j))
  retained_disjoint : ∀ i j, i ≠ j → Disjoint (tripleSites (retained i)) (tripleSites (retained j))
  accounting : Fintype.card I + (s.M+t) + C = s.k + (occupied initial).card

namespace EarlySites

variable {s : SeparationThresholds.Input} {E : Finset I} (a : EarlySites s E)

/-- Ordinary rows of the first allocation already furnish the early-site data. -/
def ofAllocation {d₀ d₁ : I → I → ℝ} (p : Allocation s d₀ d₁ E)
    (hCard : Fintype.card I = s.q (6000*s.H)) : EarlySites s E where
  t := p.t
  C := p.C
  t_le := p.t_le_H
  C_le := p.C_le_two_H
  initial := p.initial
  retained := p.retained
  initial_avoid := p.initial_avoid
  retained_avoid := p.retained_avoid
  initial_retained := p.retained_initial
  retained_disjoint := p.retained_disjoint
  accounting := p.remaining_label_accounting hCard

/-- Every site remaining to be handled by the final groups. -/
noncomputable def leftover : Finset I :=
  univ \ (occupied a.initial ∪ (occupied (fun j => tripleSites (a.retained j)) ∪ E))

theorem leftover_card : a.leftover.card + ((s.M+a.t) + 3*(1000*s.H) + a.C + E.card) = s.k := by
  let Q := occupied (fun j => tripleSites (a.retained j))
  let P := occupied a.initial
  have hP (i : I) (hi : i ∈ P) : ∃ j, i ∈ a.initial j := mem_occupied.mp hi
  have hQ (i : I) (hi : i ∈ Q) : ∃ j, i ∈ tripleSites (a.retained j) := mem_occupied.mp hi
  have hQE : Disjoint Q E := disjoint_left.mpr fun i hi hiE => by
    obtain ⟨j, hj⟩ := hQ i hi
    exact (disjoint_left.mp (a.retained_avoid j)) hj hiE
  have hPall : Disjoint P (Q ∪ E) := disjoint_left.mpr fun i hi hiE => by
    obtain ⟨j, hj⟩ := hP i hi
    rcases mem_union.mp hiE with hiQ | hiE
    · obtain ⟨v, hv⟩ := hQ i hiQ
      exact disjoint_left.mp (a.initial_retained j v) hj hv
    · exact disjoint_left.mp (a.initial_avoid j) hj hiE
  have hCardQ : Q.card = 3*(1000*s.H) := by
    change (Finset.univ.biUnion (fun j => tripleSites (a.retained j))).card = _
    rw [Finset.card_biUnion (fun i _ j _ hij => a.retained_disjoint i j hij)]
    simp [tripleSites, mul_comm]
  have hsum := card_sdiff_add_card_eq_card
    (subset_univ (P ∪ (Q ∪ E)))
  change a.leftover.card + (P ∪ (Q ∪ E)).card = _ at hsum
  rw [card_union_of_disjoint hPall, card_union_of_disjoint hQE, hCardQ, card_univ] at hsum
  have hBalance := a.accounting
  change Fintype.card I + (s.M+a.t) + a.C = s.k + P.card at hBalance
  omega

theorem leftover_large (hE : E.card ≤ 100*s.H) : (99/100 : ℝ) * s.k ≤ a.leftover.card := by
  have h := a.leftover_card
  have hc : (a.leftover.card : ℝ) + ((s.M+a.t) + 3*(1000*s.H) + a.C + E.card) = s.k := by
    exact_mod_cast h
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have ht : (a.t : ℝ) ≤ s.H := by exact_mod_cast a.t_le
  have hC : (a.C : ℝ) ≤ 2*s.H := by exact_mod_cast a.C_le
  have hER : (E.card : ℝ) ≤ 100*s.H := by exact_mod_cast hE
  have hHR := s.H_le_k_real
  norm_num at hHR
  linarith

/-- The schedule receives exactly one remaining label per site after the
initial, exceptional, and retained groups. -/
@[reducible] noncomputable def schedule {g v : ℕ} (hcount : g+v = a.leftover.card) : Schedule where
  k := s.k
  initial := s.M+a.t
  triples := 1000*s.H
  spare := a.C
  exceptional := E.card
  leaders := g
  remaining := v
  balance := by have hh := a.leftover_card; omega

/-- Enumerate the finite exceptional set by actual consecutive slots. -/
noncomputable def exceptionalEquiv (E : Finset I) : Fin E.card ≃ ↥E := E.equivFin.symm

omit [Fintype I] [DecidableEq I] in
theorem exceptional_range : range (fun j : Fin E.card => (exceptionalEquiv E j : I)) = (E : Set I) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact (exceptionalEquiv E j).property
  · intro hx
    exact ⟨(exceptionalEquiv E).symm ⟨x, hx⟩, by simp⟩

/-- An ordering of the leftover finite sites provides the complete demand
classification needed by the last cover assembly. -/
noncomputable def plan {g v : ℕ} (hcount : g+v = a.leftover.card)
    (leader : Fin g → ↥a.leftover) (other : Fin v → ↥a.leftover) (leaderOf : Fin v → Fin g)
    (hComplete : ∀ i : ↥a.leftover, i ∈ range leader ∨ i ∈ range other) :
    Plan (a.schedule hcount) I where
  initial := a.initial
  retained := a.retained
  exceptional j := (exceptionalEquiv E j : I)
  leader j := leader j
  other j := other j
  leaderOf := leaderOf
  leader_nonexceptional j := by
    change (leader j : I) ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : I))
    rw [exceptional_range]
    have he := (mem_sdiff.mp (leader j).property).2
    exact fun h => he (mem_union_right _ (mem_union_right _ h))
  site_cases i hi := by
    change i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : I)) at hi
    rw [exceptional_range] at hi
    by_cases hP : i ∈ occupied a.initial
    · exact Or.inl (mem_occupied.mp hP)
    · by_cases hQ : i ∈ occupied (fun j => tripleSites (a.retained j))
      · obtain ⟨j, hj⟩ := mem_occupied.mp hQ
        obtain ⟨x, hx⟩ := mem_tripleSites.mp hj
        exact Or.inr (Or.inl ⟨j,x,hx⟩)
      · have hleft : i ∈ a.leftover := mem_sdiff.mpr ⟨mem_univ _, fun h => by
          rcases mem_union.mp h with h | h
          · exact hP h
          · exact (mem_union.mp h).elim hQ hi⟩
        rcases hComplete ⟨i, hleft⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact Or.inr (Or.inr (Or.inl ⟨j, congrArg Subtype.val hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j, congrArg Subtype.val hj⟩))

end EarlySites
end Burning.ManyFinish

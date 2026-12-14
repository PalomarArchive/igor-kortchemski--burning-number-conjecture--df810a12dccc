module

public import Burning.LargeLabelGroups
public import Burning.ManyTripleSelection
public import Burning.ManyRankInput
public import Burning.Geometry.ManyCentralCover
public import Burning.TripleRadii
public import Mathlib.Logic.Equiv.Fin.Basic

public section

namespace Burning
namespace InitialGroupAllocation

open Finset LargeLabelGroups

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Sites in one indexed triple. -/
@[expose] def tripleSites (e : Fin 3 ↪ I) : Finset I := univ.map e

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_tripleSites {e : Fin 3 ↪ I} {x : I} :
    x ∈ tripleSites e ↔ ∃ j, e j = x := by simp [tripleSites]

/-- The union of the sites used by indexed groups. -/
@[expose] def occupied {L : ℕ} (group : Fin L → Finset I) : Finset I := univ.biUnion group

omit [Fintype I] in
@[simp] theorem mem_occupied {L : ℕ} {group : Fin L → Finset I} {x : I} :
    x ∈ occupied group ↔ ∃ j, x ∈ group j := by simp [occupied]

omit [Fintype I] in
private theorem occupied_card {L w : ℕ} (group : Fin L → Finset I)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (group i) (group j))
    (hCard : ∀ i, (group i).card = w) :
    (occupied group).card = L * w := by
  rw [occupied, card_biUnion (fun i _ j _ hij => hDisjoint i j hij)]
  simp [hCard]

/-- The group type carried forward into the retained-triple step. -/
@[expose] def TripleFits (s : SeparationThresholds.Input) (d : I → I → ℝ)
    (P beta : ℝ) (compact : Bool) (g : Fin 3 ↪ I) : Prop :=
  if compact then
    ∀ i j, i ≠ j → d (g i) (g j) ≤ 2 * s.RStar + beta + (2 / 5 : ℝ) * P
  else
    d (g 0) (g 1) ≤ 2 * s.RStar + beta ∧
    d (g 0) (g 2) ≤ 2 * s.RStar + 100 * P ∧ d (g 1) (g 2) ≤ 2 * s.RStar + 100 * P

/-- Input from §7.4. The extra exclusions can depend on the pair matching,
which is essential when Case 2 reserves its pairs before selecting triples. -/
@[expose] def TripleSupply (s : SeparationThresholds.Input) (d : I → I → ℝ)
    (ell : ℝ) (except : Finset I) : Prop :=
  ∀ (P beta : ℝ) (blocked : Finset I), 1 ≤ P → P ≤ 2 * (s.H : ℝ) →
    0 ≤ beta → beta ≤ 3 * P → blocked.card ≤ 2 * s.H →
    (except ∪ blocked).card ≤ 101 * s.H →
    ell - s.r * (s.RStar + beta / 2) ≤ P * (s.k : ℝ) / 100 →
    ∃ (compact : Bool) (triple : Fin (1000 * s.H + s.H) → Fin 3 ↪ I),
      (∀ i j, i ≠ j → Disjoint (tripleSites (triple i)) (tripleSites (triple j))) ∧
      (∀ i, Disjoint (tripleSites (triple i)) (except ∪ blocked)) ∧
      ∀ i, TripleFits s d P beta compact (triple i)

/-- The initial groups, exact spare-label count, and the retained homogeneous
triples required after the regular rows of §7.5. -/
structure Allocation (s : SeparationThresholds.Input) (dist₀ dist₁ : I → I → ℝ)
    (except : Finset I) where
  row : AllocationCase
  compact : Bool
  t : ℕ
  C : ℕ
  spentTriples : ℕ
  spent_le : spentTriples ≤ s.M + t
  t_eq : (t : ℝ) = (parameters s row).t
  C_eq : (C : ℝ) = (parameters s row).C
  valid : (parameters s row).Valid s.H
  spare_eq : (C : ℝ) = s.A + t + spentTriples
  type_slack : if compact then
    0 < C ∧ (parameters s row).beta + (2 / 5 : ℝ) * (parameters s row).P <
      2 * ((C : ℝ) - t) + 1 + C / 2
    else (parameters s row).beta ≤ 2 * ((C : ℝ) - t) + 1
  initial : Fin (s.M + t) → Finset I
  initial_card : ∀ i, (initial i).card = if i.val < spentTriples then 3 else 2
  initial_disjoint : ∀ i j, i ≠ j → Disjoint (initial i) (initial j)
  initial_avoid : ∀ i, Disjoint (initial i) except
  initial_dist : ∀ i, ∀ x ∈ initial i, ∀ y ∈ initial i, x ≠ y →
    dist₀ x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) i.val
  retained : Fin (1000 * s.H) → Fin 3 ↪ I
  retained_disjoint : ∀ i j, i ≠ j → Disjoint (tripleSites (retained i)) (tripleSites (retained j))
  retained_avoid : ∀ i, Disjoint (tripleSites (retained i)) except
  retained_initial : ∀ i j, Disjoint (initial i) (tripleSites (retained j))
  retained_fit : ∀ i, TripleFits s dist₁ (parameters s row).P (parameters s row).beta compact (retained i)

/-- The original marks inherit the packing bounds of the two exact thresholds. -/
@[expose] def RankBound (s : SeparationThresholds.Input) (d : I → I → ℝ) : Prop :=
  ∀ (j : ℕ) (W : Finset I),
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 2 * ((s.k : ℝ) - 1 / 2 - j) < d x y) →
    W.card ≤ s.q j

omit [Fintype I] in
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
      exact hz.elim (fun h => h ▸ hu) (fun h => h ▸ hv)
    · rw [p.pair_card, card_pair huv]
  rw [← he] at hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact hFit
  · rwa [hSym]
  · exact (hne rfl).elim

private theorem exists_first_pairs (s : SeparationThresholds.Input) (d : I → I → ℝ)
    (hSym : ∀ x y, d x y = d y x) (hRank : RankBound s d)
    (hCard : Fintype.card I = s.q (6000 * s.H)) (except : Finset I)
    (hExcept : except.card ≤ 100 * s.H)
    (triple : Fin (1000 * s.H + s.H) → Fin 3 ↪ I)
    (hStock : ∀ i j, i ≠ j → Disjoint (tripleSites (triple i)) (tripleSites (triple j))) :
    ∃ pair : Fin s.M → Finset I, (∀ i, (pair i).card = 2) ∧
      (∀ i j, i ≠ j → Disjoint (pair i) (pair j)) ∧
      (∀ i, Disjoint (pair i) (except ∪ occupied (fun j => tripleSites (triple j)))) ∧
      (∀ i, ∀ x ∈ pair i, ∀ y ∈ pair i, x ≠ y →
        d x y ≤ 2 * ((s.k : ℝ) - 1 / 2 - s.M + 1)) := by
  classical
  let forbid := except ∪ occupied (fun j => tripleSites (triple j))
  let available : Finset I := univ \ forbid
  let R : ℝ := (s.k : ℝ) - 1 / 2
  obtain ⟨m⟩ := exists_maximal_closePairMatching available (fun x y => d x y ≤ 2 * (R - s.M + 1))
  have hOcc := occupied_card (w := 3) (fun j => tripleSites (triple j)) hStock
    (fun j => by simp [tripleSites])
  have hAvail : s.k ≤ available.card + 101 * s.H + 3 * (1000 * s.H + s.H) := by
    have hc := card_sdiff_add_card_eq_card (subset_univ forbid)
    change available.card + forbid.card = _ at hc
    rw [card_univ, hCard] at hc
    have hu := card_union_le except (occupied (fun j => tripleSites (triple j)))
    change forbid.card ≤ _ at hu
    have hq := s.H_spec.2
    have hH := s.H_le_k
    omega
  have hUnmatched : m.unmatched.card ≤ s.q (s.M - 1) := by
    apply hRank
    intro x hx y hy hne
    have h := unmatched_dist_gt m hx hy hne
    have hM : ((s.M - 1 : ℕ) : ℝ) ≤ (s.M : ℝ) := by exact_mod_cast Nat.sub_le s.M 1
    by_cases hz : 0 < s.M
    · rw [Nat.cast_sub hz, Nat.cast_one]
      dsimp only [R] at h
      linarith only [h]
    · have hFalse : s.M = 0 := by omega
      simp only [hFalse, Nat.zero_sub, Nat.cast_zero, sub_zero] at h ⊢
      dsimp only [R] at h
      linarith only [h]
  have hEnough : s.M ≤ m.pairs.card := by
    by_cases h : 0 < s.M
    · exact (first_threshold_pair_supply s rfl m h hAvail hUnmatched).le
    · omega
  obtain ⟨p⟩ := exists_pairAllocation m.pair_card m.pairwise_disjoint hEnough
  refine ⟨p.pair, p.pair_card, p.pair_disjoint, fun i => ?_, fun i x hx y hy hne => ?_⟩
  · exact Finset.disjoint_left.mpr fun x hx hf =>
      (Finset.mem_sdiff.mp (m.pairs_subset _ (p.pair_mem i) hx)).2 hf
  · exact matching_pairs_fit d hSym p i hx hy hne

private theorem exists_second_pairs (s : SeparationThresholds.Input) (d : I → I → ℝ)
    (hSym : ∀ x y, d x y = d y x) (hRank : RankBound s d)
    (hCard : Fintype.card I = s.q (6000 * s.H)) (except : Finset I)
    (hH : 1000 < s.H) (hHM : 2 * s.M ≤ s.H)
    (hA : s.A < (s.H : ℝ) / 10000) (hExcept : (except.card : ℝ) < (27 / 1000 : ℝ) * s.H) :
    ∃ pair : Fin (s.M + caseTwoB s) → Finset I, (∀ i, (pair i).card = 2) ∧
      (∀ i j, i ≠ j → Disjoint (pair i) (pair j)) ∧
      (∀ i, Disjoint (pair i) except) ∧
      (∀ i, ∀ x ∈ pair i, ∀ y ∈ pair i, x ≠ y →
        d x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) i.val) := by
  classical
  let available : Finset I := univ \ except
  let R : ℝ := (s.k : ℝ) - 1 / 2
  obtain ⟨m⟩ := exists_maximal_closePairMatching available
    (fun x y => d x y ≤ 2 * (R - 6000 * (s.H - 1)))
  have hAvail : s.r - except.card ≤ (available.card : ℝ) := by
    have h := card_sdiff_add_card_eq_card (subset_univ except)
    change available.card + except.card = _ at h
    rw [card_univ, hCard] at h
    have hr : (available.card : ℝ) + (except.card : ℝ) = s.r := by
      unfold SeparationThresholds.Input.r
      exact_mod_cast h
    linarith only [hr]
  have hUnmatched : m.unmatched.card ≤ s.q (6000 * (s.H - 1)) := by
    apply hRank
    intro x hx y hy hne
    have h := unmatched_dist_gt m hx hy hne
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub s.one_le_H, Nat.cast_one] using h
  have hEnough := second_threshold_pair_supply s m hH hHM hA hExcept hAvail hUnmatched
  obtain ⟨p⟩ := exists_pairAllocation m.pair_card m.pairwise_disjoint hEnough.le
  refine ⟨p.pair, p.pair_card, p.pair_disjoint, fun i => ?_, fun i x hx y hy hne => ?_⟩
  · exact Finset.disjoint_left.mpr fun x hx hf =>
      (Finset.mem_sdiff.mp (m.pairs_subset _ (p.pair_mem i) hx)).2 hf
  · have h := matching_pairs_fit d hSym p i hx hy hne
    exact second_threshold_radius_fit i.isLt (caseTwo_pair_scale s hH hHM)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub s.one_le_H, Nat.cast_one] using h)

private theorem exists_nat_spare (s : SeparationThresholds.Input) (t spent : ℕ)
    (hn : 0 ≤ s.A + (t : ℝ) + spent) : ∃ C : ℕ, (C : ℝ) = s.A + t + spent := by
  let a : ℤ := surplus s + (t : ℤ) + (spent : ℤ)
  have ha : (a : ℝ) = s.A + (t : ℝ) + spent := by
    simp [a, cast_surplus]
  have ha' : 0 ≤ a := by exact_mod_cast (ha.symm ▸ hn : (0 : ℝ) ≤ a)
  have hNat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha'
  exact ⟨a.toNat, (by exact_mod_cast hNat : (a.toNat : ℝ) = a).trans ha⟩

omit [Fintype I] [DecidableEq I] in
private theorem triple_pos_of_fit_at_zero_beta (s : SeparationThresholds.Input)
    (d : I → I → ℝ) (hSep : ∀ i j, i ≠ j → 2 * s.RStar < d i j)
    {P : ℝ} {compact : Bool} (g : Fin 3 ↪ I) (hfit : TripleFits s d P 0 compact g) :
    compact = true := by
  cases compact
  · have hShort := (show d (g 0) (g 1) ≤ 2 * s.RStar + 0 ∧ _ ∧ _ from hfit).1
    have h := hSep (g 0) (g 1) (fun h => (by decide : (0 : Fin 3) ≠ 1) (g.injective h))
    linarith only [h, hShort]
  · rfl

omit [Fintype I] in
private theorem assemble_first (s : SeparationThresholds.Input) (d d' : I → I → ℝ) (except : Finset I)
    (row : AllocationCase) (compact : Bool) (C B : ℕ)
    (hBM : B ≤ s.M) (hBH : B ≤ s.H)
    (ht : (parameters s row).t = 0)
    (hC : (C : ℝ) = (parameters s row).C)
    (hCcount : (C : ℝ) = s.A + B)
    (hValid : (parameters s row).Valid s.H)
    (hType : if compact then 0 < C ∧
      (parameters s row).beta + (2 / 5 : ℝ) * (parameters s row).P < 2 * (C : ℝ) + 1 + C / 2
      else (parameters s row).beta ≤ 2 * (C : ℝ) + 1)
    (stock : Fin (1000 * s.H + s.H) → Fin 3 ↪ I)
    (hStock : ∀ i j, i ≠ j → Disjoint (tripleSites (stock i)) (tripleSites (stock j)))
    (hStockAvoid : ∀ i, Disjoint (tripleSites (stock i)) except)
    (hStockFit : ∀ i, TripleFits s d' (parameters s row).P (parameters s row).beta compact (stock i))
    (hSpendFit : ∀ i : Fin B, ∀ x ∈ tripleSites (stock (Fin.castLE (by omega) i)),
      ∀ y ∈ tripleSites (stock (Fin.castLE (by omega) i)), x ≠ y →
        d x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) i.val)
    (pair : Fin s.M → Finset I) (hCard : ∀ i, (pair i).card = 2)
    (hPair : ∀ i j, i ≠ j → Disjoint (pair i) (pair j))
    (hPairAvoid : ∀ i, Disjoint (pair i) (except ∪ occupied (fun j => tripleSites (stock j))))
    (hPairFit : ∀ i, ∀ x ∈ pair i, ∀ y ∈ pair i, x ≠ y →
      d x y ≤ 2 * ((s.k : ℝ) - 1 / 2 - s.M + 1)) :
    Nonempty (Allocation s d d' except) := by
  let initial (i : Fin (s.M + 0)) : Finset I :=
    if h : i.val < B then tripleSites (stock ⟨i.val, by omega⟩)
      else pair ⟨i.val - B, by have := i.isLt; omega⟩
  let tailIndex (i : Fin (1000 * s.H)) : Fin (1000 * s.H + s.H) :=
    ⟨B + i.val, by have := i.isLt; omega⟩
  let retained (i : Fin (1000 * s.H)) := stock (tailIndex i)
  have hFirst (i : Fin (s.M + 0)) (hi : i.val < B) :
      initial i = tripleSites (stock ⟨i.val, by omega⟩) := dite_eq_left hi
  have hLater (i : Fin (s.M + 0)) (hi : ¬ i.val < B) :
      initial i = pair ⟨i.val - B, by have := i.isLt; omega⟩ := dite_eq_right hi
  have hPairsAway (i : Fin s.M) (j : Fin (1000 * s.H + s.H)) :
      Disjoint (pair i) (tripleSites (stock j)) :=
    (hPairAvoid i).mono_right (fun x hx => mem_union_right _ (mem_occupied.mpr ⟨j, hx⟩))
  refine ⟨{ row := row
            compact := compact
            t := 0
            C := C
            spentTriples := B
            spent_le := by simpa using hBM
            t_eq := by simpa using ht.symm
            C_eq := hC
            valid := hValid
            spare_eq := by simpa using hCcount
            type_slack := by simpa only [Nat.cast_zero, sub_zero] using hType
            initial := initial
            initial_card := ?_
            initial_disjoint := ?_
            initial_avoid := ?_
            initial_dist := ?_
            retained := retained
            retained_disjoint := ?_
            retained_avoid := fun i => hStockAvoid (tailIndex i)
            retained_initial := ?_
            retained_fit := fun i => hStockFit (tailIndex i) }⟩
  · intro i
    by_cases h : i.val < B
    · rw [hFirst i h, ite_eq_left h]
      simp [tripleSites]
    · rw [hLater i h, ite_eq_right h, hCard]
  · intro i j hij
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val < B <;> by_cases hj : j.val < B
    · rw [hFirst i hi, hFirst j hj]
      exact hStock _ _ (fun h => hn (congrArg (fun l : Fin (1000 * s.H + s.H) => l.val) h))
    · rw [hFirst i hi, hLater j hj]
      exact (hPairsAway _ _).symm
    · rw [hLater i hi, hFirst j hj]
      exact hPairsAway _ _
    · rw [hLater i hi, hLater j hj]
      apply hPair
      intro he
      have hh := congrArg (fun l : Fin s.M => l.val) he
      change i.val - B = j.val - B at hh
      exact hn (by omega)
  · intro i
    by_cases h : i.val < B
    · rw [hFirst i h]
      exact hStockAvoid _
    · rw [hLater i h]
      exact (hPairAvoid _).mono_right subset_union_left
  · intro i x hx y hy hne
    by_cases h : i.val < B
    · rw [hFirst i h] at hx hy
      exact hSpendFit ⟨i.val, h⟩ x hx y hy hne
    · rw [hLater i h] at hx hy
      exact first_threshold_radius_fit (by have := i.isLt; omega) (hPairFit _ x hx y hy hne)
  · intro i j hij
    apply hStock
    intro he
    exact hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  · intro i j
    by_cases h : i.val < B
    · rw [hFirst i h]
      apply hStock
      intro he
      have hh := congrArg Fin.val he
      change i.val = B + j.val at hh
      omega
    · rw [hLater i h]
      exact hPairsAway _ (tailIndex j)

omit [Fintype I] [DecidableEq I] in
private theorem compact_stock_original_bound (s : SeparationThresholds.Input) (d d' : I → I → ℝ)
    (hTransfer : ∀ i j, i ≠ j → d i j ≤ d' i j) {P beta : ℝ} (g : Fin 3 ↪ I)
    (hFit : TripleFits s d' P beta true g) {x y : I}
    (hx : x ∈ tripleSites g) (hy : y ∈ tripleSites g) (hne : x ≠ y) :
    d x y ≤ 2 * s.RStar + beta + (2 / 5 : ℝ) * P := by
  obtain ⟨i, rfl⟩ := mem_tripleSites.mp hx
  obtain ⟨j, rfl⟩ := mem_tripleSites.mp hy
  exact (hTransfer _ _ hne).trans (hFit i j (fun h => hne (congrArg g h)))

private theorem allocate_first_from_stock (s : SeparationThresholds.Input)
    (d d' : I → I → ℝ) (hSym : ∀ x y, d x y = d y x) (hRank : RankBound s d)
    (hCard : Fintype.card I = s.q (6000 * s.H)) (except : Finset I)
    (hExcept : except.card ≤ 100 * s.H)
    (row : AllocationCase) (compact : Bool) (C B : ℕ)
    (hBM : B ≤ s.M) (hBH : B ≤ s.H)
    (ht : (parameters s row).t = 0)
    (hC : (C : ℝ) = (parameters s row).C)
    (hCcount : (C : ℝ) = s.A + B)
    (hValid : (parameters s row).Valid s.H)
    (hType : if compact then 0 < C ∧
      (parameters s row).beta + (2 / 5 : ℝ) * (parameters s row).P < 2 * (C : ℝ) + 1 + C / 2
      else (parameters s row).beta ≤ 2 * (C : ℝ) + 1)
    (stock : Fin (1000 * s.H + s.H) → Fin 3 ↪ I)
    (hStock : ∀ i j, i ≠ j → Disjoint (tripleSites (stock i)) (tripleSites (stock j)))
    (hStockAvoid : ∀ i, Disjoint (tripleSites (stock i)) (except ∪ ∅))
    (hStockFit : ∀ i, TripleFits s d' (parameters s row).P (parameters s row).beta compact (stock i))
    (hSpendFit : ∀ i : Fin B, ∀ x ∈ tripleSites (stock (Fin.castLE (by omega) i)),
      ∀ y ∈ tripleSites (stock (Fin.castLE (by omega) i)), x ≠ y →
        d x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) i.val) :
    Nonempty (Allocation s d d' except) := by
  obtain ⟨pair, hpCard, hpDis, hpAvoid, hpFit⟩ := exists_first_pairs s d hSym hRank hCard except hExcept stock hStock
  exact assemble_first s d d' except row compact C B hBM hBH ht hC hCcount hValid hType
    stock hStock (fun i => by simpa only [union_empty] using hStockAvoid i) hStockFit hSpendFit
    pair hpCard hpDis hpAvoid hpFit

omit [Fintype I] in
private theorem assemble_second (s : SeparationThresholds.Input) (d d' : I → I → ℝ) (except : Finset I)
    (C : ℕ) (hC : (C : ℝ) = s.A + caseTwoB s)
    (hValid : (parameters s .caseTwoHighM).Valid s.H)
    (hType : 0 < C ∧ (2 / 5 : ℝ) * (s.A + caseTwoB s) < 2 * ((C : ℝ) - caseTwoB s) + 1 + C / 2)
    (pair : Fin (s.M + caseTwoB s) → Finset I)
    (hCard : ∀ i, (pair i).card = 2)
    (hPair : ∀ i j, i ≠ j → Disjoint (pair i) (pair j))
    (hPairAvoid : ∀ i, Disjoint (pair i) except)
    (hPairFit : ∀ i, ∀ x ∈ pair i, ∀ y ∈ pair i, x ≠ y →
      d x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) i.val)
    (stock : Fin (1000 * s.H + s.H) → Fin 3 ↪ I)
    (hStock : ∀ i j, i ≠ j → Disjoint (tripleSites (stock i)) (tripleSites (stock j)))
    (hStockAvoid : ∀ i, Disjoint (tripleSites (stock i)) (except ∪ occupied pair))
    (hStockFit : ∀ i, TripleFits s d' (s.A + caseTwoB s) 0 true (stock i)) :
    Nonempty (Allocation s d d' except) := by
  let first (i : Fin (1000 * s.H)) : Fin (1000 * s.H + s.H) := Fin.castAdd s.H i
  refine ⟨{ row := .caseTwoHighM
            compact := true
            t := caseTwoB s
            C := C
            spentTriples := 0
            spent_le := Nat.zero_le _
            t_eq := rfl
            C_eq := hC
            valid := hValid
            spare_eq := by simpa using hC
            type_slack := by simpa [parameters] using hType
            initial := pair
            initial_card := by simp [hCard]
            initial_disjoint := hPair
            initial_avoid := hPairAvoid
            initial_dist := hPairFit
            retained := fun i => stock (first i)
            retained_disjoint := fun _ _ h =>
              hStock _ _ (fun he => h (Fin.ext (congrArg (fun l : Fin (1000 * s.H + s.H) => l.val) he)))
            retained_avoid := fun i => (hStockAvoid (first i)).mono_right subset_union_left
            retained_initial := fun i j => (hStockAvoid (first j)).symm.mono_left ?_
            retained_fit := fun i => hStockFit (first i) }⟩
  exact fun x hx => mem_union_right _ (mem_occupied.mpr ⟨i, hx⟩)

/-- Allocate the initial groups in the five regular rows of §7.5. The regular
hypothesis leaves the zero-defect close-pair construction to its geometric
argument. In the high-(H) branch of Case 2, the second-threshold pair matching
is chosen before requesting triples and its sites are reserved from selection. -/
theorem exists_regular_allocation (s : SeparationThresholds.Input) (d d' : I → I → ℝ)
    (hSym : ∀ i j, d i j = d j i) (hRank : RankBound s d)
    (hCard : Fintype.card I = s.q (6000 * s.H))
    (hTransfer : ∀ i j, i ≠ j → d i j ≤ d' i j)
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < d' i j)
    {ell : ℝ} (hLength : ell ≤ (s.k : ℝ) ^ 2 + s.slack)
    (hPositive : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack)
    (except : Finset I) (hExcept : except.card ≤ 100 * s.H)
    (hExcept' : (except.card : ℝ) ≤ 3 + 38 * s.delta / s.k)
    (supply : TripleSupply s d' ell except)
    (hRegular : (s.H : ℝ) / 10000 ≤ s.A ∨ 1000 < s.H ∨ 0 < s.M) :
    Nonempty (Allocation s d d' except) := by
  have hLow := s.neg_inv_pow_six_H_le_A hPositive
  have hHOne : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  let R : ℝ := (s.k : ℝ) - 1 / 2
  have hR : s.RStar = R - s.M := rfl
  by_cases hOne : (s.H : ℝ) / 10000 ≤ s.A
  · have hA := one_le_A_of_caseOne s hOne
    obtain ⟨C, hC⟩ := exists_nat_spare s 0 0 (by simpa using hA.trans' zero_le_one)
    have hCA : (C : ℝ) = s.A := by simpa using hC
    have hCpos : 0 < C := by exact_mod_cast (show 0 < (C : ℝ) by linarith only [hCA, hA])
    let p := parameters s .caseOne
    have hValid : p.Valid s.H := caseOne_parameters_valid s hOne
    obtain ⟨hpLo, hpHi, hβLo, hβHi, _, _, _, _⟩ := (show p.Valid s.H from hValid)
    obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := supply p.P p.beta ∅ hpLo hpHi hβLo hβHi
      (by simp) (by rw [union_empty]; omega) (caseOne_length_bound s hOne hLength).le
    have hType : if compact then 0 < C ∧ p.beta + (2 / 5 : ℝ) * p.P < 2 * (C : ℝ) + 1 + C / 2
        else p.beta ≤ 2 * (C : ℝ) + 1 := by
      cases compact
      · simp [p, parameters, hCA]
        linarith only [hA]
      · refine ⟨hCpos, ?_⟩
        have h := TripleRadii.caseOne_compact_slack (show 0 < s.A by linarith only [hA])
        simpa [p, parameters, hCA, TripleRadii.compactL, TripleRadii.gamma] using h
    exact allocate_first_from_stock s d d' hSym hRank hCard except hExcept .caseOne compact C 0
      (Nat.zero_le _) (Nat.zero_le _) rfl hCA (by simpa using hCA) hValid hType
      stock hStock hAvoid hFit (fun i => Fin.elim0 i)
  have hA := lt_of_not_ge hOne
  by_cases hH : 1000 < s.H
  · let b := caseTwoB s
    let P := s.A + b
    have hpLower : (12 / 100 : ℝ) * s.H < P := caseTwo_P_lower s hH hLow
    have hpLo : 1 ≤ P := by
      have h := (show (1000 : ℝ) < s.H by exact_mod_cast hH)
      linarith only [h, hpLower]
    have hpHi : P ≤ 2 * (s.H : ℝ) := caseTwo_P_upper s hA
    have hLength' : ell - s.r * (s.RStar + 0 / 2) ≤ P * (s.k : ℝ) / 100 := by
      have h := caseTwo_delta_lt_selection s (P := P) hH hA rfl hLow hPositive
      have h' : ell - s.r * s.RStar ≤ s.delta := by
        unfold SeparationThresholds.Input.delta
        linarith only [hLength]
      linarith only [h, h']
    obtain ⟨C, hC⟩ := exists_nat_spare s 0 b (by simpa using hpLo.trans' zero_le_one)
    have hCP : (C : ℝ) = P := by simpa using hC
    have hCpos : 0 < C := by exact_mod_cast (show 0 < (C : ℝ) by linarith only [hCP, hpLo])
    have hStockNe : 0 < 1000 * s.H + s.H := by have := s.one_le_H; omega
    by_cases hHM : s.H < 2 * s.M
    · obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := supply P 0 ∅ hpLo hpHi le_rfl
        (by linarith only [hpLo]) (by simp) (by rw [union_empty]; omega) hLength'
      have hCompact := triple_pos_of_fit_at_zero_beta s d' hSep _ (hFit ⟨0, hStockNe⟩)
      subst compact
      have hBM : b ≤ s.M := caseTwoB_le_M_of_H_lt_two_M s hHM
      have hBH : b ≤ s.H := by have := eight_mul_caseTwoB_le s; omega
      have hValid : (parameters s .caseTwoLowM).Valid s.H := by
        simpa using caseTwo_parameters_valid s false hH hA hLow
      have hSlack := TripleRadii.caseTwo_compact_slack (t := 0)
        (show (0 : ℝ) ≤ s.H by positivity) hpLower (by linarith only [hpLo, hHOne])
      have hType : 0 < C ∧ (parameters s .caseTwoLowM).beta + (2 / 5 : ℝ) * (parameters s .caseTwoLowM).P <
          2 * (C : ℝ) + 1 + C / 2 := by
        refine ⟨hCpos, ?_⟩
        simpa [parameters, ← show P = s.A + caseTwoB s from rfl, hCP, TripleRadii.compactL,
          TripleRadii.gamma] using hSlack
      refine allocate_first_from_stock s d d' hSym hRank hCard except hExcept .caseTwoLowM true C b
        hBM hBH rfl hCP hCP hValid hType stock hStock hAvoid hFit ?_
      intro i x hx y hy hne
      have hD := compact_stock_original_bound s d d' hTransfer _
        (hFit (Fin.castLE (by omega) i)) hx hy hne
      have hFitRadius := caseTwo_compactTriple_radius_fit s (P := P) rfl hHM hA
      rw [Nat.cast_sub hBM] at hFitRadius
      have hi : ((i.val : ℝ) + 1) ≤ b := by exact_mod_cast i.isLt
      unfold largestRadius
      dsimp only [R] at hR
      linarith only [hR, hD, hFitRadius, hi]
    · have hHM := le_of_not_gt hHM
      have hD := caseTwo_excluded_upper s hH hA hExcept' hPositive
      obtain ⟨pair, hpCard, hpDis, hpAvoid, hpFit⟩ := exists_second_pairs s d hSym hRank hCard except hH hHM hA hD
      have hBlocked : (occupied pair).card ≤ 2 * s.H := by
        rw [occupied_card pair hpDis hpCard, mul_comm]
        exact caseTwo_reserved_indices s hHM
      have hDsmall : except.card ≤ s.H := by
        exact_mod_cast (show (except.card : ℝ) ≤ s.H by linarith only [hD, hHOne])
      have hAvoidCard : (except ∪ occupied pair).card ≤ 101 * s.H := by
        have h := Finset.card_union_le except (occupied pair)
        omega
      obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := supply P 0 (occupied pair) hpLo hpHi le_rfl
        (by linarith only [hpLo]) hBlocked hAvoidCard hLength'
      have hCompact := triple_pos_of_fit_at_zero_beta s d' hSep _ (hFit ⟨0, hStockNe⟩)
      subst compact
      have hValid : (parameters s .caseTwoHighM).Valid s.H := by
        simpa using caseTwo_parameters_valid s true hH hA hLow
      have hMargin : -(1 / 1000000 : ℝ) * s.H ≤ P - b := by
        dsimp only [P]
        norm_num only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] at hLow
        linarith only [hLow]
      have hSlack := TripleRadii.caseTwo_compact_slack (t := (b : ℝ))
        (show (0 : ℝ) ≤ s.H by positivity) hpLower hMargin
      have hType : 0 < C ∧ (2 / 5 : ℝ) * (s.A + caseTwoB s) < 2 * ((C : ℝ) - caseTwoB s) + 1 + C / 2 := by
        refine ⟨hCpos, ?_⟩
        simpa [← show P = s.A + caseTwoB s from rfl, hCP, TripleRadii.compactL, TripleRadii.gamma] using hSlack
      exact assemble_second s d d' except C hCP hValid hType pair hpCard hpDis hpAvoid hpFit stock hStock hAvoid hFit
  · have hM : 0 < s.M := hRegular.resolve_left hOne |>.resolve_left hH
    have hAZero := caseThree_A_eq_zero s (le_of_not_gt hH) hLow hA
    have hLen : ell - s.r * (s.RStar + 1 / 2) ≤ (s.k : ℝ) / 100 :=
      (caseThree_length_bound s (le_of_not_gt hH) hAZero hLength).le
    obtain ⟨compact, stock, hStock, hAvoid, hFit⟩ := supply 1 1 ∅ le_rfl (by linarith only [hHOne])
      zero_le_one (by norm_num) (by simp) (by rw [union_empty]; omega) (by simpa using hLen)
    cases compact
    · have hValid := caseThree_parameters_valid s .caseThreePairs (Or.inl rfl)
      exact allocate_first_from_stock s d d' hSym hRank hCard except hExcept .caseThreePairs false 0 0
        (Nat.zero_le _) (Nat.zero_le _) rfl (by simp [parameters]) (by simp [hAZero]) hValid (by norm_num [parameters])
        stock hStock hAvoid hFit (fun i => Fin.elim0 i)
    · have hValid := caseThree_parameters_valid s .caseThreeCompactTriples (Or.inr (Or.inl rfl))
      have hType : 0 < (1 : ℕ) ∧ (parameters s .caseThreeCompactTriples).beta +
          (2 / 5 : ℝ) * (parameters s .caseThreeCompactTriples).P < 2 * (1 : ℝ) + 1 + 1 / 2 :=
        ⟨by decide, by norm_num [parameters]⟩
      refine allocate_first_from_stock s d d' hSym hRank hCard except hExcept .caseThreeCompactTriples true 1 1
        hM s.one_le_H rfl (by simp [parameters]) (by simp [hAZero]) hValid
        (by simpa using hType) stock hStock hAvoid hFit ?_
      intro i x hx y hy hne
      have hD := compact_stock_original_bound s d d' hTransfer _
        (hFit (Fin.castLE (by have := s.one_le_H; omega) i)) hx hy hne
      have hi : i.val = 0 := by omega
      have hRadius := caseThree_compactTriple_radius_fit s hR hM
      simp only [largestRadius, hi, Nat.cast_zero, sub_zero]
      dsimp only [R] at hRadius
      linarith only [hD, hRadius]

namespace Allocation

variable {s : SeparationThresholds.Input} {d d' : I → I → ℝ} {except : Finset I}
variable (allocation : Allocation s d d' except)

omit [Fintype I] in
/-- The initial groups contain two sites per initial label and one extra
site for each triple spent in the initial allocation. -/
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

/-- In the final cover the unused stock has exactly one regular label per
remaining site after reserving the spare labels. -/
theorem remaining_label_accounting (hCard : Fintype.card I = s.q (6000 * s.H)) :
    Fintype.card I + (s.M + allocation.t) + allocation.C =
      s.k + (occupied allocation.initial).card := by
  rw [allocation.initial_sites_card, hCard]
  have h := allocation.spare_eq
  unfold SeparationThresholds.Input.A SeparationThresholds.Input.r at h
  have hCalc : (s.q (6000 * s.H) : ℝ) + (s.M + allocation.t : ℕ) + allocation.C =
      (s.k : ℝ) + (2 * (s.M + allocation.t) + allocation.spentTriples : ℕ) := by
    push_cast
    linarith only [h]
  exact_mod_cast hCalc

omit [Fintype I] [DecidableEq I] in
theorem t_le_H : allocation.t ≤ s.H := by
  have h := allocation.valid.2.2.2.2.2.2.2
  rw [← allocation.t_eq] at h
  exact_mod_cast h

omit [Fintype I] [DecidableEq I] in
theorem C_le_two_H : allocation.C ≤ 2 * s.H := by
  have h := allocation.valid.2.2.2.2.2.1
  rw [← allocation.C_eq] at h
  exact_mod_cast h

end Allocation

section GeometricSupply

open Set Metric MeasureTheory BGW.ContinuumTrees
open TripleSelectionGeometry

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [Fintype I] [DecidableEq I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem index_selected_triple (s : SeparationThresholds.Input) (mark : I → X)
    {P beta : ℝ} (compact : Bool) (g : Finset I) (hCard : g.card = 3)
    (hFit : if compact then CompactGroup mark (s.RStar + beta / 2) P g
      else PairGroup mark s.RStar (s.RStar + beta / 2) P g) :
    ∃ e : Fin 3 ↪ I, tripleSites e = g ∧ TripleFits s (fun i j => dist (mark i) (mark j)) P beta compact e := by
  cases compact
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hClose, hzx, hzy⟩ := hFit
    let f : Fin 3 → I := ![x, y, z]
    have hInjective : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
    let e : Fin 3 ↪ I := ⟨f, hInjective⟩
    have heq : tripleSites e = g := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨i, rfl⟩ := mem_tripleSites.mp hw
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
      · simp [tripleSites, hCard]
    refine ⟨e, heq, ?_⟩
    change dist (mark x) (mark y) ≤ 2 * s.RStar + beta ∧
      dist (mark x) (mark z) ≤ 2 * s.RStar + 100 * P ∧ dist (mark y) (mark z) ≤ 2 * s.RStar + 100 * P
    exact ⟨by linarith only [hClose], (dist_comm _ _).trans_le hzx, (dist_comm _ _).trans_le hzy⟩
  · let e₀ : Fin 3 ≃ g := (finCongr hCard.symm).trans g.equivFin.symm
    let e : Fin 3 ↪ I := e₀.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have heq : tripleSites e = g := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, rfl⟩ := mem_tripleSites.mp hx
        exact (e₀ i).property
      · simp [tripleSites, hCard]
    refine ⟨e, heq, fun i j hne => ?_⟩
    have h := hFit (e₀ i).property (e₀ j).property (fun h => hne (e.injective h))
    change dist (mark (e i)) (mark (e j)) ≤ 2 * (s.RStar + beta / 2) + 2 * (P / 5) at h
    change dist (mark (e i)) (mark (e j)) ≤ 2 * s.RStar + beta + (2 / 5 : ℝ) * P
    linarith only [h]

/-- Convert the selected metric-tree triples of §7.4 to the indexed input
of §7.5, retaining the close pair at positions zero and one. -/
theorem tripleSupply_of_metric_selection (s : SeparationThresholds.Input)
    (tree : TreeMetric X) (mark : I → X)
    (hCard : Fintype.card I = s.q (6000 * s.H))
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < dist (mark i) (mark j))
    (except : Finset I) :
    TripleSupply s (fun i j => dist (mark i) (mark j))
      (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal except := by
  intro P beta blocked hP₀ hPHi hβ₀ hβHi _ hExcluded hLength
  let ρ := s.RStar + beta / 2
  have hP : 0 < P := by linarith only [hP₀]
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; linarith only [s.RStar_pos, hβ₀]
  have hρR : ρ ≤ s.RStar + 3 * P / 2 := by dsimp only [ρ]; linarith only [hβHi]
  have hScale : (10 ^ 30 : ℝ) * s.H ≤ s.k := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 30)).mp s.H_le_k_real
    simpa only [mul_comm] using h
  have hH₁ : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hk : (100 : ℝ) ≤ s.k := by linarith only [hScale, hH₁]
  have hRρ : ρ < 2 * s.RStar := by
    linarith only [hρR, hPHi, hScale, hH₁, s.half_k_le_RStar]
  have h7P : 7 * P ≤ s.RStar := by
    linarith only [hPHi, hScale, hH₁, s.half_k_le_RStar]
  have hcardR : s.r = (Fintype.card I : ℝ) := by
    simp only [SeparationThresholds.Input.r, hCard]
  have hCardLow : (s.k : ℝ) - s.H ≤ (Fintype.card I : ℝ) :=
    s.q_H_spec_real.trans_eq hcardR
  have hLength' : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (Fintype.card I : ℝ) * ρ ≤
      P * s.k / 100 := by rwa [← hcardR]
  obtain ⟨selected, hSelected, hDistinct, hSelectedCard, hType⟩ :=
    ManyTripleSelection.exists_disjoint_homogeneous_triples tree mark rfl hP hρ hρR hRρ h7P hk
      s.H_le_k_real hCardLow (fun {i j} h => hSep i j h) hLength' (except ∪ blocked) hExcluded
  let index : Fin (1000 * s.H + s.H) ≃ selected :=
    (finCongr hSelectedCard.symm).trans selected.equivFin.symm
  have hEach (compact : Bool)
      (h : ∀ g ∈ selected, if compact then CompactGroup mark ρ P g else PairGroup mark s.RStar ρ P g) :
      ∃ (triple : Fin (1000 * s.H + s.H) → Fin 3 ↪ I),
        (∀ i j, i ≠ j → Disjoint (tripleSites (triple i)) (tripleSites (triple j))) ∧
        (∀ i, Disjoint (tripleSites (triple i)) (except ∪ blocked)) ∧
        ∀ i, TripleFits s (fun i j => dist (mark i) (mark j)) P beta compact (triple i) := by
    have indexed (i : Fin (1000 * s.H + s.H)) :
        ∃ e : Fin 3 ↪ I, tripleSites e = (index i).val ∧
          TripleFits s (fun i j => dist (mark i) (mark j)) P beta compact e :=
      index_selected_triple s mark compact (index i).val
        (mem_powersetCard.mp (hSelected (index i).property)).2 (h _ (index i).property)
    choose triple hEq hFit using indexed
    refine ⟨triple, fun i j hij => ?_, fun i => ?_, hFit⟩
    · rw [hEq, hEq]
      exact hDistinct (index i).property (index j).property
        (fun h => hij (index.injective (Subtype.ext h)))
    · rw [hEq]
      refine Finset.disjoint_left.mpr fun x hx hxe => ?_
      have h := (mem_powersetCard.mp (hSelected (index i).property)).1 hx
      exact (mem_sdiff.mp h).2 hxe
  rcases hType with h | h
  · exact ⟨false, hEach false (fun _ hg => h _ hg)⟩
  · exact ⟨true, hEach true (fun _ hg => h _ hg)⟩

omit [Fintype I] [DecidableEq I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The finite net's exact packing counts bound every separated subset of
the original indexed marks. -/
theorem rankBound_of_packing_count (s : SeparationThresholds.Input)
    (net : Finset X) (mark : I ↪ X) (hMark : ∀ i, mark i ∈ net)
    (hCount : ∀ j : ℕ, s.q j = packingCount net ((s.k : ℝ) - 1 / 2 - j)) :
    RankBound s (fun i j => dist (mark i) (mark j)) := by
  intro j W hSep
  let r : ℝ := (s.k : ℝ) - 1 / 2 - j
  let A := W.map mark
  have hSub : A ⊆ net := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hMark i
  have hAsep : (A : Set X).Pairwise fun x y => 2 * r < dist x y := by
    intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hSep i hi l hl (fun he => hne (congrArg mark he))
  obtain ⟨P, hP, hPCard⟩ := exists_maximumPacking net r
  have h := hP.2.2 A hSub hAsep
  rw [hCount j, ← hPCard]
  simpa only [A, Finset.card_map] using h

omit [MeasurableSpace X] [BorelSpace X] in
/-- The original portions selected by a regular initial group fit the
exact assigned radius. This is the diameter bound for its demand set. -/
theorem Allocation.initial_private_diameter [Nonempty I] (s : SeparationThresholds.Input)
    (tree : TreeMetric X) (tip w : I → X) (d : CappedTerminalSites tip s.RStar)
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < dist (tip i) (tip j))
    {T : Set X} (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hHeight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    {dd : I → I → ℝ} {except : Finset I}
    (a : Allocation s (fun i j => dist (w i) (w j)) dd except)
    {slack : ℝ} (hSlack : (s.H : ℝ) ≤ slack)
    (hWithin : ∀ i ∉ except, ∀ x ∈ d.privateTree tree T i, ∀ y ∈ d.privateTree tree T i,
      dist x y ≤ 2 * (s.RStar - slack))
    (j : Fin (s.M + a.t)) :
    let P := ⋃ i : ↥(a.initial j), d.privateTree tree T i
    ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) j.val := by
  have hJ : (j.val : ℝ) ≤ (s.M : ℝ) + a.t := by
    have h := j.isLt.le
    exact_mod_cast h
  have hT : (a.t : ℝ) ≤ s.H := by exact_mod_cast a.t_le_H
  have hFits : 2 * (s.RStar - slack) ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) j.val := by
    unfold largestRadius SeparationThresholds.Input.RStar
    linarith only [hJ, hT, hSlack]
  apply d.pairwise_dist_le_group_original_private tree hSep (a.initial j) w hw hHeight
  · intro i hi x hx y hy
    exact (hWithin i (fun he => Finset.disjoint_left.mp (a.initial_avoid j) hi he) x hx y hy).trans hFits
  · exact a.initial_dist j

end GeometricSupply

omit [Fintype I] in
/-- The (M=A=0) close pair already chosen by the geometric reassignment
uses the one initial label. Its two sites and the representative indices
are excluded before selecting the retained triples. -/
theorem exists_zero_defect_close_pair_allocation (s : SeparationThresholds.Input)
    (d d' : I → I → ℝ) (hSym : ∀ i j, d i j = d j i)
    (hM : s.M = 0) (hA : s.A = 0) (hH : s.H ≤ 1000)
    {ell : ℝ} (hLength : ell ≤ (s.k : ℝ)^2 + s.slack)
    (except : Finset I) (hExcept : except.card < 10)
    (supply : TripleSupply s d' ell except)
    {i j : I} (hij : i ≠ j) (hAvoid : Disjoint ({i, j} : Finset I) except)
    (hClose : d i j ≤ 2 * ((s.k : ℝ) - 1 / 2)) :
    ∃ a : Allocation s d d' except,
      a.row = .caseThreeMZero ∧ a.t = 1 ∧ a.C = 1 ∧ ∀ l, a.initial l = {i, j} := by
  let pair : Finset I := {i, j}
  have hPairCard : pair.card = 2 := card_pair hij
  have hPairBound : pair.card ≤ 2 * s.H := by rw [hPairCard]; have := s.one_le_H; omega
  have hUnionBound : (except ∪ pair).card ≤ 101 * s.H := by
    have h := Finset.card_union_le except pair
    have := s.one_le_H
    omega
  have hHOne : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hLen : ell - s.r * (s.RStar + 1 / 2) ≤ (s.k : ℝ) / 100 :=
    (caseThree_length_bound s hH hA hLength).le
  obtain ⟨compact, stock, hStock, hStockAvoid, hStockFit⟩ :=
    supply 1 1 pair le_rfl (by linarith only [hHOne]) zero_le_one (by norm_num)
      hPairBound hUnionBound (by simpa using hLen)
  let index (j : Fin (1000 * s.H)) : Fin (1000 * s.H + s.H) := Fin.castAdd s.H j
  have hWidth (l : Fin (s.M + 1)) (x : I) (hx : x ∈ pair) (y : I) (hy : y ∈ pair)
      (hne : x ≠ y) : d x y ≤ 2 * largestRadius ((s.k : ℝ) - 1 / 2) l.val := by
    have hl : l.val = 0 := by have := l.isLt; omega
    simp only [largestRadius, hl, Nat.cast_zero, sub_zero]
    have hx' : x = i ∨ x = j := by simpa [pair] using hx
    have hy' : y = i ∨ y = j := by simpa [pair] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hne rfl).elim
    · exact hClose
    · rw [hSym]; exact hClose
    · exact (hne rfl).elim
  let a : Allocation s d d' except :=
    { row := .caseThreeMZero
      compact := compact
      t := 1
      C := 1
      spentTriples := 0
      spent_le := Nat.zero_le _
      t_eq := by norm_num [parameters]
      C_eq := by norm_num [parameters]
      valid := caseThree_parameters_valid s .caseThreeMZero (Or.inr (Or.inr rfl))
      spare_eq := by norm_num [hA]
      type_slack := by cases compact <;> norm_num [parameters]
      initial := fun _ => pair
      initial_card := by simp [hPairCard]
      initial_disjoint := fun l m h => (h (Fin.ext (by have := l.isLt; have := m.isLt; omega))).elim
      initial_avoid := fun _ => hAvoid
      initial_dist := hWidth
      retained := fun j => stock (index j)
      retained_disjoint := fun l m h => hStock _ _ (fun he =>
        h (Fin.ext (congrArg (fun z : Fin (1000 * s.H + s.H) => z.val) he)))
      retained_avoid := fun j => (hStockAvoid (index j)).mono_right subset_union_left
      retained_initial := fun _ j => ((hStockAvoid (index j)).mono_right subset_union_right).symm
      retained_fit := fun j => hStockFit (index j) }
  exact ⟨a, rfl, rfl, rfl, fun _ => rfl⟩

end InitialGroupAllocation
end Burning

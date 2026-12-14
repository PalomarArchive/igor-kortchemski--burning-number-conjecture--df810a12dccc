module

public import Burning.FewComponent

public section

namespace Burning

open Finset Set MeasureTheory BGW.ContinuumTrees SweepOverlap SweepLabels

variable {X J : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The allocated sweeps on a finite subfamily and their global label budget. -/
structure FewSweepFamily (S : J → Set X) (k : ℕ) (D : J → ℝ) (I : Finset J) where
  sweep : ∀ i : I, FewFinalSweep (S i) k
  high : Finset ℕ
  low : Finset ℕ
  high_subset : high ⊆ highLabels k
  low_subset : low ⊆ lowLabels k
  used_subset : ∀ i, (sweep i).used ⊆ high ∪ low
  disjoint : Pairwise fun i j => Disjoint (sweep i).used (sweep j).used
  high_budget : (∑ j ∈ high, oddWidth j) ≤ 2 * (∑ i ∈ I, D i) / 3 +
    5 * (k : ℝ) * I.card + 2 * ((k : ℝ) / 256) * high.card
  low_budget : low.card ≤ 10 * I.card

variable [CompactSpace X] [Fintype J]

/-- Process the components one at a time. At each step the entire stock still
meets the lower bound on candidates from §5.4. -/
theorem exists_few_sweep_family {k N n : ℕ} (h : TreeMetric X) (hk : 10^9 ≤ k)
    (hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ)) (hcard : Fintype.card J ≤ N)
    (sample : Fin (n + 1) → X) (S : J → Set X) (hS : ∀ i, S i ⊆ span sample)
    (D : ∀ i, FewFinalDiameter (S i) k)
    (hlen : ∑ i, (D i).diameter ≤ (k : ℝ)^2) :
    Nonempty (FewSweepFamily S k (fun i => (D i).diameter) Finset.univ) := by
  classical
  let r : ℝ := k
  let H : ℝ := r / 256
  have hkR : (10 : ℝ)^9 ≤ r := by dsimp [r]; exact_mod_cast hk
  have hk0 : 0 ≤ r := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := by unfold H; positivity
  have hstock_disj : Disjoint (highLabels k) (lowLabels k) := Finset.disjoint_left.mpr fun j hh hl => by
    have hb := (mem_highLabels.mp hh).1
    have hj : k ≤ 2 * j + 1 := by omega
    have hc : r ≤ oddWidth j := by unfold oddWidth r; exact_mod_cast hj
    have hl := (mem_lowLabels.mp hl).2.2
    norm_num at hkR
    linarith
  have hhigh_card (s : Finset ℕ) (hs : s ⊆ highLabels k) : (s.card : ℝ) ≤ r := by
    have hs' : s ⊆ Finset.range k := fun j hj => Finset.mem_range.mpr (mem_highLabels.mp (hs hj)).2
    have hc := Finset.card_le_card hs'
    rw [Finset.card_range] at hc
    dsimp [r]
    exact_mod_cast hc
  have hdiam_nonneg (i : J) : 0 ≤ (D i).diameter := (D i).budget.diameter_nonneg
  have main (I : Finset J) : Nonempty (FewSweepFamily S k (fun i => (D i).diameter) I) := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨⟨fun i => (Finset.notMem_empty _ i.property).elim, ∅, ∅, Finset.empty_subset _,
        Finset.empty_subset _, fun i => (Finset.notMem_empty _ i.property).elim,
        fun i => (Finset.notMem_empty _ i.property).elim, by simp, by simp⟩⟩
    | @insert i I hi hI =>
      obtain ⟨P⟩ := hI
      have hnextCard : (insert i I).card ≤ N := by
        have hh := Finset.card_le_card (Finset.subset_univ (insert i I))
        rw [Finset.card_univ] at hh
        exact hh.trans hcard
      have hnextCard' : (I.card : ℝ) + 1 ≤ N := by
        rw [Finset.card_insert_of_notMem hi] at hnextCard
        exact_mod_cast hnextCard
      have hnextLen : (∑ j ∈ I, (D j).diameter) + (D i).diameter ≤ r^2 := by
        have hh := (Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j => (D j).diameter) (Finset.subset_univ (insert i I))
          (fun j _ _ => hdiam_nonneg j)).trans hlen
        rw [Finset.sum_insert hi] at hh
        linarith
      let old := P.high ∪ P.low
      have hcutHigh (t : Finset ℕ) :
          highLabels k \ (old ∪ t) = highLabels k \ (P.high ∪ t) := by
        ext j
        have hno : j ∈ highLabels k → j ∉ P.low := fun hh hl =>
          Finset.disjoint_left.mp hstock_disj hh (P.low_subset hl)
        simp only [old, Finset.mem_sdiff, Finset.mem_union, not_or]
        exact ⟨fun ⟨hj, ⟨hp, _⟩, ht⟩ => ⟨hj, hp, ht⟩,
          fun ⟨hj, hp, ht⟩ => ⟨hj, ⟨hp, hno hj⟩, ht⟩⟩
      have hcutLow (t : Finset ℕ) : lowLabels k \ (old ∪ t) = lowLabels k \ (P.low ∪ t) := by
        ext j
        have hno : j ∈ lowLabels k → j ∉ P.high := fun hl hh =>
          Finset.disjoint_left.mp hstock_disj (P.high_subset hh) hl
        simp only [old, Finset.mem_sdiff, Finset.mem_union, not_or]
        exact ⟨fun ⟨hj, ⟨_, hp⟩, ht⟩ => ⟨hj, hp, ht⟩,
          fun ⟨hj, hp, ht⟩ => ⟨hj, ⟨hno hj, hp⟩, ht⟩⟩
      have hnewHigh (t : Finset ℕ) (ht : t ⊆ highLabels k \ old) :
          P.high ∪ t ⊆ highLabels k := Finset.union_subset P.high_subset
        (fun _ hj => (Finset.mem_sdiff.mp (ht hj)).1)
      have hdisHigh (t : Finset ℕ) (ht : t ⊆ highLabels k \ old) : Disjoint P.high t :=
        Finset.disjoint_left.mpr fun j hj hj' => (Finset.mem_sdiff.mp (ht hj')).2
          (Finset.mem_union_left P.low hj)
      have hhighInsert (t : Finset ℕ) (ht : t ⊆ highLabels k \ old)
          (hcost : ∑ j ∈ t, oddWidth j ≤ 2 * (D i).diameter / 3 + 5 * r + 2 * H * t.card) :
          ∑ j ∈ P.high ∪ t, oddWidth j ≤ 2 * (∑ j ∈ insert i I, (D j).diameter) / 3 +
            5 * r * (insert i I).card + 2 * H * (P.high ∪ t).card := by
        rw [Finset.sum_union (hdisHigh t ht), Finset.card_union_of_disjoint (hdisHigh t ht),
          Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_add]
        have hp := P.high_budget
        change ∑ j ∈ P.high, oddWidth j ≤ 2 * (∑ i ∈ I, (D i).diameter) / 3 +
          5 * r * I.card + 2 * H * P.high.card at hp
        linarith
      have highAvail (t : Finset ℕ) (ht : t ⊆ highLabels k \ old)
          (hcost : ∑ j ∈ t, oddWidth j ≤ 2 * (D i).diameter / 3 + 5 * r + 2 * H * t.card) :
          r / 30 ≤ (highLabels k \ (old ∪ t)).card := by
        rw [hcutHigh t]
        apply (high_available_count (P.high ∪ t) hk hN (H := H) rfl (hnewHigh t ht) ?_).le
        apply (hhighInsert t ht hcost).trans
        apply add_le_add
        · apply add_le_add
          · have hh := hnextLen
            rw [Finset.sum_insert hi]
            linarith
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] using hnextCard'
        · exact mul_le_mul_of_nonneg_left (hhigh_card _ (hnewHigh t ht)) (by positivity)
      have hlowInsert (t : Finset ℕ) (ht : t.card ≤ 10) : (P.low ∪ t).card ≤ 10 * (insert i I).card := by
        have hc := Finset.card_union_le P.low t
        rw [Finset.card_insert_of_notMem hi]
        have hp := P.low_budget
        omega
      have lowAvail (t : Finset ℕ) (_ : t ⊆ lowLabels k \ old) (ht : t.card ≤ 10) :
          r / 30 ≤ (lowLabels k \ (old ∪ t)).card := by
        rw [hcutLow t]
        exact (low_available_count (P.low ∪ t) hk hN ((hlowInsert t ht).trans
          (Nat.mul_le_mul_left 10 hnextCard))).le
      obtain ⟨C, high, low, hC, hhigh, hlow, hhighCost, hlowCount⟩ := exists_component_sweep h
        sample (hS i) (D i).budget old rfl hkR rfl highAvail lowAvail
      let sweep (j : ↥(insert i I)) : FewFinalSweep (S j) k :=
        if hj : (j : J) = i then hj.symm ▸ C else
          P.sweep ⟨j, (Finset.mem_insert.mp j.property).resolve_left hj⟩
      have sold (j : ↥(insert i I)) (hj : (j : J) ≠ i) :
          (sweep j).used = (P.sweep ⟨j, (Finset.mem_insert.mp j.property).resolve_left hj⟩).used := by
        simp [sweep, hj]
      have snew (j : ↥(insert i I)) (hj : (j : J) = i) : (sweep j).used = C.used := by
        rcases j with ⟨j, hj'⟩
        change j = i at hj
        subst j
        simp [sweep]
      have hdis : Disjoint old C.used := by
        rw [hC]
        exact Finset.disjoint_union_right.mpr ⟨
          Finset.disjoint_left.mpr fun _ hj h => (Finset.mem_sdiff.mp (hhigh h)).2 hj,
          Finset.disjoint_left.mpr fun _ hj h => (Finset.mem_sdiff.mp (hlow h)).2 hj⟩
      refine ⟨⟨sweep, P.high ∪ high, P.low ∪ low, hnewHigh _ hhigh,
        Finset.union_subset P.low_subset (fun j hj => (Finset.mem_sdiff.mp (hlow hj)).1), ?_, ?_,
        hhighInsert _ hhigh hhighCost, hlowInsert _ hlowCount⟩⟩
      · intro j a ha
        by_cases hj : (j : J) = i
        · rw [snew j hj, hC] at ha
          rcases Finset.mem_union.mp ha with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
        · rw [sold j hj] at ha
          rcases Finset.mem_union.mp (P.used_subset _ ha) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      · intro j l hne
        by_cases hj : (j : J) = i <;> by_cases hl : (l : J) = i
        · exact False.elim (hne (Subtype.ext (hj.trans hl.symm)))
        · rw [snew j hj, sold l hl]
          exact hdis.symm.mono_right (P.used_subset _)
        · rw [sold j hj, snew l hl]
          exact hdis.mono_left (P.used_subset _)
        · rw [sold j hj, sold l hl]
          apply P.disjoint
          intro he
          apply hne
          exact Subtype.ext (congrArg (fun x : ↥I => (x : J)) he)
  exact main Finset.univ

end Burning

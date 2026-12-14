/-
Finite matching and numerical allocation of the largest labels in §7.5.

The geometric input is abstracted by a binary `close` relation on a finite set
of sites.  A maximal matching leaves a strictly separated unmatched set.  The
remaining declarations specialize its cardinality identity to the two packing
thresholds and assign the largest labels to disjoint pairs.
-/
module

public import Burning.SeparationThresholds
public import Burning.TripleSelection
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public meta import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

public section

namespace Burning
namespace LargeLabelGroups

open Finset
open scoped BigOperators

variable {α : Type*}

/-- The two-element subsets of `sites` on which `close` holds. -/
noncomputable def closePairs [DecidableEq α] (sites : Finset α) (close : α → α → Prop) :
    Finset (Finset α) := by
  classical
  exact sites.powersetCard 2 |>.filter fun p => ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ close x y

variable {sites : Finset α} {close : α → α → Prop}

lemma mem_closePairs [DecidableEq α] {p : Finset α} (hp : p ∈ closePairs sites close) :
    p ⊆ sites ∧ p.card = 2 ∧ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ close x y := by
  classical
  change p ∈ (sites.powersetCard 2).filter _ at hp
  have h := mem_filter.mp hp
  exact ⟨(mem_powersetCard.mp h.1).1, (mem_powersetCard.mp h.1).2, h.2⟩

lemma pair_mem_closePairs [DecidableEq α] {x y : α}
    (hx : x ∈ sites) (hy : y ∈ sites) (hne : x ≠ y) (hxy : close x y) :
    {x, y} ∈ closePairs sites close := by
  classical
  change {x, y} ∈ (sites.powersetCard 2).filter _
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, x, mem_insert_self _ _, y, ?_, hne, hxy⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · simp

/-- A maximal disjoint close-pair matching on a finite set of sites. -/
structure MaximalPairMatching [DecidableEq α] (sites : Finset α) (close : α → α → Prop) where
  pairs : Finset (Finset α)
  pairs_subset : ∀ p ∈ pairs, p ⊆ sites
  pair_card : ∀ p ∈ pairs, p.card = 2
  pair_close : ∀ p ∈ pairs, ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ close x y
  pairwise_disjoint : (pairs : Set (Finset α)).PairwiseDisjoint id
  maximal : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → close x y →
    ¬Disjoint {x, y} (pairs.biUnion id)

namespace MaximalPairMatching

variable [DecidableEq α] (m : MaximalPairMatching sites close)

/-- Sites used by the matching. -/
def matched : Finset α := m.pairs.biUnion id

/-- Sites left over by the matching. -/
def unmatched : Finset α := sites \ m.matched

lemma matched_subset : m.matched ⊆ sites := by
  intro x hx
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
  exact m.pairs_subset p hp hxp

@[simp] lemma matched_card : m.matched.card = 2 * m.pairs.card := by
  rw [matched, card_biUnion m.pairwise_disjoint]
  calc
    ∑ p ∈ m.pairs, p.card = ∑ _p ∈ m.pairs, 2 := by
      exact sum_congr rfl fun p hp => m.pair_card p hp
    _ = 2 * m.pairs.card := by simp [mul_comm]

/-- The matched/unmatched cardinality identity for two-element groups. -/
lemma site_card_eq : sites.card = 2 * m.pairs.card + m.unmatched.card := by
  have hcard := card_sdiff_add_card_eq_card m.matched_subset
  rw [matched_card] at hcard
  dsimp only [unmatched]
  omega

/-- Any two distinct unmatched sites are not close. -/
theorem unmatched_separated {x y : α}
    (hx : x ∈ m.unmatched) (hy : y ∈ m.unmatched) (hne : x ≠ y) : ¬close x y := by
  intro hxy
  have hx' := mem_sdiff.mp hx
  have hy' := mem_sdiff.mp hy
  apply m.maximal x hx'.1 y hy'.1 hne hxy
  apply disjoint_left.mpr
  intro z hz hzmatched
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx'.2 (show z ∈ m.matched from hzmatched)
  · exact hy'.2 (show z ∈ m.matched from hzmatched)

end MaximalPairMatching

/-- A maximum-cardinality disjoint subfamily of two-element candidates. -/
theorem exists_maximal_disjoint_pairs [DecidableEq α] (candidates : Finset (Finset α))
    (hpairs : ∀ p ∈ candidates, p.card = 2) :
    ∃ selected : Finset (Finset α),
      selected ⊆ candidates ∧
      (selected : Set (Finset α)).PairwiseDisjoint id ∧
      (selected.biUnion id).card = 2 * selected.card ∧
      ∀ p ∈ candidates, ¬Disjoint p (selected.biUnion id) := by
  classical
  let admissible : Finset (Finset (Finset α)) :=
    candidates.powerset.filter fun s => (s : Set (Finset α)).PairwiseDisjoint id
  have empty_mem : ∅ ∈ admissible := by simp [admissible]
  obtain ⟨selected, hselected, hmax⟩ :=
    admissible.exists_max_image card ⟨∅, empty_mem⟩
  have hsub : selected ⊆ candidates := mem_powerset.mp (mem_filter.mp hselected).1
  have hdisj : (selected : Set (Finset α)).PairwiseDisjoint id := (mem_filter.mp hselected).2
  refine ⟨selected, hsub, hdisj, ?_, ?_⟩
  · rw [card_biUnion hdisj]
    calc
      ∑ p ∈ selected, p.card = ∑ _p ∈ selected, 2 := by
        exact sum_congr rfl fun p hp => hpairs p (hsub hp)
      _ = 2 * selected.card := by simp [mul_comm]
  · intro p hp hdisjoint
    have hpcard : p.card = 2 := hpairs p hp
    have hpne : p.Nonempty := card_pos.mp (by omega)
    have hpnot : p ∉ selected := by
      intro hps
      obtain ⟨x, hx⟩ := hpne
      exact disjoint_left.mp hdisjoint hx (mem_biUnion.mpr ⟨p, hps, hx⟩)
    have hnewsub : insert p selected ⊆ candidates := insert_subset hp hsub
    have hnewdisj : ((insert p selected : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
      intro a ha b hb hab
      change a ∈ insert p selected at ha
      change b ∈ insert p selected at hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hab rfl).elim
        · apply disjoint_left.mpr
          intro x hxp hxb
          exact disjoint_left.mp hdisjoint hxp (mem_biUnion.mpr ⟨b, hb, hxb⟩)
      · rcases hb with rfl | hb
        · apply disjoint_left.mpr
          intro x hxa hxp
          exact disjoint_left.mp hdisjoint hxp (mem_biUnion.mpr ⟨a, ha, hxa⟩)
        · exact hdisj ha hb hab
    have hle := hmax (insert p selected)
      (mem_filter.mpr ⟨mem_powerset.mpr hnewsub, hnewdisj⟩)
    rw [card_insert_of_notMem hpnot] at hle
    omega

/-- A canonical maximal close-pair matching. -/
noncomputable def maximalClosePairMatching [DecidableEq α]
    (sites : Finset α) (close : α → α → Prop) : MaximalPairMatching sites close := by
  classical
  let h := exists_maximal_disjoint_pairs
    (closePairs sites close) (fun p hp => (mem_closePairs hp).2.1)
  let selected := Classical.choose h
  have hsub : selected ⊆ closePairs sites close := (Classical.choose_spec h).1
  have hdisj : (selected : Set (Finset α)).PairwiseDisjoint id := (Classical.choose_spec h).2.1
  have hmax : ∀ p ∈ closePairs sites close, ¬Disjoint p (selected.biUnion id) :=
    (Classical.choose_spec h).2.2.2
  refine {
    pairs := selected
    pairs_subset := fun p hp => (mem_closePairs (hsub hp)).1
    pair_card := fun p hp => (mem_closePairs (hsub hp)).2.1
    pair_close := ?_
    pairwise_disjoint := hdisj
    maximal := ?_ }
  · intro p hp
    exact (mem_closePairs (hsub hp)).2.2
  · intro x hx y hy hne hxy
    exact hmax {x, y} (pair_mem_closePairs hx hy hne hxy)


/-- A purely numerical supply bound for any two-element matching. -/
lemma pair_card_lower_bound [DecidableEq α]
    (m : MaximalPairMatching sites close) {q N : ℕ}
    (hunmatched : m.unmatched.card ≤ q) (hcard : 2 * N + q < sites.card) :
    N < m.pairs.card := by
  have h := m.site_card_eq
  omega

/-- At the first threshold, the exclusions consume at most `3104 H` sites when
`1000 H` triples are reserved.  Minimality of `M` and the very large `D₀` then
supply strictly more than `M` disjoint close pairs. -/
theorem first_threshold_pair_supply [DecidableEq α]
    (s : SeparationThresholds.Input) {n : ℕ} (hn : n = 1000 * s.H)
    (m : MaximalPairMatching sites close) (hM : 0 < s.M)
    (havailable : s.k ≤ sites.card + 101 * s.H + 3 * (n + s.H))
    (hunmatched : m.unmatched.card ≤ s.q (s.M - 1)) : s.M < m.pairs.card := by
  apply pair_card_lower_bound m hunmatched
  have hq := s.q_M_lt_of_pos hM
  have hD := s.D0_large
  have hHd := s.H_le_d
  have hMH := s.M_le_H
  have hH := s.one_le_H
  have hDk := s.D0_le_k
  omega

/-- The integer surplus `A = k + M - q_{6000H}`. -/
noncomputable def surplus (s : SeparationThresholds.Input) : ℤ :=
  (s.k : ℤ) + (s.M : ℤ) - (s.q (6000 * s.H) : ℤ)

@[simp] lemma cast_surplus (s : SeparationThresholds.Input) :
    ((surplus s) : ℝ) = s.A := by
  simp only [surplus, SeparationThresholds.Input.A, SeparationThresholds.Input.r]
  push_cast
  ring

/-- The Case 2 reserve `b = ⌊H/8⌋`. -/
noncomputable def caseTwoB (s : SeparationThresholds.Input) : ℕ := s.H / 8

lemma eight_mul_caseTwoB_le (s : SeparationThresholds.Input) :
    8 * (caseTwoB s) ≤ s.H := by
  have h := Nat.div_mul_le_self s.H 8
  dsimp only [caseTwoB]
  omega

/-- At the second threshold, the previous packing bound and the excluded-set
estimate yield strictly more than `M + b` disjoint close pairs. -/
theorem second_threshold_pair_supply [DecidableEq α]
    (s : SeparationThresholds.Input) {D : ℕ}
    (m : MaximalPairMatching sites close)
    (hH : 1000 < s.H) (hHM : 2 * s.M ≤ s.H)
    (hA : s.A < (s.H : ℝ) / 10000)
    (hD : (D : ℝ) < (27 / 1000 : ℝ) * s.H)
    (havailable : s.r - D ≤ (sites.card : ℝ))
    (hunmatched : m.unmatched.card ≤ s.q (6000 * (s.H - 1))) :
    s.M + (caseTwoB s) < m.pairs.card := by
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
    dsimp only [SeparationThresholds.Input.A]
    ring
  have hu : (m.unmatched.card : ℝ) ≤ (s.q (6000 * (s.H - 1)) : ℝ) := by
    exact_mod_cast hunmatched
  have hs := m.site_card_eq
  have hsR : (sites.card : ℝ) = 2 * (m.pairs.card : ℝ) + m.unmatched.card := by
    exact_mod_cast hs
  have hbNat := eight_mul_caseTwoB_le s
  have hb : 8 * ((caseTwoB s) : ℝ) ≤ (s.H : ℝ) := by exact_mod_cast hbNat
  have hHMR : 2 * (s.M : ℝ) ≤ (s.H : ℝ) := by exact_mod_cast hHM
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hreal : 2 * ((s.M : ℝ) + (caseTwoB s)) < 2 * (m.pairs.card : ℝ) := by
    rw [hr] at havailable
    nlinarith
  have : (s.M : ℝ) + (caseTwoB s) < (m.pairs.card : ℝ) := by nlinarith
  exact_mod_cast this

/-- Zero-based radii of the largest labels: `R, R-1, R-2, …`. -/
@[expose] noncomputable def largestRadius (R : ℝ) (i : ℕ) : ℝ := R - i

lemma largestRadius_antitone {R : ℝ} {i j : ℕ} (hij : i ≤ j) :
    largestRadius R j ≤ largestRadius R i := by
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  dsimp only [largestRadius]
  linarith

/-- Every pair at the first threshold fits each of the `M` largest labels. -/
lemma first_threshold_radius_fit {R diameter : ℝ} {M i : ℕ}
    (hi : i < M) (hd : diameter ≤ 2 * (R - M + 1)) :
    diameter ≤ 2 * largestRadius R i := by
  have hiR : (i : ℝ) ≤ (M : ℝ) - 1 := by
    have : i + 1 ≤ M := hi
    have hcast : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  dsimp only [largestRadius]
  nlinarith

/-- Case 2 with `H < 2M` has enough labels after using `b` of them on triples. -/
lemma caseTwoB_le_M_of_H_lt_two_M (s : SeparationThresholds.Input) (hHM : s.H < 2 * s.M) :
    (caseTwoB s) ≤ s.M := by
  have hb := eight_mul_caseTwoB_le s
  omega

/-- The radius margin `M-b` exceeds `0.2(A+b)` in the first Case 2 branch. -/
lemma caseTwo_lowM_margin (s : SeparationThresholds.Input)
    (hHM : s.H < 2 * s.M) (hA : s.A < (s.H : ℝ) / 10000) :
    (1 / 5 : ℝ) * (s.A + (caseTwoB s)) < (s.M : ℝ) - (caseTwoB s) := by
  have hbNat := eight_mul_caseTwoB_le s
  have hb : 8 * ((caseTwoB s) : ℝ) ≤ (s.H : ℝ) := by exact_mod_cast hbNat
  have hHMR : (s.H : ℝ) < 2 * s.M := by exact_mod_cast hHM
  have hb0 : (0 : ℝ) ≤ (caseTwoB s) := by positivity
  nlinarith

/-- A compact triple fits the last radius among the first `b` labels in the
first Case 2 branch. -/
lemma caseTwo_compactTriple_radius_fit (s : SeparationThresholds.Input) {P : ℝ}
    (hP : P = s.A + (caseTwoB s)) (hHM : s.H < 2 * s.M)
    (hA : s.A < (s.H : ℝ) / 10000) :
    2 * s.RStar + (2 / 5 : ℝ) * P ≤
      2 * (s.RStar + ((s.M - (caseTwoB s) : ℕ) : ℝ) + 1) := by
  have hbM := caseTwoB_le_M_of_H_lt_two_M s hHM
  have hsub : ((s.M - (caseTwoB s) : ℕ) : ℝ) = (s.M : ℝ) - (caseTwoB s) := by
    rw [Nat.cast_sub hbM]
  have hmargin := caseTwo_lowM_margin s hHM hA
  rw [hP, hsub]
  nlinarith

/-- The scale `6000(H-1)` dominates the number of labels used on pairs in the
second Case 2 branch. -/
lemma caseTwo_pair_scale (s : SeparationThresholds.Input)
    (hH : 1000 < s.H) (hHM : 2 * s.M ≤ s.H) :
    s.M + (caseTwoB s) ≤ 6000 * (s.H - 1) := by
  have hb := eight_mul_caseTwoB_le s
  omega

/-- Every close pair at the second threshold fits every one of the `M+b`
largest labels. -/
lemma second_threshold_radius_fit {R diameter : ℝ} {N i scale : ℕ}
    (hi : i < N) (hN : N ≤ scale)
    (hd : diameter ≤ 2 * (R - scale)) : diameter ≤ 2 * largestRadius R i := by
  have hiR : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have : i + 1 ≤ N := hi
    have hcast : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hNR : (N : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hN
  dsimp only [largestRadius]
  nlinarith


/-- The first-threshold supply bound after reserving a disjoint family of
selection triples.  This is the finite counting interface to §7.4. -/
theorem first_threshold_pair_supply_after_triples [DecidableEq α]
    (s : SeparationThresholds.Input) {n : ℕ} (hn : n = 1000 * s.H)
    {original available excluded : Finset α} {chosen : Finset (Finset α)}
    (havailable : available = original \ (excluded ∪ chosen.biUnion id))
    (hused : excluded ∪ chosen.biUnion id ⊆ original)
    (horiginal : original.card = s.k) (hexcluded : excluded.card ≤ 101 * s.H)
    (hdisj : (chosen : Set (Finset α)).PairwiseDisjoint id)
    (htriples : ∀ g ∈ chosen, g.card = 3) (hchosen : chosen.card < n + s.H)
    (m : MaximalPairMatching available close) (hM : 0 < s.M)
    (hunmatched : m.unmatched.card ≤ s.q (s.M - 1)) : s.M < m.pairs.card := by
  apply first_threshold_pair_supply s hn m hM _ hunmatched
  have hc := TripleSelection.excluded_card_lt_of_selected_card_lt (excluded := excluded) hdisj htriples hchosen
  have hpartition := card_sdiff_add_card_eq_card hused
  rw [← havailable] at hpartition
  omega

/-- An explicit allocation of `L` labels to pairwise-disjoint two-site groups. -/
structure PairAllocation [DecidableEq α] (pairs : Finset (Finset α)) (L : ℕ) where
  pair : Fin L → Finset α
  pair_mem : ∀ i, pair i ∈ pairs
  pair_card : ∀ i, (pair i).card = 2
  pair_injective : Function.Injective pair
  pair_disjoint : ∀ i j, i ≠ j → Disjoint (pair i) (pair j)

/-- Any sufficiently large disjoint pair family admits an explicit allocation. -/
theorem exists_pairAllocation [DecidableEq α] {pairs : Finset (Finset α)}
    (hpairs : ∀ p ∈ pairs, p.card = 2)
    (hdisj : (pairs : Set (Finset α)).PairwiseDisjoint id) {L : ℕ} (hL : L ≤ pairs.card) :
    Nonempty (PairAllocation pairs L) := by
  classical
  obtain ⟨selected, hsub, hcard⟩ := exists_subset_card_eq hL
  have hc : Fintype.card {p // p ∈ selected} = L := by simp [hcard]
  let e : Fin L ≃ {p // p ∈ selected} := (finCongr hc.symm).trans (Fintype.equivFin _).symm
  let pair : Fin L → Finset α := fun i => (e i).val
  have hpairmem : ∀ i, pair i ∈ pairs := fun i => hsub (e i).property
  have hinj : Function.Injective pair := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact hij
  refine ⟨{
    pair := pair
    pair_mem := hpairmem
    pair_card := fun i => hpairs _ (hpairmem i)
    pair_injective := hinj
    pair_disjoint := ?_ }⟩
  intro i j hij
  apply hdisj (hsub (e i).property) (hsub (e j).property)
  intro heq
  apply hij
  apply hinj
  exact heq

/-- Allocate actual integer labels `k-L, …, k-1` to disjoint pairs. -/
theorem exists_largest_pairAllocation [DecidableEq α]
    {pairs : Finset (Finset α)} (hpairs : ∀ p ∈ pairs, p.card = 2)
    (hdisj : (pairs : Set (Finset α)).PairwiseDisjoint id) {L k : ℕ}
    (hL : L ≤ pairs.card) (hk : L ≤ k) :
    ∃ _allocation : PairAllocation pairs L, ∃ label : Fin L ↪ Fin k,
      ∀ i, (label i).val = k - 1 - i.val := by
  obtain ⟨allocation⟩ := exists_pairAllocation hpairs hdisj hL
  let label : Fin L ↪ Fin k := {
    toFun := fun i => ⟨k - 1 - i.val, by have hi := i.isLt; omega⟩
    inj' := by
      intro i j hij
      apply Fin.ext
      have h := congrArg Fin.val hij
      change k - 1 - i.val = k - 1 - j.val at h
      omega }
  exact ⟨allocation, label, fun _ => rfl⟩

/-- The `M` largest labels can be assigned to disjoint close pairs, with a
witnessing distance fitting each label's radius. -/
theorem exists_first_threshold_allocation [DecidableEq α]
    (s : SeparationThresholds.Input) {R : ℝ} {k : ℕ} (d : α → α → ℝ)
    (m : MaximalPairMatching sites
      (fun x y : α => d x y ≤ 2 * (R - s.M + 1)))
    (hM : s.M < m.pairs.card) (hMk : s.M ≤ k) :
    ∃ allocation : PairAllocation m.pairs s.M, ∃ label : Fin s.M ↪ Fin k,
      (∀ i, (label i).val = k - 1 - i.val) ∧
      ∀ i, ∃ x ∈ allocation.pair i, ∃ y ∈ allocation.pair i, x ≠ y ∧
        d x y ≤ 2 * largestRadius R i.val := by
  obtain ⟨allocation, label, hlabel⟩ := exists_largest_pairAllocation
    m.pair_card m.pairwise_disjoint hM.le hMk
  refine ⟨allocation, label, hlabel, ?_⟩
  intro i
  obtain ⟨x, hx, y, hy, hne, hd⟩ := m.pair_close _ (allocation.pair_mem i)
  exact ⟨x, hx, y, hy, hne, first_threshold_radius_fit i.isLt hd⟩

/-- The `M+b` largest labels can be assigned to disjoint pairs at the second
threshold, again with their exact zero-based radii. -/
theorem exists_second_threshold_allocation [DecidableEq α]
    (s : SeparationThresholds.Input) {R : ℝ} {k : ℕ} (d : α → α → ℝ)
    (m : MaximalPairMatching sites
      (fun x y : α => d x y ≤ 2 * (R - 6000 * (s.H - 1))))
    (hpairs : s.M + caseTwoB s < m.pairs.card) (hscale : s.M + caseTwoB s ≤ 6000 * (s.H - 1))
    (hk : s.M + caseTwoB s ≤ k) :
    ∃ allocation : PairAllocation m.pairs (s.M + caseTwoB s),
      ∃ label : Fin (s.M + caseTwoB s) ↪ Fin k,
      (∀ i, (label i).val = k - 1 - i.val) ∧
      ∀ i, ∃ x ∈ allocation.pair i, ∃ y ∈ allocation.pair i, x ≠ y ∧
        d x y ≤ 2 * largestRadius R i.val := by
  obtain ⟨allocation, label, hlabel⟩ := exists_largest_pairAllocation
    m.pair_card m.pairwise_disjoint hpairs.le hk
  refine ⟨allocation, label, hlabel, ?_⟩
  intro i
  obtain ⟨x, hx, y, hy, hne, hd⟩ := m.pair_close _ (allocation.pair_mem i)
  refine ⟨x, hx, y, hy, hne, second_threshold_radius_fit i.isLt hscale ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub s.one_le_H, Nat.cast_one] using hd

/-- Allocated pairs avoid all retained selection triples whenever the matching
was performed away from their sites. -/
lemma pairAllocation_disjoint_triples [DecidableEq α]
    {pairs : Finset (Finset α)} {L : ℕ} (allocation : PairAllocation pairs L)
    {available : Finset α} (hsub : pairs ⊆ available.powerset)
    {retained : Finset (Finset α)} (havoid : Disjoint available (retained.biUnion id)) :
    ∀ i, Disjoint (allocation.pair i) (retained.biUnion id) := by
  intro i
  apply Disjoint.mono_left _ havoid
  have hp : allocation.pair i ⊆ available := mem_powerset.mp (hsub (allocation.pair_mem i))
  exact hp


/-- Spare labels after using `M+t` balls on pairs or triples, with `ν` of the
balls used on triples.  Integer subtraction avoids all truncated-subtraction
side conditions. -/
def spareLabels (k M t r ν : ℤ) : ℤ :=
  k - (M + t) - (r - 2 * (M + t) - ν)

lemma spareLabels_eq (k M t r ν : ℤ) :
    spareLabels k M t r ν = k + M - r + t + ν := by
  dsimp only [spareLabels]
  ring

lemma spareLabels_real {k M t r ν C A : ℝ}
    (hA : A = k + M - r) (hC : C = k - (M + t) - (r - 2 * (M + t) - ν)) :
    C = A + t + ν := by
  rw [hC, hA]
  ring

/-- In Case 1, positivity at scale `H/10000` and integrality imply `A ≥ 1`. -/
lemma one_le_A_of_caseOne (s : SeparationThresholds.Input)
    (hA : (s.H : ℝ) / 10000 ≤ s.A) : 1 ≤ s.A := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hposR : (0 : ℝ) < surplus s := by
    rw [cast_surplus]
    linarith
  have hpos : 0 < surplus s := by exact_mod_cast hposR
  have hone : 1 ≤ surplus s := hpos
  have : (1 : ℝ) ≤ surplus s := by exact_mod_cast hone
  rwa [cast_surplus] at this

/-- The integer rounding in Case 3 collapses the narrow real interval for `A`
to the single value zero. -/
lemma caseThree_A_eq_zero (s : SeparationThresholds.Input)
    (hH : s.H ≤ 1000) (hAlower : -(s.H : ℝ) / 10 ^ 6 ≤ s.A)
    (hAupper : s.A < (s.H : ℝ) / 10000) : s.A = 0 := by
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hHR : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hH
  have hlo : (-1 : ℝ) < s.A := by
    norm_num only [pow_succ, pow_zero] at hAlower
    nlinarith
  have hhi : s.A < 1 := by nlinarith
  rw [← cast_surplus] at hlo hhi
  have hzlo : (-1 : ℤ) < surplus s := by exact_mod_cast hlo
  have hzhi : surplus s < 1 := by exact_mod_cast hhi
  have hz : surplus s = 0 := by omega
  calc
    s.A = (surplus s : ℝ) := (cast_surplus s).symm
    _ = 0 := by rw [hz]; norm_num

lemma caseTwoB_lower (s : SeparationThresholds.Input) :
    (s.H : ℝ) < 8 * ((caseTwoB s : ℝ) + 1) := by
  have hdiv := Nat.div_add_mod s.H 8
  have hmod := Nat.mod_lt s.H (by norm_num : 0 < 8)
  have hNat : s.H < 8 * (caseTwoB s + 1) := by
    dsimp only [caseTwoB]
    omega
  have hreal : (s.H : ℝ) < 8 * ((caseTwoB s : ℕ) + 1 : ℕ) := by exact_mod_cast hNat
  norm_num only [Nat.cast_add, Nat.cast_one] at hreal
  exact hreal

/-- `P = A + ⌊H/8⌋` satisfies the lower bound used in Case 2. -/
lemma caseTwo_P_lower (s : SeparationThresholds.Input) (hH : 1000 < s.H)
    (hA : -(s.H : ℝ) / 10 ^ 6 ≤ s.A) :
    (12 / 100 : ℝ) * s.H < s.A + caseTwoB s := by
  have hb := caseTwoB_lower s
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  norm_num only [pow_succ, pow_zero] at hA
  nlinarith

lemma caseTwo_P_upper (s : SeparationThresholds.Input)
    (hA : s.A < (s.H : ℝ) / 10000) :
    s.A + caseTwoB s ≤ 2 * (s.H : ℝ) := by
  have hbNat := eight_mul_caseTwoB_le s
  have hb : 8 * (caseTwoB s : ℝ) ≤ (s.H : ℝ) := by exact_mod_cast hbNat
  have hH : (0 : ℝ) ≤ s.H := by positivity
  nlinarith

/-- The defect estimate in Case 2, with the exact decimal constant `0.000601`. -/
lemma caseTwo_delta_upper (s : SeparationThresholds.Input)
    (hH : 1000 < s.H) (hA : s.A < (s.H : ℝ) / 10000)
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    s.delta ≤ (601 / 10 ^ 6 : ℝ) * s.H * s.k := by
  have hd := s.delta_upper hlength
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hk0 : (0 : ℝ) ≤ s.k := by positivity
  have hfactor : s.A + 1 / 2 + (s.H : ℝ) / 10 ^ 10 ≤
      (601 / 10 ^ 6 : ℝ) * s.H := by
    norm_num only [pow_succ, pow_zero]
    nlinarith
  exact hd.trans (mul_le_mul_of_nonneg_right hfactor hk0)

/-- In Case 2 the defect is strictly below `Pk/100`. -/
lemma caseTwo_delta_lt_selection (s : SeparationThresholds.Input) {P : ℝ}
    (hH : 1000 < s.H) (hA : s.A < (s.H : ℝ) / 10000)
    (hP : P = s.A + caseTwoB s)
    (hAlower : -(s.H : ℝ) / 10 ^ 6 ≤ s.A)
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    s.delta < P * (s.k : ℝ) / 100 := by
  have hd := caseTwo_delta_upper s hH hA hlength
  have hkNat : 1 ≤ s.k := by nlinarith [s.hkd, s.hd]
  have hk : (1 : ℝ) ≤ s.k := by exact_mod_cast hkNat
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < s.H := by linarith
  have hp := caseTwo_P_lower s hH hAlower
  rw [← hP] at hp
  have hmul := mul_lt_mul_of_pos_right hp (by linarith : (0 : ℝ) < s.k)
  have hHk : (0 : ℝ) < (s.H : ℝ) * s.k := mul_pos hH0 (by linarith)
  nlinarith

/-- The Case 2 excluded-set bound `|D| < 0.027H`. -/
lemma caseTwo_excluded_upper (s : SeparationThresholds.Input) {D : ℕ}
    (hH : 1000 < s.H) (hA : s.A < (s.H : ℝ) / 10000)
    (hD : (D : ℝ) ≤ 3 + 38 * s.delta / s.k)
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    (D : ℝ) < (27 / 1000 : ℝ) * s.H := by
  have hd := caseTwo_delta_upper s hH hA hlength
  have hkNat : 1 ≤ s.k := by nlinarith [s.hkd, s.hd]
  have hk : (1 : ℝ) ≤ s.k := by exact_mod_cast hkNat
  have hk0 : (0 : ℝ) < s.k := by linarith
  have hdiv : s.delta / s.k ≤ (601 / 10 ^ 6 : ℝ) * s.H := by
    apply (div_le_iff₀ hk0).2
    nlinarith
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hD' : (D : ℝ) ≤ 3 + 38 * (s.delta / s.k) := by
    calc
      (D : ℝ) ≤ 3 + 38 * s.delta / s.k := hD
      _ = 3 + 38 * (s.delta / s.k) := by ring
  norm_num only [pow_succ, pow_zero] at hd hdiv
  nlinarith


/-- The Case 1 length hypothesis.  The polynomial comparison is exact apart
from the nonnegative term `(39/10)MA`, and the remaining terms are absorbed by
`Ak/200`. -/
lemma caseOne_length_bound (s : SeparationThresholds.Input) {ell : ℝ}
    (hA : (s.H : ℝ) / 10000 ≤ s.A)
    (hell : ell ≤ (s.k : ℝ) ^ 2 + s.slack) :
    ell - s.r * (s.RStar + (2 * s.A + 1 - s.A / 100) / 2) <
      s.A * (s.k : ℝ) / 100 := by
  have hone := one_le_A_of_caseOne s hA
  have hA0 : (0 : ℝ) ≤ s.A := by linarith
  have hM0 : (0 : ℝ) ≤ s.M := by positivity
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hk0 : (0 : ℝ) ≤ s.k := by positivity
  have hMH : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hAH := s.A_le_two_H
  have hr : s.r = (s.k : ℝ) + s.M - s.A := by
    dsimp only [SeparationThresholds.Input.A]
    ring
  have hrle : s.r ≤ (s.k : ℝ) + s.H := by rw [hr]; linarith
  have hAr := mul_le_mul_of_nonneg_left hrle hA0
  have hAH' := mul_le_mul_of_nonneg_right hAH hH0
  have hdiffLower : -2 * (s.H : ℝ) ≤ (s.M : ℝ) - s.A := by linarith
  have hdiffUpper : (s.M : ℝ) - s.A ≤ (s.H : ℝ) := by linarith
  have hsqProduct := mul_nonneg (sub_nonneg.mpr hdiffUpper)
    (by linarith : (0 : ℝ) ≤ (s.M : ℝ) - s.A + 2 * s.H)
  have hsq : ((s.M : ℝ) - s.A) ^ 2 ≤ 4 * (s.H : ℝ) ^ 2 := by nlinarith
  have hH2 := mul_le_mul_of_nonneg_left s.H_le_k_real hH0
  have hAk := mul_le_mul_of_nonneg_right hA hk0
  have hpoly :
      (s.k : ℝ) ^ 2 - s.r *
        (s.RStar + (2 * s.A + 1 - s.A / 100) / 2) ≤
      ((s.M : ℝ) - s.A) ^ 2 + s.A * s.r / 200 := by
    rw [hr]
    dsimp only [SeparationThresholds.Input.RStar]
    nlinarith [mul_nonneg hM0 hA0]
  dsimp only [SeparationThresholds.Input.slack] at hell
  have hmain : ell - s.r * (s.RStar + (2 * s.A + 1 - s.A / 100) / 2) ≤
      ((s.M : ℝ) - s.A) ^ 2 + s.A * s.r / 200 +
        (24 / 10 ^ 12 : ℝ) * s.H * s.k := by linarith
  have hH2' : (s.H : ℝ) ^ 2 ≤ (s.H : ℝ) * s.k / 10 ^ 30 := by
    calc
      (s.H : ℝ) ^ 2 = s.H * s.H := by ring
      _ ≤ s.H * (s.k / 10 ^ 30) := hH2
      _ = (s.H : ℝ) * s.k / 10 ^ 30 := by ring
  have hnum : ((s.M : ℝ) - s.A) ^ 2 + s.A * s.r / 200 +
      (24 / 10 ^ 12 : ℝ) * s.H * s.k < s.A * (s.k : ℝ) / 100 := by
    norm_num only [pow_succ, pow_zero] at hH2' ⊢
    nlinarith
  exact hmain.trans_lt hnum

/-- Positive-`M` Case 3 has `A=0`, hence `r=k+M` and `R*+1/2=k-M`. -/
lemma caseThree_length_bound (s : SeparationThresholds.Input) {ell : ℝ}
    (hH : s.H ≤ 1000) (hA : s.A = 0) (hell : ell ≤ (s.k : ℝ) ^ 2 + s.slack) :
    ell - s.r * (s.RStar + 1 / 2) <
      (s.k : ℝ) / 100 := by
  have hr : s.r = (s.k : ℝ) + s.M := by
    dsimp only [SeparationThresholds.Input.A] at hA
    dsimp only [SeparationThresholds.Input.r] at hA ⊢
    linarith
  have hM0 : (0 : ℝ) ≤ s.M := by positivity
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hk0 : (0 : ℝ) ≤ s.k := by positivity
  have hMH : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hMscale := hMH.trans s.H_le_k_real
  have hM2 : (s.M : ℝ) ^ 2 ≤ (s.H : ℝ) * s.k / 10 ^ 30 := by
    have h₁ := mul_le_mul_of_nonneg_left hMscale hM0
    have h₂ := mul_le_mul_of_nonneg_right hMH hk0
    nlinarith
  have hHk := mul_le_mul_of_nonneg_right s.H_le_k_real hk0
  have hHR : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hH
  have hHk' := mul_le_mul_of_nonneg_right hHR hk0
  have hkNat : 10 ^ 30 ≤ s.k := by nlinarith [s.hkd, s.hd]
  have hk : (10 ^ 30 : ℝ) ≤ s.k := by exact_mod_cast hkNat
  rw [hr]
  dsimp only [SeparationThresholds.Input.RStar]
  dsimp only [SeparationThresholds.Input.slack] at hell ⊢
  norm_num only [pow_succ, pow_zero] at hM2 hHk hk ⊢
  nlinarith

/-- One compact triple fits the radius `R` in positive-`M` Case 3. -/
lemma caseThree_compactTriple_radius_fit (s : SeparationThresholds.Input) {R : ℝ}
    (hR : s.RStar = R - s.M) (hM : 1 ≤ s.M) :
    2 * s.RStar + (14 / 10 : ℝ) ≤ 2 * R := by
  have hMR : (1 : ℝ) ≤ s.M := by exact_mod_cast hM
  rw [hR]
  nlinarith


/-- The six numerical rows of the allocation table. -/
inductive AllocationCase where
  | caseOne
  | caseTwoLowM
  | caseTwoHighM
  | caseThreePairs
  | caseThreeCompactTriples
  | caseThreeMZero
  deriving DecidableEq

/-- The parameters `P, β, t, C` attached to an allocation row. -/
structure Parameters where
  P : ℝ
  beta : ℝ
  t : ℝ
  C : ℝ

/-- Exact parameters from the table at the end of §7.5.  The last row contains
only arithmetic data; the special `M=0` geometric reassignment is not implemented
in this module. -/
@[expose] noncomputable def parameters (s : SeparationThresholds.Input) : AllocationCase → Parameters
  | .caseOne => ⟨s.A, 2 * s.A + 1 - s.A / 100, 0, s.A⟩
  | .caseTwoLowM => ⟨s.A + caseTwoB s, 0, 0, s.A + caseTwoB s⟩
  | .caseTwoHighM => ⟨s.A + caseTwoB s, 0, caseTwoB s, s.A + caseTwoB s⟩
  | .caseThreePairs => ⟨1, 1, 0, 0⟩
  | .caseThreeCompactTriples => ⟨1, 1, 0, 1⟩
  | .caseThreeMZero => ⟨1, 1, 1, 1⟩

/-- The common numerical conditions required by the selection and retained-triple
arguments. -/
@[expose] def Parameters.Valid (p : Parameters) (H : ℝ) : Prop :=
  1 ≤ p.P ∧ p.P ≤ 2 * H ∧ 0 ≤ p.beta ∧ p.beta ≤ 3 * p.P ∧
    0 ≤ p.C ∧ p.C ≤ 2 * H ∧ 0 ≤ p.t ∧ p.t ≤ H

lemma caseOne_parameters_valid (s : SeparationThresholds.Input)
    (hA : (s.H : ℝ) / 10000 ≤ s.A) :
    (parameters s .caseOne).Valid s.H := by
  have hone := one_le_A_of_caseOne s hA
  have htwo := s.A_le_two_H
  have hH : (0 : ℝ) ≤ s.H := by positivity
  dsimp only [parameters, Parameters.Valid]
  refine ⟨hone, htwo, by nlinarith, by nlinarith, by linarith, htwo, le_rfl, hH⟩

lemma caseTwo_parameters_valid (s : SeparationThresholds.Input) (highM : Bool)
    (hH : 1000 < s.H) (hAupper : s.A < (s.H : ℝ) / 10000)
    (hAlower : -(s.H : ℝ) / 10 ^ 6 ≤ s.A) :
    (parameters s (if highM then .caseTwoHighM else .caseTwoLowM)).Valid s.H := by
  have hlower := caseTwo_P_lower s hH hAlower
  have hupper := caseTwo_P_upper s hAupper
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hPone : 1 ≤ s.A + caseTwoB s := by nlinarith
  have hPnonneg : 0 ≤ s.A + caseTwoB s := by linarith
  have hbNat : caseTwoB s ≤ s.H := by
    have hb := eight_mul_caseTwoB_le s
    omega
  have hb : (caseTwoB s : ℝ) ≤ (s.H : ℝ) := by exact_mod_cast hbNat
  cases highM
  · simp only [Bool.false_eq_true, ↓reduceIte, parameters, Parameters.Valid]
    exact ⟨hPone, hupper, le_rfl, by nlinarith, hPnonneg, hupper, le_rfl, by linarith⟩
  · simp only [ite_true, parameters, Parameters.Valid]
    exact ⟨hPone, hupper, le_rfl, by nlinarith, hPnonneg, hupper, by positivity, hb⟩

lemma caseThree_parameters_valid (s : SeparationThresholds.Input) (row : AllocationCase)
    (hrow : row = .caseThreePairs ∨ row = .caseThreeCompactTriples ∨ row = .caseThreeMZero) :
    (parameters s row).Valid s.H := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  rcases hrow with rfl | rfl | rfl
  · simp only [parameters, Parameters.Valid]
    exact ⟨le_rfl, by linarith, zero_le_one, by norm_num, le_rfl, by linarith, le_rfl, by linarith⟩
  · simp only [parameters, Parameters.Valid]
    exact ⟨le_rfl, by linarith, zero_le_one, by norm_num, zero_le_one, by linarith, le_rfl, by linarith⟩
  · simp only [parameters, Parameters.Valid]
    exact ⟨le_rfl, by linarith, zero_le_one, by norm_num, zero_le_one, by linarith, zero_le_one, hH⟩

/-- Deterministic case split.  `compactTriples` only chooses between the two
positive-`M` Case 3 rows; it does not encode any geometric construction. -/
noncomputable def classify (s : SeparationThresholds.Input) (compactTriples : Bool) : AllocationCase :=
  if (s.H : ℝ) / 10000 ≤ s.A then .caseOne
  else if 1000 < s.H then
    if s.H < 2 * s.M then .caseTwoLowM else .caseTwoHighM
  else if s.M = 0 then .caseThreeMZero
  else if compactTriples then .caseThreeCompactTriples else .caseThreePairs

/-- The row selected by `classify` satisfies every numerical parameter bound. -/
theorem classify_parameters_valid (s : SeparationThresholds.Input) (compactTriples : Bool)
    (hAlower : -(s.H : ℝ) / 10 ^ 6 ≤ s.A) :
    (parameters s (classify s compactTriples)).Valid s.H := by
  dsimp only [classify]
  split_ifs with hcaseOne hH hMM hM hcompact
  · exact caseOne_parameters_valid s hcaseOne
  · simpa using caseTwo_parameters_valid s false hH (lt_of_not_ge hcaseOne) hAlower
  · simpa using caseTwo_parameters_valid s true hH (lt_of_not_ge hcaseOne) hAlower
  · exact caseThree_parameters_valid s .caseThreeMZero (Or.inr (Or.inr rfl))
  · exact caseThree_parameters_valid s .caseThreeCompactTriples (Or.inr (Or.inl rfl))
  · exact caseThree_parameters_valid s .caseThreePairs (Or.inl rfl)


/-- In a distance-based close relation, distinct unmatched sites are strictly
farther apart than the matching threshold. -/
lemma unmatched_dist_gt [DecidableEq α] {d : α → α → ℝ} {threshold : ℝ}
    (m : MaximalPairMatching sites (fun x y => d x y ≤ threshold))
    {x y : α} (hx : x ∈ m.unmatched) (hy : y ∈ m.unmatched) (hne : x ≠ y) :
    threshold < d x y := by
  exact lt_of_not_ge (m.unmatched_separated hx hy hne)

/-- Reserving the `M+b` pairs in the second Case 2 branch consumes at most the
`2H` exclusions allowed by triple selection. -/
lemma caseTwo_reserved_indices (s : SeparationThresholds.Input)
    (hHM : 2 * s.M ≤ s.H) : 2 * (s.M + caseTwoB s) ≤ 2 * s.H := by
  have hb := eight_mul_caseTwoB_le s
  omega

/-- Case 2 genuinely has a positive reserve of compact-triple labels. -/
lemma caseTwo_b_pos (s : SeparationThresholds.Input) (hH : 1000 < s.H) :
    0 < caseTwoB s := by
  have hb := caseTwoB_lower s
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hb0 : (0 : ℝ) ≤ caseTwoB s := by positivity
  by_contra h
  have hbz : caseTwoB s = 0 := by omega
  rw [hbz] at hb
  norm_num at hb
  linarith

/-- With `R=k-1/2`, the radius of the zero-based descending label `k-1-i` is
exactly `R-i`; its diameter capacity is its integer odd width. -/
lemma two_mul_largestRadius_eq_label {R : ℝ} {k i : ℕ}
    (hi : i < k) (hR : R = (k : ℝ) - 1 / 2) :
    2 * largestRadius R i = 2 * ((k - 1 - i : ℕ) : ℝ) + 1 := by
  have hki : k - 1 - i = k - (1 + i) := by omega
  rw [hki, Nat.cast_sub (by omega : 1 + i ≤ k)]
  rw [hR]
  dsimp only [largestRadius]
  push_cast
  ring

/-- Existence in propositional form, convenient for downstream geometry. -/
theorem exists_maximal_closePairMatching [DecidableEq α]
    (sites : Finset α) (close : α → α → Prop) : Nonempty (MaximalPairMatching sites close) :=
  ⟨maximalClosePairMatching sites close⟩

end LargeLabelGroups
end Burning

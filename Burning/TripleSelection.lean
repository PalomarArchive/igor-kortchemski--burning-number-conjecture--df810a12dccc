/-
The finite selection and residual-counting arguments from §7.4.

The geometric part of the section produces a cover of the unmatched sites by
short intervals.  This module isolates the completely finite consequence:
if no block contains three sites, then a small block cover forces either many
pairwise-disjoint admissible triples or a contradiction with the site count.
The greedy selection is obtained by maximizing the cardinality of a disjoint
subfamily, so the proof needs no choice of a particular traversal order.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

public section

namespace Burning
namespace TripleSelection

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- A maximum-cardinality greedy selection of admissible triples.  Every
admissible triple meets the selected union: otherwise it could be inserted,
contradicting maximality. -/
theorem exists_maximal_disjoint_triples (candidates : Finset (Finset α))
    (htriples : ∀ g ∈ candidates, g.card = 3) :
    ∃ selected : Finset (Finset α),
      selected ⊆ candidates ∧
      (selected : Set (Finset α)).PairwiseDisjoint id ∧
      (selected.biUnion id).card = 3 * selected.card ∧
      ∀ g ∈ candidates, ¬Disjoint g (selected.biUnion id) := by
  classical
  let admissible : Finset (Finset (Finset α)) :=
    candidates.powerset.filter fun s => (s : Set (Finset α)).PairwiseDisjoint id
  have empty_mem : ∅ ∈ admissible := by
    simp [admissible]
  obtain ⟨selected, hselected, hmax⟩ :=
    admissible.exists_max_image card ⟨∅, empty_mem⟩
  have hsub : selected ⊆ candidates :=
    mem_powerset.mp (mem_filter.mp hselected).1
  have hdisj : (selected : Set (Finset α)).PairwiseDisjoint id :=
    (mem_filter.mp hselected).2
  refine ⟨selected, hsub, hdisj, ?_, ?_⟩
  · rw [card_biUnion hdisj]
    calc
      ∑ g ∈ selected, g.card = ∑ _g ∈ selected, 3 := by
        apply sum_congr rfl
        intro g hg
        exact htriples g (hsub hg)
      _ = 3 * selected.card := by simp [mul_comm]
  · intro g hg hdisjoint
    have hgcard : g.card = 3 := htriples g hg
    have hgne : g.Nonempty := card_pos.mp (by omega)
    have hgnot : g ∉ selected := by
      intro hgs
      obtain ⟨x, hx⟩ := hgne
      exact disjoint_left.mp hdisjoint hx (mem_biUnion.mpr ⟨g, hgs, hx⟩)
    have hnewsub : insert g selected ⊆ candidates := insert_subset hg hsub
    have hnewdisj : ((insert g selected : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
      intro a ha b hb hab
      change a ∈ insert g selected at ha
      change b ∈ insert g selected at hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hab rfl).elim
        · apply disjoint_left.mpr
          intro x hxg hxb
          exact disjoint_left.mp hdisjoint hxg (mem_biUnion.mpr ⟨b, hb, hxb⟩)
      · rcases hb with rfl | hb
        · apply disjoint_left.mpr
          intro x hxa hxg
          exact disjoint_left.mp hdisjoint hxg (mem_biUnion.mpr ⟨a, ha, hxa⟩)
        · exact hdisj ha hb hab
    have hle := hmax (insert g selected)
      (mem_filter.mpr ⟨mem_powerset.mpr hnewsub, hnewdisj⟩)
    rw [card_insert_of_notMem hgnot] at hle
    omega

/-- Fewer than `N` selected triples consume strictly fewer than `3 * N`
additional sites.  This is the sharp finite consumption estimate behind the
excluded-tip count in §7.4. -/
theorem excluded_card_lt_of_selected_card_lt {excluded : Finset α}
    {selected : Finset (Finset α)}
    (hdisj : (selected : Set (Finset α)).PairwiseDisjoint id)
    (htriples : ∀ g ∈ selected, g.card = 3) {N : ℕ}
    (hN : selected.card < N) :
    (excluded ∪ selected.biUnion id).card < excluded.card + 3 * N := by
  have hunion : (selected.biUnion id).card = 3 * selected.card := by
    rw [card_biUnion hdisj]
    calc
      ∑ g ∈ selected, g.card = ∑ _g ∈ selected, 3 := by
        exact sum_congr rfl fun g hg => htriples g hg
      _ = 3 * selected.card := by simp [mul_comm]
  have hle := card_union_le excluded (selected.biUnion id)
  omega

/-- Two stages which each select fewer than `N` disjoint triples consume
fewer than `6 * N` sites, in addition to the initial exclusions. -/
theorem excluded_card_lt_of_two_stage_bound {excluded : Finset α}
    {first second : Finset (Finset α)}
    (hdisj : ((first ∪ second : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id)
    (htriples : ∀ g ∈ first ∪ second, g.card = 3) {N : ℕ}
    (hfirst : first.card < N) (hsecond : second.card < N) :
    (excluded ∪ (first ∪ second).biUnion id).card < excluded.card + 6 * N := by
  have hcard : (first ∪ second).card < 2 * N :=
    (card_union_le first second).trans_lt (by omega)
  have h := excluded_card_lt_of_selected_card_lt (excluded := excluded)
    (selected := first ∪ second) hdisj htriples hcard
  omega

/-- If a finite set is covered by blocks, and each block contains at most two
of its points, then its cardinality is at most twice the number of blocks.
This is the interval-packing inequality in finite form. -/
theorem card_le_two_mul_card_of_cover {sites : Finset α}
    {blocks : Finset (Finset α)} (hcover : sites ⊆ blocks.biUnion id)
    (hsmall : ∀ b ∈ blocks, (sites ∩ b).card ≤ 2) :
    sites.card ≤ 2 * blocks.card := by
  classical
  calc
    sites.card ≤ (blocks.biUnion fun b => sites ∩ b).card := by
      apply card_le_card
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp (hcover hx)
      exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hx, hxb⟩⟩
    _ ≤ ∑ b ∈ blocks, (sites ∩ b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ blocks, 2 := sum_le_sum hsmall
    _ = 2 * blocks.card := by simp [mul_comm]

/-- A triple-free residual set has at most two points in every block whose
three-point subsets are admissible. -/
theorem card_inter_le_two_of_no_admissible_triple {residual block : Finset α}
    {admissible : Finset α → Prop}
    (hfree : ∀ g, g.card = 3 → g ⊆ residual → ¬admissible g)
    (hblock : ∀ g, g.card = 3 → g ⊆ block → admissible g) :
    (residual ∩ block).card ≤ 2 := by
  by_contra hcard
  have hthree : 3 ≤ (residual ∩ block).card := by omega
  obtain ⟨g, hgsub, hgcard⟩ := exists_subset_card_eq hthree
  exact hfree g hgcard (hgsub.trans inter_subset_left)
    (hblock g hgcard (hgsub.trans inter_subset_right))

/-- Finite greedy selection with a quantitative residual-cover alternative.
If `N` disjoint admissible triples do not exist, maximality makes the residual
set triple-free.  Such a residual is covered by at most `M` blocks containing
at most two sites each.  The displayed site-count hypothesis is therefore
sufficient to select `N` disjoint triples. -/
theorem exists_disjoint_triples_of_residual_cover
    (sites : Finset α) (candidates : Finset (Finset α))
    (htriples : ∀ g ∈ candidates, g.card = 3)
    (excluded : Finset α) (N M : ℕ)
    (hcover : ∀ residual : Finset α,
      (∀ g ∈ candidates, ¬g ⊆ residual) →
      ∃ blocks : Finset (Finset α), blocks.card ≤ M ∧
        residual ⊆ blocks.biUnion id ∧
        ∀ b ∈ blocks, (residual ∩ b).card ≤ 2)
    (hcount : excluded.card + 3 * N + 2 * M ≤ sites.card) :
    ∃ selected : Finset (Finset α), selected ⊆ candidates ∧
      (selected : Set (Finset α)).PairwiseDisjoint id ∧ N ≤ selected.card := by
  classical
  obtain ⟨selected, hsub, hdisj, _hunion, hmax⟩ :=
    exists_maximal_disjoint_triples candidates htriples
  refine ⟨selected, hsub, hdisj, ?_⟩
  by_contra hN
  have hNlt : selected.card < N := by omega
  have htriples' : ∀ g ∈ selected, g.card = 3 := fun g hg => htriples g (hsub hg)
  have hexcluded := excluded_card_lt_of_selected_card_lt
    (excluded := excluded) hdisj htriples' hNlt
  let residual := sites \ (excluded ∪ selected.biUnion id)
  have hfree : ∀ g ∈ candidates, ¬g ⊆ residual := by
    intro g hg hgsub
    apply hmax g hg
    apply disjoint_left.mpr
    intro x hxg hxused
    exact (mem_sdiff.mp (hgsub hxg)).2 (mem_union_right excluded hxused)
  obtain ⟨blocks, hblocks, hrescover, hresidual⟩ := hcover residual hfree
  have hcard : residual.card ≤ 2 * blocks.card :=
    card_le_two_mul_card_of_cover hrescover hresidual
  have hdecomp : sites ⊆ (excluded ∪ selected.biUnion id) ∪ residual := by
    intro x hx
    by_cases hxused : x ∈ excluded ∪ selected.biUnion id
    · exact mem_union_left residual hxused
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxused⟩)
  have hsites : sites.card ≤
      (excluded ∪ selected.biUnion id).card + residual.card :=
    (card_le_card hdecomp).trans (card_union_le _ _)
  omega

/-- The real-valued form of the residual estimate: at most `M` small blocks
give `v ≤ 2 * M`, and the interval count `M ≤ 1 + 4V / α` gives the bound
appearing at the end of §7.4. -/
theorem unmatched_card_le_of_interval_count {v M : ℕ} {V alpha : ℝ}
    (hv : v ≤ 2 * M)
    (hM : (M : ℝ) ≤ 1 + 4 * V / alpha) :
    (v : ℝ) ≤ 2 + 8 * V / alpha := by
  have hv' : (v : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hv
  calc
    (v : ℝ) ≤ 2 * (M : ℝ) := hv'
    _ ≤ 2 * (1 + 4 * V / alpha) := by nlinarith
    _ = 2 + 8 * V / alpha := by ring

/-- The final numerical constants are sound: when `V < P k / 90`,
`α = P / 5`, and `k > 36`, the interval-packing upper bound is strictly less
than `k / 2`. -/
theorem interval_packing_bound_lt_half {P k V : ℝ}
    (hP : 0 < P) (hk : 36 < k) (hV : V < P * k / 90) :
    2 + 8 * V / (P / 5) < k / 2 := by
  have hrewrite : 2 + 8 * V / (P / 5) = 2 + 40 * V / P := by
    field_simp
    ring
  rw [hrewrite]
  have hpacking : 40 * V / P < 4 * k / 9 := by
    apply (div_lt_iff₀ hP).mpr
    nlinarith
  linarith

/-- Consequently the interval-packing upper bound contradicts the positive
lower bound `0.98 k` used by the selection argument. -/
theorem selection_numerical_contradiction {P k V v : ℝ}
    (hP : 0 < P) (hk : 36 < k) (hV : V < P * k / 90)
    (hlower : 49 * k / 50 < v) (hupper : v ≤ 2 + 8 * V / (P / 5)) : False := by
  have h := interval_packing_bound_lt_half hP hk hV
  linarith

end TripleSelection
end Burning

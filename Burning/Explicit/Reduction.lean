module

public import Burning.Explicit.Targets
import Burning.GraphRealization

public section

namespace Burning

open Set
universe u

/-- The compactness argument preserves the rank of the finite cover. -/
theorem compact_explicit_of_finite (hfinite : FiniteExplicitTarget.{u}) :
    CompactExplicitTarget.{u} := by
  classical
  intro k hk X _ _ ne hX hL
  suffices ∀ t : Finset X, ∃ c : Fin k → X, ∀ x ∈ t, ∃ j, dist (c j) x ≤ (j.val : ℝ) + 1/2 by
    obtain ⟨c, hc⟩ := compact_cover (fun j : Fin k => (j.val : ℝ) + 1/2) this
    exact ⟨c, fun _ => mem_univ _, fun x _ => hc x⟩
  intro t
  let a := Classical.choice ne
  let s := insert a t
  let x : Fin s.card → X := fun i => (s.equivFin.symm i).val
  have sub : ∀ y ∈ s, y ∈ span x := by
    intro y hy
    let i := s.equivFin ⟨y, hy⟩
    have xi : x i = y := by simp [x, i]
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i, by simp [xi]⟩⟩
  have hp : Piece (span x) k :=
    ⟨⟨a, sub a (Finset.mem_insert_self _ _)⟩, ⟨_, x, rfl⟩,
      fun n y _ => hL n y fun _ => mem_univ _⟩
  obtain ⟨c, _, hc⟩ := hfinite k hk hX _ hp
  exact ⟨c, fun y hy => hc y (sub y (Finset.mem_insert_of_mem hy))⟩

/-- The strict bound on graph order puts the ceiling of its square root in range. -/
theorem explicit_rank_le_ceil_sqrt {n : ℕ} (hn : (10^87 - 1)^2 < n) :
    10^87 ≤ ⌈Real.sqrt n⌉₊ := by
  let k := ⌈Real.sqrt n⌉₊
  have hkR : Real.sqrt n ≤ (k : ℝ) := Nat.le_ceil _
  have hs : n ≤ k^2 := by exact_mod_cast (Real.sqrt_le_iff.mp hkR).2
  by_contra! h
  have hprev : k ≤ 10^87 - 1 := Nat.le_sub_one_of_lt h
  exact hn.not_ge (hs.trans (Nat.pow_le_pow_left hprev 2))

/-- Stretch a spanning tree and round the covering centres to vertices. -/
theorem graph_explicit_of_compact (ht : CompactExplicitTarget.{0}) :
    GraphExplicitTarget := by
  intro V inst G hG hn
  let k := ⌈Real.sqrt (Fintype.card V)⌉₊
  have hk : 10^87 ≤ k := explicit_rank_le_ceil_sqrt hn
  have h₂ : 2 ≤ k := (by norm_num : 2 ≤ 10^87).trans hk
  have hkR : Real.sqrt (Fintype.card V) ≤ (k : ℝ) := Nat.le_ceil _
  have hs : Fintype.card V ≤ k^2 := by exact_mod_cast (Real.sqrt_le_iff.mp hkR).2
  obtain ⟨T, htg, htree⟩ := hG.exists_isTree_le
  obtain ⟨hc, he⟩ := SimpleGraph.isTree_iff_connected_and_card.mp htree
  rw [Nat.card_eq_fintype_card (α := V)] at he
  have hedges : (Nat.card T.edgeSet : ℝ) ≤ (k : ℝ)^2 - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast he.le.trans hs
  have hp : 0 < (k : ℝ)^2 - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h₂
    nlinarith
  let a := (k : ℝ)^2 / ((k : ℝ)^2 - 1)
  have ha : 1 < a := (one_lt_div hp).mpr (by linarith)
  have hprod : a * (Nat.card T.edgeSet : ℝ) ≤ (k : ℝ)^2 := calc
    _ ≤ a * ((k : ℝ)^2 - 1) := mul_le_mul_of_nonneg_left hedges (by linarith)
    _ = _ := div_mul_cancel₀ _ (ne_of_gt hp)
  obtain ⟨X, metric, hcompact, ne, hX, hL, f, hdist, hnear₀⟩ := realization T htree a ha
  obtain ⟨x, _, hx⟩ := ht k hk X hX (fun n y hy => (hL n y hy).trans hprod)
  choose near hnear using hnear₀
  have hw : ∃ seq : Fin k → V, Ignitions G seq := by
    refine ⟨fun i => near (x i.rev), ?_⟩
    intro v
    obtain ⟨j, hj⟩ := hx (f v) (mem_univ _)
    refine ⟨j.rev, hG _ _, ?_⟩
    simp only [Fin.rev_rev, Fin.val_rev]
    have hD : T.dist (near (x j)) v ≤ j.val := by
      apply round_center a ha
      rw [← hdist]
      exact (dist_triangle ..).trans (add_le_add (hnear _) hj)
    have hm := (hc (near (x j)) v).dist_anti htg
    omega
  exact Nat.sInf_le (s := {n | ∃ seq : Fin n → V, Ignitions G seq}) hw

end Burning

module

public import Burning.Roadmap

public section

namespace Burning

variable {V : Type*} (G : SimpleGraph V)

/-- Lighting each vertex in its own round gives a finite admissible sequence. -/
theorem exists_ignitions_card [Fintype V] :
    ∃ x : Fin (Fintype.card V) → V, Ignitions G x := by
  let e := Fintype.equivFin V
  refine ⟨e.symm, fun v => ⟨e v, ?_, ?_⟩⟩
  · rw [e.symm_apply_apply]
  · simpa only [e.symm_apply_apply, SimpleGraph.dist_self, zero_add] using (e v).isLt

/-- An admissible sequence remains admissible if extra rounds are appended. -/
theorem ignitions_extend [Nonempty V] {k n : ℕ} (hkn : k ≤ n)
    {x : Fin k → V} (hx : Ignitions G x) :
    ∃ y : Fin n → V, Ignitions G y := by
  let y (i : Fin n) : V :=
    if hi : i.val < k then x ⟨i.val, hi⟩ else Classical.choice ‹Nonempty V›
  refine ⟨y, ?_⟩
  intro v
  obtain ⟨i, hreach, hdist⟩ := hx v
  have heq : y (Fin.castLE hkn i) = x i := by
    simp [y, i.isLt]
  refine ⟨Fin.castLE hkn i, by rwa [heq], ?_⟩
  simpa only [heq, Fin.val_castLE] using hdist.trans_le hkn

/-- For a nonempty finite graph, the minimum is attained and a bound on it
is equivalent to a covering sequence of the indicated length. -/
theorem burningNumber_le_iff [Fintype V] [Nonempty V] (k : ℕ) :
    burningNumber G ≤ k ↔ ∃ x : Fin k → V, Ignitions G x := by
  constructor
  · intro hk
    have hex : {n | ∃ x : Fin n → V, Ignitions G x}.Nonempty :=
      ⟨_, exists_ignitions_card G⟩
    obtain ⟨x, hx⟩ := Nat.sInf_mem hex
    exact ignitions_extend G hk hx
  · exact fun h => Nat.sInf_le (s := {n | ∃ x : Fin n → V, Ignitions G x}) h

/-- The round-indexed convention is equivalent to covering a connected
graph by one ball of each natural radius from zero to (k-1). -/
theorem burningNumber_le_iff_labelled_balls [Fintype V] (hG : G.Connected) (k : ℕ) :
    burningNumber G ≤ k ↔ ∃ c : Fin k → V, ∀ v, ∃ j, G.dist (c j) v ≤ j.val := by
  let : Nonempty V := hG.nonempty
  rw [burningNumber_le_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.rev, fun v => ?_⟩
    obtain ⟨i, _, hi⟩ := hx v
    refine ⟨i.rev, ?_⟩
    simp only [Fin.rev_rev, Fin.val_rev]
    omega
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i.rev, fun v => ?_⟩
    obtain ⟨j, hj⟩ := hc v
    refine ⟨j.rev, hG _ _, ?_⟩
    simp only [Fin.rev_rev, Fin.val_rev]
    omega

end Burning

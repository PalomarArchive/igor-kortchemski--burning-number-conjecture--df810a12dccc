module

public import Burning.Roadmap

public section

namespace Burning

open Set

variable {X : Type*} [MetricSpace X]

/-- Points in the two finite sets are already separated internally. If every
cross-distance factors through the attachment point, at most one point
needs to be deleted to obtain a separated set in the union. -/
theorem merge_separated (p : X) (s t : Finset X) {δ : ℝ} (hδ : 0 < δ)
    (hs : (s : Set X).Pairwise fun x y => δ ≤ dist x y)
    (ht : (t : Set X).Pairwise fun x y => δ ≤ dist x y)
    (hcross : ∀ x ∈ s, ∀ y ∈ t, dist x y = dist p x + dist p y) :
    ∃ u : Finset X, (∀ x ∈ u, x ∈ s ∨ x ∈ t) ∧
      (u : Set X).Pairwise (fun x y => δ ≤ dist x y) ∧ s.card + t.card ≤ u.card + 1 := by
  classical
  by_cases hsne : s.Nonempty
  · by_cases htne : t.Nonempty
    · obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image s (dist p) hsne
      obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image t (dist p) htne
      have oneSide (A B : Finset X) (a₀ b₀ : X)
          (ha₀ : a₀ ∈ A)
          (haMin : ∀ x ∈ A, dist p a₀ ≤ dist p x)
          (hbMin : ∀ y ∈ B, dist p b₀ ≤ dist p y)
          (hle : dist p a₀ ≤ dist p b₀)
          (hA : (A : Set X).Pairwise fun x y => δ ≤ dist x y)
          (hB : (B : Set X).Pairwise fun x y => δ ≤ dist x y)
          (hAB : ∀ x ∈ A, ∀ y ∈ B, dist x y = dist p x + dist p y) :
          ∃ U : Finset X, (∀ x ∈ U, x ∈ A ∨ x ∈ B) ∧
            (U : Set X).Pairwise (fun x y => δ ≤ dist x y) ∧
            A.card + B.card ≤ U.card + 1 := by
        let A' := if δ ≤ dist p a₀ + dist p b₀ then A else A.erase a₀
        have hsub : A' ⊆ A := by
          intro x hx
          by_cases h : δ ≤ dist p a₀ + dist p b₀
          · simpa only [A', ite_eq_left h] using hx
          · have := Finset.mem_erase.mp (by simpa only [A', ite_eq_right h] using hx :
                x ∈ A.erase a₀)
            exact this.2
        have hsep : ∀ x ∈ A', ∀ y ∈ B, δ ≤ dist x y := by
          intro x hx y hy
          rw [hAB x (hsub hx) y hy]
          by_cases h : δ ≤ dist p a₀ + dist p b₀
          · exact h.trans (add_le_add (haMin x (hsub hx)) (hbMin y hy))
          · have hx' : x ≠ a₀ := (Finset.mem_erase.mp
                (by simpa only [A', ite_eq_right h] using hx : x ∈ A.erase a₀)).1
            have hdist : δ ≤ dist x a₀ := hA (hsub hx) ha₀ hx'
            have htriangle := dist_triangle x p a₀
            rw [dist_comm x p] at htriangle
            linarith [hbMin y hy]
        have hdisj : Disjoint A' B := Finset.disjoint_left.mpr fun x hx hxB => by
          have h := hsep x hx x hxB
          rw [dist_self] at h
          exact (not_le_of_gt hδ) h
        have hcard : A.card ≤ A'.card + 1 := by
          by_cases h : δ ≤ dist p a₀ + dist p b₀
          · simp only [A', ite_eq_left h]; omega
          · simp only [A', ite_eq_right h, Finset.card_erase_add_one ha₀, le_refl]
        refine ⟨A' ∪ B, ?_, ?_, ?_⟩
        · intro x hx
          exact (Finset.mem_union.mp hx).imp (fun h => hsub h) id
        · intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hx | hx <;>
            rcases Finset.mem_union.mp hy with hy | hy
          · exact hA (hsub hx) (hsub hy) hxy
          · exact hsep x hx y hy
          · rw [dist_comm]; exact hsep y hy x hx
          · exact hB hx hy hxy
        · rw [Finset.card_union_of_disjoint hdisj]; omega
      rcases le_total (dist p a) (dist p b) with hab | hba
      · exact oneSide s t a b ha hamin hbmin hab hs ht hcross
      · obtain ⟨u, hu, hsep, hcard⟩ := oneSide t s b a hb hbmin hamin hba ht hs
          (by
            intro y hy x hx
            rw [dist_comm y x, hcross x hx y hy, add_comm])
        exact ⟨u, fun x hx => (hu x hx).symm, hsep, by simpa only [Nat.add_comm t.card s.card] using hcard⟩
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp htne
      subst t
      exact ⟨s, fun _ hx => Or.inl hx, hs, by simp⟩
  · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsne
    subst s
    exact ⟨t, fun _ hx => Or.inr hx, ht, by simp⟩

end Burning

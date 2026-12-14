module

public import Burning.FewSweepRuns
public import Burning.Geometry.FewCertificate

public section

namespace Burning

open Finset Set Metric SweepOverlap
open ShallowDiameter ShallowDiameter.SweepRun

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
variable {S : Set X} {D k H : ℝ} (A : ShallowDiameter (ι := ι) S D H)

/-- The state before any left sweep, or when restarting from the other end. -/
@[expose] def startFront (s : Finset ι) (used : Finset ℕ) : SweepState ι := ⟨0, s, used⟩

/-- The two high sweeps with their corrected frontiers, their stops and stock usage. -/
structure TwoHighSweeps (B : ShallowDiameterBudget A) (stock earlier : Finset ℕ) (L R : ℝ) where
  leftState : SweepState ι
  rightState : SweepState ι
  leftRun : SweepRun A D k k (2 * k) (startFront Finset.univ earlier) leftState
  rightRun : SweepRun A.reverse (D - leftState.front) k k (2 * k)
    (startFront leftState.remaining leftState.used) rightState
  left_stop : L + H ≤ leftState.front ∨ D - leftState.front < 2 * k
  right_stop : R + H ≤ rightState.front ∨ D - leftState.front - rightState.front < 2 * k
  left_starts : ∀ j ∈ leftRun.labels, leftRun.starts j < L + H
  right_starts : ∀ j ∈ rightRun.labels, rightRun.starts j < R + H
  used_subset : leftRun.labels ∪ rightRun.labels ⊆ stock \ earlier
  used_width_le : ∑ j ∈ leftRun.labels ∪ rightRun.labels, oddWidth j ≤
    2 * D / 3 + 5 * k + 2 * H * (leftRun.labels ∪ rightRun.labels).card

namespace TwoHighSweeps

variable {A} {B : ShallowDiameterBudget A} {stock earlier : Finset ℕ} {L R : ℝ}

@[simp] theorem disjoint_runs (P : TwoHighSweeps (k := k) A B stock earlier L R) :
    Disjoint P.leftRun.labels P.rightRun.labels := Finset.disjoint_left.mpr fun j hl hr =>
  Finset.disjoint_left.mp P.rightRun.fresh
    (by rw [P.leftRun.final_used]; exact Finset.mem_union_right _ hl) hr

/-- The spent high labels are exactly the labels of the two runs. -/
theorem right_used (P : TwoHighSweeps (k := k) A B stock earlier L R) :
    P.rightState.used = earlier ∪ (P.leftRun.labels ∪ P.rightRun.labels) := by
  calc
    P.rightState.used = P.leftState.used ∪ P.rightRun.labels := P.rightRun.final_used
    _ = (earlier ∪ P.leftRun.labels) ∪ P.rightRun.labels :=
      congrArg (· ∪ P.rightRun.labels) P.leftRun.final_used
    _ = _ := Finset.union_assoc _ _ _

end TwoHighSweeps

/-- Given the global high-label availability estimate, perform both runs on a
component without reusing labels from earlier components. -/
theorem exists_two_high_sweeps (B : ShallowDiameterBudget A) (stock earlier : Finset ℕ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hLR : L + R = 2 * D / 3)
    (hk : 0 < k) (hH : 0 ≤ H) (hHk : 2 * H ≤ k)
    (hwidth : ∀ j ∈ stock, oddWidth j ∈ Icc k (2 * k))
    (hstock : ∀ taken : Finset ℕ, taken ⊆ stock \ earlier →
      (∑ j ∈ taken, oddWidth j) ≤ 2 * D / 3 + 5 * k + 2 * H * taken.card →
      k / 30 ≤ (stock \ (earlier ∪ taken)).card) :
    Nonempty (TwoHighSweeps (k := k) A B stock earlier L R) := by
  let s := startFront (Finset.univ : Finset ι) earlier
  have hleft (i : ι) (_ : i ∈ s.remaining) : 0 ≤ A.toShallowSweepFamily.leftEndpoint i :=
    sub_nonneg.mpr (B.height_le_left i)
  obtain ⟨t, P, hp_stop, hp_front, hp_stock, hp_starts⟩ :=
    exists_cutoff_run (A := A) (d := D) (target := L + H) (margin := 2 * k)
      s stock hk hH le_rfl le_rfl le_rfl B.diameter_nonneg hleft hwidth (by
        intro t P hPs htf _
        have hst : P.labels ⊆ stock \ earlier := by
          intro j hj
          exact Finset.mem_sdiff.mpr ⟨hPs hj, fun hj' => Finset.disjoint_left.mp P.fresh hj' hj⟩
        have hs := P.sum_widths_le
        change (∑ j ∈ P.labels, oddWidth j) ≤ t.front - 0 + 2 * H * P.labels.card at hs
        have hh : (∑ j ∈ P.labels, oddWidth j) ≤ 2 * D / 3 + 5 * k + 2 * H * P.labels.card := by
          linarith
        rw [P.final_used]
        exact hstock _ hst hh)
  have hpt : t.front ≤ L + H + 2 * k := hp_front.trans_eq
    (max_eq_right (by change 0 ≤ L + H + 2 * k; linarith))
  have hsR0 : 0 ≤ D - t.front := sub_nonneg.mpr P.final_le_right
  let r := startFront t.remaining t.used
  have hright (i : ι) (_ : i ∈ r.remaining) : 0 ≤ A.reverse.toShallowSweepFamily.leftEndpoint i := by
    rw [reverse_leftEndpoint]
    change 0 ≤ D - (A.position i + A.height i)
    linarith [B.height_le_right i]
  have hPstock : P.labels ⊆ stock \ earlier := by
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨hp_stock hj, fun hj' => Finset.disjoint_left.mp P.fresh hj' hj⟩
  have hQstock (u : SweepState ι) (Q : SweepRun A.reverse (D - t.front) k k (2 * k) r u)
      (hq : Q.labels ⊆ stock) : P.labels ∪ Q.labels ⊆ stock \ earlier := by
    apply Finset.union_subset hPstock
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨hq hj, ?_⟩
    intro hj'
    apply Finset.disjoint_left.mp Q.fresh _ hj
    change j ∈ t.used
    rw [P.final_used]
    exact Finset.mem_union_left _ hj'
  have hdis (u : SweepState ι) (Q : SweepRun A.reverse (D - t.front) k k (2 * k) r u) :
      Disjoint P.labels Q.labels := Finset.disjoint_left.mpr fun j hp hq =>
    Finset.disjoint_left.mp Q.fresh (by
      change j ∈ t.used
      rw [P.final_used]
      exact Finset.mem_union_right _ hp) hq
  have hwidth2 (u : SweepState ι) (Q : SweepRun A.reverse (D - t.front) k k (2 * k) r u)
      (hu : u.front ≤ R + H + 2 * k) :
      ∑ j ∈ P.labels ∪ Q.labels, oddWidth j ≤ 2 * D / 3 + 5 * k +
        2 * H * (P.labels ∪ Q.labels).card := by
    rw [Finset.sum_union (hdis u Q), Finset.card_union_of_disjoint (hdis u Q), Nat.cast_add]
    have hp := P.sum_widths_le
    have hq := Q.sum_widths_le
    change (∑ j ∈ P.labels, oddWidth j) ≤ t.front - 0 + 2 * H * P.labels.card at hp
    change (∑ j ∈ Q.labels, oddWidth j) ≤ u.front - 0 + 2 * H * Q.labels.card at hq
    linarith
  obtain ⟨u, Q, hq_stop, hq_front, hq_stock, hq_starts⟩ :=
    exists_cutoff_run (A := A.reverse) (d := D - t.front) (target := R + H) (margin := 2 * k)
      r stock hk hH le_rfl le_rfl (sub_le_self _ (show 0 ≤ t.front from P.lower_le_upper)) hsR0 hright hwidth (by
        intro u Q hqs huf _
        have he : u.used = earlier ∪ (P.labels ∪ Q.labels) := by
          calc
            u.used = t.used ∪ Q.labels := Q.final_used
            _ = (earlier ∪ P.labels) ∪ Q.labels := congrArg (· ∪ Q.labels) P.final_used
            _ = _ := Finset.union_assoc _ _ _
        rw [he]
        exact hstock _ (hQstock u Q hqs) (hwidth2 u Q (by linarith)))
  have huf : u.front ≤ R + H + 2 * k := hq_front.trans_eq
    (max_eq_right (by change 0 ≤ R + H + 2 * k; linarith))
  exact ⟨⟨t, u, P, Q, hp_stop, hq_stop, hp_starts, hq_starts, hQstock u Q hq_stock,
    hwidth2 u Q huf⟩⟩

end Burning

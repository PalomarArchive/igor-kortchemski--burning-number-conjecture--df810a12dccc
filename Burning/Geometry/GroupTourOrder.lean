module

public import Burning.Geometry.Tour
public import Burning.Widths
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate

public section

namespace Burning

open Set Metric
open scoped BigOperators

/-- The intervals which actually contain a tagged visit.  Their subtype is
thus an indexing of the nonempty fibres of `group`. -/
abbrev NonemptyTourGroups {n G : ℕ} (group : Fin n → Fin G) :=
  {g // ∃ i, group i = g}

/-- One nonempty fibre of a partition of tagged visits. -/
abbrev TourGroup {n G : ℕ} (group : Fin n → Fin G)
    (g : NonemptyTourGroups group) := {i // group i = g}

noncomputable instance {n G : ℕ} (group : Fin n → Fin G) :
    Fintype (NonemptyTourGroups group) :=
  Fintype.ofFinite _

/-- There are at most as many nonempty groups as interval indices. -/
theorem card_nonemptyTourGroups_le {n G : ℕ} (group : Fin n → Fin G) :
    Fintype.card (NonemptyTourGroups group) ≤ G :=
  by simpa using
    (Fintype.card_subtype_le (fun g : Fin G => ∃ i, group i = g))

/-- Every fibre indexed by `NonemptyTourGroups` is nonempty. -/
theorem tourGroup_nonempty {n G : ℕ} {group : Fin n → Fin G}
    (g : NonemptyTourGroups group) : Nonempty (TourGroup group g) := by
  obtain ⟨i, hi⟩ := g.property
  exact ⟨⟨i, hi⟩⟩

/-- Partition tagged visits of a closed tour into consecutive time intervals
of length `k / 2`.  The last interval is closed at its upper endpoint, so a
visit at time `4 * Δ` is included without adding another group. -/
theorem exists_tour_time_partition {X : Type*} [MetricSpace X]
    {S : Set X} {T Δ k : ℝ} {root : X} {n : ℕ}
    (_w : TimedTreeTour S T root) (hΔ : 0 < Δ) (hk : 0 < k)
    (hT : T ≤ 4 * Δ) (time : Fin n → ℝ)
    (htime : ∀ i, time i ∈ Icc 0 T) :
    ∃ group : Fin n → Fin ⌈8 * Δ / k⌉₊, ∀ i,
      (group i : ℝ) * (k / 2) ≤ time i ∧
      time i ≤ ((group i : ℝ) + 1) * (k / 2) := by
  let G := ⌈8 * Δ / k⌉₊
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hG : 0 < G := Nat.ceil_pos.mpr (div_pos (by positivity) hk')
  have hceil : 8 * Δ / k ≤ (G : ℝ) := Nat.le_ceil _
  have hbudget : 4 * Δ ≤ (G : ℝ) * (k / 2) := by
    have h := mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ k / 2)
    calc
      4 * Δ = (8 * Δ / k) * (k / 2) := by field_simp; ring
      _ ≤ (G : ℝ) * (k / 2) := h
  have hex (i : Fin n) : ∃ b : ℕ, b < G ∧
      time i ≤ (b + 1 : ℝ) * (k / 2) := by
    refine ⟨G - 1, Nat.sub_lt hG (by omega), ?_⟩
    have hi := (htime i).2.trans hT
    simpa only [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hG)),
      Nat.cast_one, sub_add_cancel] using hi.trans hbudget
  let group : Fin n → Fin G := fun i => ⟨Nat.find (hex i), (Nat.find_spec (hex i)).1⟩
  refine ⟨group, fun i => ⟨?_, (Nat.find_spec (hex i)).2⟩⟩
  cases hfind : Nat.find (hex i) with
  | zero =>
      change (Nat.find (hex i) : ℝ) * (k / 2) ≤ time i
      rw [hfind]
      simpa using (htime i).1
  | succ m =>
      have hmfind : m < Nat.find (hex i) := by omega
      have hnot := Nat.find_min (hex i) hmfind
      have htimeNot : ¬time i ≤ (m + 1 : ℝ) * (k / 2) := by
        intro hi
        exact hnot ⟨by have := (Nat.find_spec (hex i)).1; omega, hi⟩
      change (Nat.find (hex i) : ℝ) * (k / 2) ≤ time i
      rw [hfind]
      simpa only [Nat.cast_succ] using le_of_lt (lt_of_not_ge htimeNot)

/-- On a retraced interval, some cyclic rotation of increasingly timed
visits has the required prefix-distance bounds.  The index zero is the
leader, and the `j`-th bound is stated with zero-based `j`. -/
private theorem exists_cyclic_interval_order {X : Type*} [MetricSpace X]
    {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root)
    {v : ℕ} (hv : 0 < v) (k a b : ℝ) (hbk : 2 * (b - a) ≤ k)
    (time : Fin v → ℝ) (hmono : Monotone time) (htime : ∀ i, time i ∈ Icc a b) :
    ∃ start ≤ v, ∀ j : Fin v,
      dist (w.walk (time ⟨start % v, Nat.mod_lt _ hv⟩))
        (w.walk (time ⟨(start + j.val) % v, Nat.mod_lt _ hv⟩)) ≤
          (j.val : ℝ) * (k / v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  let cyc (i : ℕ) : Fin (m + 1) := ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩
  let point (i : ℕ) := w.walk (time (cyc i))
  let gap (i : ℕ) := dist (point i) (point (i + 1))
  have hcyc (i : ℕ) : (cyc i).val = i % (m + 1) := rfl
  have hgap (i : Fin m) : gap i.val =
      dist (w.walk (time i.castSucc)) (w.walk (time i.succ)) := by
    have h₀ : cyc i.val = i.castSucc := by
      apply Fin.ext
      simp only [hcyc, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    have h₁ : cyc (i.val + 1) = i.succ := by
      apply Fin.ext
      simp only [hcyc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by omega)
    change dist (w.walk (time (cyc i.val))) (w.walk (time (cyc (i.val + 1)))) = _
    rw [h₀, h₁]
  have hgapLast : gap m = dist (w.walk (time (Fin.last m))) (w.walk (time 0)) := by
    have h₀ : cyc m = Fin.last m := by
      apply Fin.ext
      simp only [hcyc, Fin.val_last]
      exact Nat.mod_eq_of_lt (by omega)
    have h₁ : cyc (m + 1) = 0 := by
      apply Fin.ext
      simp only [hcyc, Fin.val_zero]
      exact Nat.mod_self _
    change dist (w.walk (time (cyc m))) (w.walk (time (cyc (m + 1)))) = _
    rw [h₀, h₁]
  have hfirst := htime 0
  have hlast := htime (Fin.last m)
  have hordinary := w.sum_visit_gaps_le time hmono
  have hlastb := w.dist_le_elapsed hlast.2
  have hab := w.dist_le_elapsed (hfirst.1.trans hfirst.2)
  have haf := w.dist_le_elapsed hfirst.1
  have hwrap : dist (w.walk (time (Fin.last m))) (w.walk (time 0)) ≤
      2 * (b - a) + (time 0 - time (Fin.last m)) := by
    calc
      _ ≤ dist (w.walk (time (Fin.last m))) (w.walk b) +
          dist (w.walk b) (w.walk (time 0)) := dist_triangle _ _ _
      _ ≤ dist (w.walk (time (Fin.last m))) (w.walk b) +
          (dist (w.walk b) (w.walk a) + dist (w.walk a) (w.walk (time 0))) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ ≤ _ := by
        rw [dist_comm (w.walk b) (w.walk a)]
        linarith
  have htotal : ∑ i ∈ Finset.range (m + 1), gap i ≤ k := by
    rw [← Fin.sum_univ_eq_sum_range gap (m + 1), Fin.sum_univ_castSucc]
    have heq : (∑ i : Fin m, gap i.val) =
        ∑ i : Fin m, dist (w.walk (time i.castSucc)) (w.walk (time i.succ)) := by
      exact Finset.sum_congr rfl fun i _ => hgap i
    change (∑ i : Fin m, gap i.val) + gap m ≤ k
    rw [heq, hgapLast]
    exact (add_le_add hordinary hwrap).trans (by linarith)

  have hpointMod (i : ℕ) : point (i % (m + 1)) = point i := by
    dsimp only [point]
    apply congrArg (fun j : Fin (m + 1) => w.walk (time j))
    apply Fin.ext
    exact Nat.mod_mod _ _
  have hpointNextMod (i : ℕ) : point ((i % (m + 1)) + 1) = point (i + 1) := by
    dsimp only [point]
    apply congrArg (fun j : Fin (m + 1) => w.walk (time j))
    apply Fin.ext
    exact Nat.mod_add_mod _ _ _
  have hgapMod (i : ℕ) : gap (i % (m + 1)) = gap i := by
    dsimp only [gap]
    rw [hpointMod, hpointNextMod]
  obtain ⟨start, hstart, hprefix⟩ :=
    exists_rotation_prefix_sum_le (by omega) gap k htotal
  have hdist (t : ℕ) : dist (point start) (point (start + t)) ≤
      ∑ i ∈ Finset.range t, gap (start + i) := by
    induction t with
    | zero => simp [point]
    | succ t ih =>
        rw [Finset.sum_range_succ]
        calc
          dist (point start) (point (start + (t + 1))) ≤
              dist (point start) (point (start + t)) +
                dist (point (start + t)) (point (start + t + 1)) := dist_triangle _ _ _
          _ ≤ _ := by simpa only [gap, Nat.add_assoc] using add_le_add_left ih _
  refine ⟨start, hstart, fun j => ?_⟩
  apply (hdist j.val).trans
  simpa only [hgapMod] using hprefix j.val j.isLt.le

/-- A nonempty finite family of distinctly timed visits, all in one
interval, has a cyclic ordering by a leader with the `§7.7` distance
bounds. -/
theorem exists_ordered_visit_fibre {X ι : Type*} [MetricSpace X]
    [Fintype ι] [Nonempty ι] {S : Set X} {T : ℝ} {root : X}
    (w : TimedTreeTour S T root) (k a b : ℝ) (hbk : 2 * (b - a) ≤ k)
    (time : ι → ℝ) (hinj : Function.Injective time)
    (htime : ∀ i, time i ∈ Icc a b) :
    ∃ order : Fin (Fintype.card ι) ≃ ι, ∀ j,
      dist (w.walk (time (order 0))) (w.walk (time (order j))) ≤
        (j.val : ℝ) * (k / Fintype.card ι) := by
  let _ : LinearOrder ι := LinearOrder.lift' time hinj
  let sorted₀ : Fin (Fintype.card ι) ≃o (Finset.univ : Finset ι) :=
    Finset.orderIsoOfFin Finset.univ (by simp)
  let sorted : Fin (Fintype.card ι) ≃ ι :=
    sorted₀.toEquiv.trans (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _)
  let τ (j : Fin (Fintype.card ι)) := time (sorted j)
  have hmono : Monotone τ := by
    intro i j hij
    exact sorted₀.monotone hij
  have hτ (j : Fin (Fintype.card ι)) : τ j ∈ Icc a b := htime (sorted j)
  obtain ⟨start, hstart, hbound⟩ := exists_cyclic_interval_order w
    (Fintype.card_pos (α := ι)) k a b hbk τ hmono hτ
  let cyc (i : ℕ) : Fin (Fintype.card ι) :=
    ⟨i % Fintype.card ι, Nat.mod_lt _ Fintype.card_pos⟩
  let order : Fin (Fintype.card ι) ≃ ι := (finCycle (cyc start)).trans sorted
  have horder (j : Fin (Fintype.card ι)) : order j = sorted (cyc (start + j.val)) := by
    change sorted (j + cyc start) = sorted (cyc (start + j.val))
    congr 1
    apply Fin.ext
    change (j.val + start % Fintype.card ι) % Fintype.card ι =
      (start + j.val) % Fintype.card ι
    rw [Nat.add_mod_mod, Nat.add_comm]
  refine ⟨order, fun j => ?_⟩
  have hpoint (r : Fin (Fintype.card ι)) :
      w.walk (time (order r)) = w.walk (τ (cyc (start + r.val))) := by
    rw [horder]
  rw [hpoint 0, hpoint j]
  simpa only [cyc, Fin.val_zero, Nat.add_zero] using hbound j

/-- The actual partition and ordering used in `§7.7`.  Distinct tags are
assigned to fibres of time intervals of length `k / 2`.  Only nonempty
fibres are named, their number is at most `⌈8Δ/k⌉₊`, and every fibre comes
with its retraced timed tour and a bijective leader-first ordering. -/
theorem exists_ordered_tour_partition {X : Type*} [MetricSpace X]
    {S : Set X} {T Δ k : ℝ} {root : X} {n : ℕ}
    (w : TimedTreeTour S T root) (hΔ : 0 < Δ) (hk : 0 < k)
    (hT : T ≤ 4 * Δ) (time : Fin n → ℝ) (hinj : Function.Injective time)
    (htime : ∀ i, time i ∈ Icc 0 T) :
    ∃ group : Fin n → Fin ⌈8 * Δ / k⌉₊,
      (∀ i, (group i : ℝ) * (k / 2) ≤ time i ∧
        time i ≤ ((group i : ℝ) + 1) * (k / 2)) ∧
      Fintype.card (NonemptyTourGroups group) ≤ ⌈8 * Δ / k⌉₊ ∧
      ∀ g : NonemptyTourGroups group,
        let _ : Nonempty (TourGroup group g) := tourGroup_nonempty g
        let a := (g.val.val : ℝ) * (k / 2)
        let b := ((g.val.val : ℝ) + 1) * (k / 2)
        ∃ _retraced : TimedTreeTour (w.walk '' Icc a b) (2 * (b - a)) (w.walk a),
          2 * (b - a) ≤ k ∧
          ∃ order : Fin (Fintype.card (TourGroup group g)) ≃ TourGroup group g,
            ∀ j, dist (w.walk (time (order 0))) (w.walk (time (order j))) ≤
              (j.val : ℝ) * (k / Fintype.card (TourGroup group g)) := by
  obtain ⟨group, hgroup⟩ := exists_tour_time_partition w hΔ hk hT time htime
  refine ⟨group, hgroup, card_nonemptyTourGroups_le group, fun g => ?_⟩
  let a := (g.val.val : ℝ) * (k / 2)
  let b := ((g.val.val : ℝ) + 1) * (k / 2)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hab : a ≤ b := by
    have hg : (0 : ℝ) ≤ g.val.val * (k / 2) := by positivity
    have hk2 : (0 : ℝ) ≤ k / 2 := by positivity
    dsimp only [a, b]
    nlinarith only [hg, hk2]
  have hlength : 2 * (b - a) ≤ k := by
    dsimp only [a, b]
    ring_nf
    exact le_rfl
  let _ : Nonempty (TourGroup group g) := tourGroup_nonempty g
  have hfibre (i : TourGroup group g) : time i.val ∈ Icc a b := by
    have hi := hgroup i.val
    rw [i.property] at hi
    exact hi
  obtain ⟨retraced⟩ := TimedTreeTour.retrace w.unitSpeed hab
  obtain ⟨order, horder⟩ := exists_ordered_visit_fibre w k a b hlength
    (fun i : TourGroup group g => time i.val)
    (fun _ _ h => Subtype.ext (hinj h)) hfibre
  exact ⟨retraced, hlength, order, horder⟩

end Burning

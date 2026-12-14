module

public import Burning.FiniteGeometry
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

public section

namespace Burning

open Finset
open scoped BigOperators

/-- Distinct labels can meet all requests when each requested size has at least as many
available labels above it as there are requests above it. This is the matching step
after the tail-count estimate in §4.2. -/
theorem exists_label_assignment_of_tail_counts
    {ι κ α : Type*} [Fintype ι] [LinearOrder α]
    (required : ι → α) (offered : κ → α) (available : Finset κ)
    (tail : ∀ i, (Finset.univ.filter fun j => required i ≤ required j).card ≤
      (available.filter fun j => required i ≤ offered j).card) :
    ∃ assign : ι ↪ κ, ∀ i, assign i ∈ available ∧ required i ≤ offered (assign i) := by
  classical
  let choices (i : ι) := available.filter fun j => required i ≤ offered j
  have hall (s : Finset ι) : s.card ≤ (s.biUnion choices).card := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image required h
    have hsub : s ⊆ Finset.univ.filter (fun j => required i ≤ required j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hmin j hj⟩
    have hchoices : choices i ⊆ s.biUnion choices :=
      fun j hj => mem_biUnion.mpr ⟨i, hi, hj⟩
    exact (card_le_card hsub).trans ((tail i).trans (card_le_card hchoices))
  obtain ⟨assign, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  exact ⟨⟨assign, hinj⟩, fun i => mem_filter.mp (hmem i)⟩

/-- A cover with distinct allocated labels extends to a cover using the whole label set. -/
theorem covers_of_radius_tail_counts
    {X ι : Type*} [MetricSpace X] [Fintype ι] {S : Set X} {k : ℕ}
    (hne : S.Nonempty) (centre : ι → X) (required : ι → ℝ)
    (hc : ∀ i, centre i ∈ S)
    (hcover : ∀ x ∈ S, ∃ i, dist (centre i) x ≤ required i)
    (tail : ∀ i, (Finset.univ.filter fun j => required i ≤ required j).card ≤
      (Finset.univ.filter fun j : Fin k => required i ≤ (j.val : ℝ) + 1 / 2).card) :
    Covers S k := by
  classical
  obtain ⟨assign, ha⟩ := exists_label_assignment_of_tail_counts required
    (fun j : Fin k => (j.val : ℝ) + 1 / 2) Finset.univ tail
  obtain ⟨base, hbase⟩ := hne
  let full (j : Fin k) : X :=
    if h : ∃ i, assign i = j then centre (Classical.choose h) else base
  have hfull (i : ι) : full (assign i) = centre i := by
    have h : ∃ h', assign h' = assign i := ⟨i, rfl⟩
    dsimp only [full]
    rw [dite_eq_left h, assign.injective (Classical.choose_spec h)]
  refine ⟨full, ?_, ?_⟩
  · intro j
    by_cases h : ∃ i, assign i = j
    · dsimp only [full]
      rw [dite_eq_left h]
      exact hc _
    · dsimp only [full]
      rwa [dite_eq_right h]
  · intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact ⟨assign i, by rw [hfull]; exact hi.trans (ha i).2⟩

/-- Integer labels above a nonnegative real cutoff lose at most one label to rounding. -/
theorem label_tail_card_lower_bound (k : ℕ) {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    (k : ℝ) - cutoff - 1 ≤
      ((Finset.univ.filter fun j : Fin k => cutoff ≤ (j.val : ℝ)).card : ℝ) := by
  let first := ⌈cutoff⌉₊
  have hfirst : cutoff ≤ (first : ℝ) := Nat.le_ceil cutoff
  have hround : (first : ℝ) < cutoff + 1 := Nat.ceil_lt_add_one hcutoff
  by_cases h : first ≤ k
  · let label : Fin (k - first) ↪ Fin k :=
      ⟨fun i => ⟨first + i.val, by have := i.isLt; omega⟩,
        fun i j heq => Fin.ext (by
          have he := congrArg Fin.val heq
          exact Nat.add_left_cancel he)⟩
    have hsub : Finset.univ.map label ⊆
        Finset.univ.filter (fun j : Fin k => cutoff ≤ (j.val : ℝ)) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst.trans (by
        change (first : ℝ) ≤ ((first + i.val : ℕ) : ℝ)
        exact_mod_cast Nat.le_add_right first i.val)⟩
    have hcard : k - first ≤
        (Finset.univ.filter fun j : Fin k => cutoff ≤ (j.val : ℝ)).card := by
      simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card hsub
    have hreal :
        ((k - first : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun j : Fin k => cutoff ≤ (j.val : ℝ)).card : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_sub h] at hreal
    linarith
  · have hcast : (k : ℝ) ≤ (first : ℝ) := by exact_mod_cast (show k ≤ first by omega)
    have hneg : (k : ℝ) - cutoff - 1 ≤ 0 := by linarith
    exact hneg.trans (Nat.cast_nonneg _)

/-- Convert a real-valued tail bound to a cover with the half-integer radii.
Integer labels already suffice for the matching in this estimate. -/
theorem covers_of_radius_budget
    {X ι : Type*} [MetricSpace X] [Fintype ι] {S : Set X} {k : ℕ}
    (hne : S.Nonempty) (centre : ι → X) (required : ι → ℝ)
    (hc : ∀ i, centre i ∈ S)
    (hcover : ∀ x ∈ S, ∃ i, dist (centre i) x ≤ required i)
    (hnonneg : ∀ i, 0 ≤ required i)
    (tail : ∀ i, ((Finset.univ.filter fun j => required i ≤ required j).card : ℝ) ≤
      (k : ℝ) - required i - 1) : Covers S k := by
  apply covers_of_radius_tail_counts hne centre required hc hcover
  intro i
  have hcount := (tail i).trans (label_tail_card_lower_bound k (hnonneg i))
  have hcard : (Finset.univ.filter fun j => required i ≤ required j).card ≤
      (Finset.univ.filter fun j : Fin k => required i ≤ (j.val : ℝ)).card := by
    exact_mod_cast hcount
  refine hcard.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨_, hj'⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩

/-- The final matching and enlargement step of the rounding argument.
Radii and net error are expressed in the metric divided by `k`. -/
theorem covers_of_normalized_radius_budget
    {X ι : Type*} [MetricSpace X] [Fintype ι] {S : Set X} {k : ℕ} {ζ : ℝ}
    (hk : 0 < k) (hζ : 0 ≤ ζ) (hslack : 1 ≤ 3 * (k : ℝ) * ζ)
    (hne : S.Nonempty) (centre : ι → X) (radius : ι → ℝ)
    (hc : ∀ i, centre i ∈ S) (hr : ∀ i, 0 ≤ radius i)
    (hnet : ∀ x ∈ S, ∃ (i : ι) (y : X),
      dist (centre i) y ≤ (k : ℝ) * radius i ∧ dist y x ≤ (k : ℝ) * ζ)
    (tail : ∀ i, ((Finset.univ.filter fun j => radius i ≤ radius j).card : ℝ) ≤
      (k : ℝ) * (1 - 6 * ζ - radius i + 2 * ζ)) :
    Covers S k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let required (i : ι) := (k : ℝ) * (radius i + ζ)
  refine covers_of_radius_budget hne centre required hc ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, y, hiy, hyx⟩ := hnet x hx
    refine ⟨i, (dist_triangle (centre i) y x).trans ?_⟩
    dsimp only [required]
    rw [mul_add]
    exact add_le_add hiy hyx
  · intro i
    dsimp only [required]
    positivity [hr i]
  · intro i
    have hfilter : Finset.univ.filter (fun j => required i ≤ required j) =
        Finset.univ.filter (fun j => radius i ≤ radius j) := by
      ext j
      simp [required, mul_le_mul_iff_right₀ hk']
    rw [hfilter]
    refine (tail i).trans ?_
    dsimp only [required]
    nlinarith only [hslack]

/-- The first `n` odd widths have total width `n^2`. -/
theorem sum_odd_widths (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1 : ℝ) = (n : ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem exists_square_interval {k : ℕ} (hk : 0 < k) {s : ℝ}
    (hs : 0 ≤ s) (hsk : s ≤ (k : ℝ)^2) :
    ∃ j : Fin k, (j.val : ℝ)^2 ≤ s ∧ s ≤ ((j.val : ℝ) + 1)^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction k with
  | zero =>
    exact ⟨0, by simpa using hs, by simpa using hsk⟩
  | succ k ih =>
    by_cases h : s ≤ ((k + 1 : ℕ) : ℝ)^2
    · obtain ⟨j, hj⟩ := ih (by omega) h
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last (k + 1), le_of_lt (lt_of_not_ge h), by
        simpa only [Fin.val_last, Nat.cast_succ] using hsk⟩

/-- An isometrically parametrized interval of length at most `k^2` is
covered by the prescribed `k` half-integer radii. -/
theorem covers_isometric_interval {X : Type*} [MetricSpace X] {k : ℕ} {L : ℝ}
    (hk : 0 < k) (hL : 0 ≤ L) (hLk : L ≤ (k : ℝ)^2)
    (path : Set.Icc (0 : ℝ) L → X) (iso : Isometry path) :
    Covers (Set.range path) k := by
  let midpoint (j : Fin k) := (j.val : ℝ)^2 + (j.val : ℝ) + 1 / 2
  let centre (j : Fin k) : Set.Icc (0 : ℝ) L :=
    ⟨min L (midpoint j), le_min hL (by dsimp [midpoint]; positivity), min_le_left _ _⟩
  refine ⟨fun j => path (centre j), fun j => ⟨centre j, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨j, hlo, hhi⟩ := exists_square_interval hk t.property.1 (t.property.2.trans hLk)
  refine ⟨j, ?_⟩
  rw [iso.dist_eq]
  change |min L (midpoint j) - t.val| ≤ (j.val : ℝ) + 1 / 2
  rw [abs_le]
  have hmid : t.val - ((j.val : ℝ) + 1 / 2) ≤ midpoint j := by
    dsimp [midpoint]
    linarith only [hhi, show ((j.val : ℝ) + 1)^2 =
      (j.val : ℝ)^2 + 2 * (j.val : ℝ) + 1 by ring]
  have hlow :
      t.val - ((j.val : ℝ) + 1 / 2) ≤ min L (midpoint j) :=
    le_min (by linarith only [t.property.2, Nat.cast_nonneg (α := ℝ) j.val]) hmid
  refine ⟨by linarith, ?_⟩
  have hupper := min_le_right L (midpoint j)
  dsimp only [midpoint] at hupper
  linarith only [hupper, hlo]

/-- The length of a covered interval is at most the sum of the ball widths. -/
theorem interval_length_le_of_covers {L : ℝ} {k : ℕ}
    (h : Covers (Set.Icc (0 : ℝ) L) k) : L ≤ (k : ℝ)^2 := by
  obtain ⟨centre, _, hcover⟩ := h
  let ball (j : Fin k) := Metric.closedBall (centre j) ((j.val : ℝ) + 1 / 2)
  have hsub : Set.Icc (0 : ℝ) L ⊆ ⋃ j, ball j := by
    intro x hx
    obtain ⟨j, hj⟩ := hcover x hx
    exact Set.mem_iUnion.mpr ⟨j, Metric.mem_closedBall.mpr (by rwa [dist_comm])⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ = MeasureTheory.volume (Set.Icc (0 : ℝ) L) := by simp [Real.volume_Icc]
    _ ≤ MeasureTheory.volume (⋃ j, ball j) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ j, MeasureTheory.volume (ball j) := by
      simpa only [tsum_fintype] using MeasureTheory.measure_iUnion_le (μ := MeasureTheory.volume) ball
    _ = ∑ j : Fin k, ENNReal.ofReal (2 * (j.val : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [ball, Real.volume_closedBall]
      congr 1
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * (i : ℝ) + 1) k).trans (sum_odd_widths k)

/-- For a nonnegative-length interval and a positive number of balls, the
prescribed radii suffice exactly at the stated length threshold. -/
theorem covers_interval_iff {L : ℝ} {k : ℕ} (hL : 0 ≤ L) (hk : 0 < k) :
    Covers (Set.Icc (0 : ℝ) L) k ↔ L ≤ (k : ℝ)^2 := by
  refine ⟨interval_length_le_of_covers, fun h => ?_⟩
  simpa only [Subtype.range_coe] using
    covers_isometric_interval hk hL h (fun x : Set.Icc (0 : ℝ) L => x.val) isometry_subtype_coe

/-- A cyclic list of gaps with nonpositive total has a rotation with all
prefix sums nonpositive. Starting at the end of the list denotes the same
rotation as starting at zero. -/
theorem exists_rotation_prefix_sum_nonpos {n : ℕ} (gap : ℕ → ℝ)
    (htotal : ∑ i ∈ Finset.range n, gap i ≤ 0) :
    ∃ start ≤ n, ∀ t ≤ n, ∑ i ∈ Finset.range t, gap ((start + i) % n) ≤ 0 := by
  let partialSum (t : ℕ) := ∑ i ∈ Finset.range t, gap i
  obtain ⟨start, hstart, hmax⟩ :=
    (Finset.range (n + 1)).exists_max_image partialSum ⟨0, mem_range.mpr (by omega)⟩
  have hstart' : start ≤ n := by
    have := mem_range.mp hstart
    omega
  refine ⟨start, hstart', fun t ht => ?_⟩
  have without_wrap (len : ℕ) (hlen : start + len ≤ n) :
      ∑ i ∈ Finset.range len, gap ((start + i) % n) =
        partialSum (start + len) - partialSum start := by
    calc
      _ = ∑ i ∈ Finset.range len, gap (start + i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]
      _ = _ := by
        dsimp only [partialSum]
        rw [Finset.sum_range_add, add_sub_cancel_left]
  by_cases hwrap : start + t ≤ n
  · rw [without_wrap t hwrap]
    exact sub_nonpos.mpr (hmax _ (mem_range.mpr (by omega)))
  · let extra := t - (n - start)
    have he : n - start + extra = t := by dsimp [extra]; omega
    have hlen : start + (n - start) = n := by omega
    have hextra : extra ≤ n := by dsimp [extra]; omega
    have hsecond :
        ∑ i ∈ Finset.range extra, gap ((start + (n - start + i)) % n) =
          partialSum extra := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Nat.add_assoc, hlen, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]
    rw [← he, Finset.sum_range_add, without_wrap (n - start) hlen.le, hlen, hsecond]
    have h := hmax extra (mem_range.mpr (by omega))
    have h₀ : partialSum n ≤ 0 := htotal
    linarith

/-- Subtracting the average gap before rotating bounds every prefix by its
proportional share of the total budget. -/
theorem exists_rotation_prefix_sum_le {n : ℕ} (hn : 0 < n) (gap : ℕ → ℝ) (budget : ℝ)
    (htotal : ∑ i ∈ Finset.range n, gap i ≤ budget) :
    ∃ start ≤ n, ∀ t ≤ n,
      ∑ i ∈ Finset.range t, gap ((start + i) % n) ≤ (t : ℝ) * (budget / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  let shifted (i : ℕ) := gap i - budget / n
  have hshift : ∑ i ∈ Finset.range n, shifted i ≤ 0 := by
    dsimp only [shifted]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn']
    exact sub_nonpos.mpr htotal
  obtain ⟨start, hstart, hprefix⟩ := exists_rotation_prefix_sum_nonpos shifted hshift
  refine ⟨start, hstart, fun t ht => ?_⟩
  specialize hprefix t ht
  dsimp only [shifted] at hprefix
  rw [Finset.sum_sub_distrib] at hprefix
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_nonpos] using hprefix

/-- For a nonempty family the loss from flooring each term separately is
at most one less than the number of terms. -/
theorem floor_sum_lt_sum_floor_add_card {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (x : ι → ℝ) :
    ⌊∑ i ∈ s, x i⌋₊ < (∑ i ∈ s, ⌊x i⌋₊) + s.card := by
  have hsum : ∑ i ∈ s, x i < ∑ i ∈ s, ((⌊x i⌋₊ : ℕ) : ℝ) + (s.card : ℝ) := by
    have hlt : ∑ i ∈ s, x i < ∑ i ∈ s, (((⌊x i⌋₊ : ℕ) : ℝ) + 1) := by
      obtain ⟨a, ha⟩ := hne
      exact Finset.sum_lt_sum (fun i _ => (Nat.lt_floor_add_one (x i)).le)
        ⟨a, ha, Nat.lt_floor_add_one (x a)⟩
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] using hlt
  have hne' : (∑ i ∈ s, ⌊x i⌋₊) + s.card ≠ 0 := by
    have hc := Finset.card_pos.mpr hne
    omega
  exact (Nat.floor_lt' hne').mpr (by simpa only [Nat.cast_add, Nat.cast_sum] using hsum)

/-- In a nondecreasing enumeration, enough costs below a cutoff imply the
same bound for the cost at the corresponding zero-based rank. -/
theorem cost_at_rank_le_of_count {m : ℕ} {cost : Fin m → ℝ} (hmono : Monotone cost)
    {j : Fin m} {bound : ℝ}
    (hcount : j.val + 1 ≤ (Finset.univ.filter fun i => cost i ≤ bound).card) :
    cost j ≤ bound := by
  classical
  by_contra! h
  let emb : Fin j.val ↪ Fin m := Fin.castLEEmb j.isLt.le
  have hsub : (Finset.univ.filter fun i => cost i ≤ bound) ⊆ Finset.univ.map emb := by
    intro i hi
    have hlt : i < j := lt_of_not_ge (fun hji => h.not_ge ((hmono hji).trans
      (Finset.mem_filter.mp hi).2))
    exact Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩
  have hcard : (Finset.univ.filter fun i => cost i ≤ bound).card ≤ j.val := by
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hsub
  omega

/-- A group of size `v` has `v - 1` nonleader costs. A prefix bound on
their costs guarantees at least `floor (v * u / K)` costs at most `u`. -/
theorem group_cost_count_lower_bound {v : ℕ} {K u : ℝ} (hv : 0 < v) (hK : 0 < K)
    (hu : 0 ≤ u) (huK : u < K) (cost : Fin (v - 1) → ℝ)
    (hcost : ∀ i, cost i ≤ ((i.val : ℝ) + 1) * K / v) :
    ⌊(v : ℝ) * u / K⌋₊ ≤ (Finset.univ.filter fun i => cost i ≤ u).card := by
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hx : 0 ≤ (v : ℝ) * u / K := by positivity
  let count := ⌊(v : ℝ) * u / K⌋₊
  have hcount : count < v :=
    (Nat.floor_lt hx).mpr ((div_lt_iff₀ hK).mpr (mul_lt_mul_of_pos_left huK hv'))
  let emb : Fin count ↪ Fin (v - 1) := Fin.castLEEmb (by omega)
  have hsub : Finset.univ.map emb ⊆ Finset.univ.filter (fun i => cost i ≤ u) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    have hi : ((i.val : ℝ) + 1) ≤ count := by exact_mod_cast i.isLt
    have hi' : ((i.val : ℝ) + 1) ≤ (v : ℝ) * u / K :=
      hi.trans (Nat.floor_le hx)
    have hbound : ((i.val : ℝ) + 1) * K / (v : ℝ) ≤ u := by
      apply (div_le_iff₀ hv').mpr
      simpa only [mul_comm (v : ℝ) u] using (le_div_iff₀ hK).mp hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcost (emb i)).trans hbound⟩
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card hsub

/-- The estimate for the sorted group costs in §7.7. The group count
accounts for the loss from flooring separately in each group. -/
theorem ordered_group_cost_le {G : Type*} [Fintype G] {m : ℕ}
    (v : G → ℕ) (hv : ∀ g, 0 < v g) {K : ℝ} (hK : 0 < K)
    (cost : (Σ g, Fin (v g - 1)) → ℝ)
    (hcost : ∀ (g : G) (i : Fin (v g - 1)),
      cost ⟨g, i⟩ ≤ ((i.val : ℝ) + 1) * K / v g)
    (ordered : Fin m ≃ (Σ g, Fin (v g - 1))) (hmono : Monotone (cost ∘ ordered))
    (j : Fin m) :
    cost (ordered j) ≤ K * ((j.val : ℝ) + Fintype.card G) / (∑ g, (v g : ℝ)) := by
  classical
  let N := ∑ g, v g
  let groups := Fintype.card G
  have hm : (∑ g, (v g - 1)) = m := by
    have h := Fintype.card_congr ordered
    simpa only [Fintype.card_fin, Fintype.card_sigma] using h.symm
  have hsize : m + groups = N := by
    calc
      _ = (∑ g, (v g - 1)) + (∑ _ : G, (1 : ℕ)) := by simp [hm, groups]
      _ = N := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g _ => Nat.sub_add_cancel (hv g)
  let u := K * ((j.val : ℝ) + groups) / N
  have hj : j.val + groups < N := by have := j.isLt; omega
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huK : u < K := by
    apply (div_lt_iff₀ hN).mpr
    have hcast : ((j.val : ℝ) + groups) < (N : ℝ) := by exact_mod_cast hj
    exact mul_lt_mul_of_pos_left hcast hK
  let small (g : G) := Finset.univ.filter fun i : Fin (v g - 1) => cost ⟨g, i⟩ ≤ u
  have hlower : (∑ g, ⌊(v g : ℝ) * u / K⌋₊) ≤ ∑ g, (small g).card :=
    Finset.sum_le_sum fun g _ =>
      group_cost_count_lower_bound (hv g) hK hu huK (fun i => cost ⟨g, i⟩) (hcost g)
  have hnonempty : (Finset.univ : Finset G).Nonempty :=
    ⟨(ordered j).1, Finset.mem_univ _⟩
  have hfloor := floor_sum_lt_sum_floor_add_card Finset.univ hnonempty
    (fun g => (v g : ℝ) * u / K)
  have hsum : ∑ g, (v g : ℝ) * u / K = ((j.val + groups : ℕ) : ℝ) := by
    calc
      _ = ((∑ g, (v g : ℝ)) * u) / K := by simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = _ := by
        rw [← Nat.cast_sum, Nat.cast_add]
        change (N : ℝ) * u / K = _
        dsimp only [u]
        field_simp
  have hlarge : j.val + 1 ≤ ∑ g, (small g).card := by
    rw [hsum, Nat.floor_natCast, Finset.card_univ] at hfloor
    change j.val + groups < (∑ g, ⌊(v g : ℝ) * u / K⌋₊) + groups at hfloor
    omega
  have hfilter :
      (Finset.univ.filter fun i : Fin m => (cost ∘ ordered) i ≤ u).map ordered.toEmbedding =
        Finset.univ.sigma small := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
    · intro hz
      have h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2
      exact Finset.mem_map.mpr ⟨ordered.symm z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩,
        ordered.apply_symm_apply z⟩
  have hcount : j.val + 1 ≤ (Finset.univ.filter fun i : Fin m => (cost ∘ ordered) i ≤ u).card := by
    rw [← Finset.card_map ordered.toEmbedding, hfilter, Finset.card_sigma]
    exact hlarge
  have hbound := cost_at_rank_le_of_count hmono hcount
  simpa only [Function.comp_apply, u, groups, N, Nat.cast_sum] using hbound

/-- Final numerical slack in §7.7, using zero-based ranks and exact rational
values for the constants in the width estimate. -/
theorem final_group_width {K N ξ s : ℝ} {H n groups C rank : ℕ}
    (hK : 0 < K) (hN : 99 / 100 * K < N) (hn : n = 1000 * H)
    (hg : groups ≤ 21 * H) (hs : 2 * s < (304 / 100 : ℝ) * n)
    (hξ : ξ ≤ K * ((rank : ℝ) + groups) / N) :
    ξ + 2 * s < 2 * ((C : ℝ) + 2 * n + rank) + 1 := by
  have hN' : 0 < N := by linarith
  have hfactor : K / N ≤ 2 := (div_le_iff₀ hN').mpr (by linarith)
  have hcost : ξ ≤ 2 * ((rank : ℝ) + groups) := calc
    _ ≤ _ := hξ
    _ = ((rank : ℝ) + groups) * (K / N) := by ring
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hn' : (n : ℝ) = 1000 * (H : ℝ) := by exact_mod_cast hn
  have hg' : (groups : ℝ) ≤ 21 * (H : ℝ) := by exact_mod_cast hg
  linarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) H]

/-- Match the nonleaders of the remaining groups to consecutive labels.
Each group must first be ordered from its leader so that the prefix bound
on its costs holds. The labels used are exactly the indicated interval. -/
theorem exists_final_group_label_assignment {G : Type*} [Fintype G]
    (v : G → ℕ) (hv : ∀ g, 0 < v g) {K : ℝ} (hK : 0 < K)
    {H n C k : ℕ} (hn : n = 1000 * H) (hg : Fintype.card G ≤ 21 * H)
    (hN : 99 / 100 * K < ∑ g, (v g : ℝ))
    (hlabels : C + 2 * n + Fintype.card (Σ g, Fin (v g - 1)) ≤ k)
    (cost offset : (Σ g, Fin (v g - 1)) → ℝ)
    (hcost : ∀ (g : G) (i : Fin (v g - 1)),
      cost ⟨g, i⟩ ≤ ((i.val : ℝ) + 1) * K / v g)
    (hoffset : ∀ i, 2 * offset i < (304 / 100 : ℝ) * n) :
    ∃ assign : (Σ g, Fin (v g - 1)) ↪ Fin k,
      (∀ j, (∃ i, assign i = j) ↔
        C + 2 * n ≤ j.val ∧ j.val < C + 2 * n + Fintype.card (Σ g, Fin (v g - 1))) ∧
      ∀ i, cost i + 2 * offset i < 2 * ((assign i).val : ℝ) + 1 := by
  classical
  let m := Fintype.card (Σ g, Fin (v g - 1))
  let base : Fin m ≃ (Σ g, Fin (v g - 1)) := (Fintype.equivFin _).symm
  let ordered : Fin m ≃ (Σ g, Fin (v g - 1)) := (Tuple.sort (cost ∘ base)).trans base
  have hmono : Monotone (cost ∘ ordered) := Tuple.monotone_sort (cost ∘ base)
  let low := C + 2 * n
  have hk : low + m ≤ k := hlabels
  let label : Fin m ↪ Fin k :=
    ⟨fun j => ⟨low + j.val, by have := j.isLt; omega⟩,
      fun i j heq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))⟩
  refine ⟨ordered.symm.toEmbedding.trans label, ?_, ?_⟩
  · intro j
    constructor
    · rintro ⟨i, rfl⟩
      change low ≤ low + (ordered.symm i).val ∧ low + (ordered.symm i).val < low + m
      have := (ordered.symm i).isLt
      omega
    · rintro ⟨hle, hlt⟩
      let r : Fin m := ⟨j.val - low, by omega⟩
      refine ⟨ordered r, Fin.ext ?_⟩
      change (label (ordered.symm (ordered r))).val = j.val
      rw [Equiv.symm_apply_apply]
      change low + (j.val - low) = j.val
      omega
  · intro i
    let j := ordered.symm i
    have hbound := ordered_group_cost_le v hv hK cost hcost ordered hmono j
    change cost (ordered (ordered.symm i)) ≤ _ at hbound
    rw [Equiv.apply_symm_apply] at hbound
    have hwidth := final_group_width (C := C) hK hN hn hg (hoffset i) hbound
    change _ < 2 * ((low + j.val : ℕ) : ℝ) + 1
    simpa only [low, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hwidth

private theorem pair_charges_le_total {ι : Type*} [Fintype ι]
    (charge : ι → ℝ) (hnonneg : ∀ i, 0 ≤ charge i) {i j : ι} (hij : i ≠ j) :
    charge i + charge j ≤ ∑ t, charge t := by
  classical
  have hsubset : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  calc
    _ = ∑ t ∈ ({i, j} : Finset ι), charge t := by simp [hij]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun t _ _ => hnonneg t)

/-- The first tour estimate in Lemma 6.3. The other leaf-to-leaf
gaps consume at least `2R` apiece. -/
theorem charged_pair_le_leaf_count {ι : Type*} [Fintype ι]
    (charge : ι → ℝ) (hnonneg : ∀ i, 0 ≤ charge i) {i j : ι} (hij : i ≠ j)
    {L R d : ℝ}
    (hbudget : L - (Fintype.card ι : ℝ) * R + (∑ t, charge t) ≤ (Fintype.card ι : ℝ) / 2)
    (htour : d + 2 * R * ((Fintype.card ι : ℝ) - 1) ≤ 2 * L) :
    d - 2 * R + 2 * charge i + 2 * charge j ≤ Fintype.card ι := by
  nlinarith only [hbudget, htour, pair_charges_le_total charge hnonneg hij]

/-- The arithmetic of (6.5). The first leaf visited maximizes the
charged distance from the root, and the final leaf visited is distinct.
The minimum of those distances is at most that of the final leaf. -/
theorem charged_endpoint_cost_sum_le {ι : Type*} [Fintype ι]
    (charge rootDist : ι → ℝ) (hnonneg : ∀ i, 0 ≤ charge i)
    {L R : ℝ} {first last least : ι} (hne : first ≠ last)
    (hfirst : ∀ i, rootDist i - R + 2 * charge i ≤ rootDist first - R + 2 * charge first)
    (hleast : ∀ i, rootDist least - R + 2 * charge least ≤ rootDist i - R + 2 * charge i)
    (htour : rootDist first + rootDist last + 2 * R * ((Fintype.card ι : ℝ) - 1) ≤ 2 * L)
    (i : ι) :
    (rootDist i - R + 2 * charge i) + (rootDist least - R + 2 * charge least) ≤
      2 * (L - (Fintype.card ι : ℝ) * R + ∑ t, charge t) := by
  nlinarith only [hfirst i, hleast last, htour, pair_charges_le_total charge hnonneg hne]

/-- The two-leaf base case of the odd-width assignment. The smaller
charge is assigned width one. -/
theorem exists_distinguished_leaf_two (charge : Fin 2 → ℝ) {L R : ℝ}
    (hbudget : L - 2 * R + charge 0 + charge 1 ≤ 1) :
    ∃ h : Fin 2, ∀ i : Fin 2, i ≠ h → L - 2 * R + 2 * charge i ≤ 1 := by
  by_cases h : charge 0 ≤ charge 1
  · refine ⟨1, fun i hne => ?_⟩
    have hi : i = 0 := by fin_cases i <;> simp_all
    rw [hi]
    linarith
  · refine ⟨0, fun i hne => ?_⟩
    have hi : i = 1 := by fin_cases i <;> simp_all
    rw [hi]
    linarith

/-- The distinguished leaf has rank zero. Positive ranks receive the
odd widths in order. -/
@[expose] noncomputable def chargedLeafWidth {n : ℕ} (rank : Fin n) (charge : ℝ) : ℝ :=
  if rank.val = 0 then 2 * charge else 2 * (rank.val : ℝ) - 1

private theorem chargedLeafWidth_pos_rank {n : ℕ} {rank : Fin n} {charge : ℝ}
    (h : 0 < rank.val) : chargedLeafWidth rank charge = 2 * (rank.val : ℝ) - 1 := by
  simp [chargedLeafWidth, Nat.ne_of_gt h]

private theorem chargedLeafWidth_nonneg {n : ℕ} (rank : Fin n) {charge : ℝ}
    (h : 0 ≤ charge) : 0 ≤ chargedLeafWidth rank charge := by
  by_cases hzero : rank.val = 0
  · simp [chargedLeafWidth, hzero, h]
  · have hpos : (1 : ℝ) ≤ rank.val := by exact_mod_cast (show 1 ≤ rank.val by omega)
    rw [chargedLeafWidth_pos_rank (by omega)]
    linarith

/-- When a branch has fewer than half the leaves, every width allocated
to that branch is already at least the global charged pair bound. -/
theorem chargedOddPairs_of_small_branch {ι : Type*} {n p : ℕ}
    (hp : 0 < p) (hlarge : n ≤ 2 * p - 1) (rank : ι → Fin n)
    (charge : ι → ℝ) (hnonneg : ∀ i, 0 ≤ charge i) (demand : ι → ι → ℝ)
    (hglobal : ∀ i j, i ≠ j → demand i j ≤ n)
    (hearly : ∀ i j, i ≠ j → (rank i).val < p → (rank j).val < p →
      demand i j ≤ chargedLeafWidth (rank i) (charge i) + chargedLeafWidth (rank j) (charge j)) :
    ∀ i j, i ≠ j →
      demand i j ≤ chargedLeafWidth (rank i) (charge i) + chargedLeafWidth (rank j) (charge j) := by
  have hlate (i : ι) (hi : p ≤ (rank i).val) : (n : ℝ) ≤ chargedLeafWidth (rank i) (charge i) := by
    have hnat : n + 1 ≤ 2 * (rank i).val := by omega
    have hcast : (n : ℝ) + 1 ≤ 2 * ((rank i).val : ℝ) := by exact_mod_cast hnat
    rw [chargedLeafWidth_pos_rank (hp.trans_le hi)]
    linarith
  intro i j hij
  by_cases hi : (rank i).val < p
  · by_cases hj : (rank j).val < p
    · exact hearly i j hij hi hj
    · linarith only [hglobal i j hij, hlate j (le_of_not_gt hj),
        chargedLeafWidth_nonneg (rank i) (hnonneg i)]
  · linarith only [hglobal i j hij, hlate i (le_of_not_gt hi),
      chargedLeafWidth_nonneg (rank j) (hnonneg j)]

/-- For two equal sides the lowest later width is one below the global
pair bound. Only its pair with the distinguished leaf needs a separate
estimate. -/
theorem chargedOddPairs_of_even_split {ι : Type*} {p : ℕ} (hp : 0 < p)
    (rank : ι → Fin (2 * p)) (charge : ι → ℝ) (hnonneg : ∀ i, 0 ≤ charge i)
    (demand : ι → ι → ℝ) (hsymm : ∀ i j, demand i j = demand j i)
    (hglobal : ∀ i j, i ≠ j → demand i j ≤ (2 * p : ℕ))
    (hearly : ∀ i j, i ≠ j → (rank i).val < p → (rank j).val < p →
      demand i j ≤ chargedLeafWidth (rank i) (charge i) + chargedLeafWidth (rank j) (charge j))
    (hexception : ∀ i j, (rank i).val = 0 → (rank j).val = p →
      demand i j ≤ chargedLeafWidth (rank i) (charge i) + chargedLeafWidth (rank j) (charge j)) :
    ∀ i j, i ≠ j →
      demand i j ≤ chargedLeafWidth (rank i) (charge i) + chargedLeafWidth (rank j) (charge j) := by
  have later (i j : ι) (hij : i ≠ j) (hj : p ≤ (rank j).val) :
      demand i j ≤ chargedLeafWidth (rank i) (charge i) + chargedLeafWidth (rank j) (charge j) := by
    by_cases hj' : p < (rank j).val
    · have hnat : 2 * p + 1 ≤ 2 * (rank j).val := by omega
      have hcast : (2 * p : ℕ) + (1 : ℝ) ≤ 2 * ((rank j).val : ℝ) := by
        exact_mod_cast hnat
      rw [chargedLeafWidth_pos_rank (hp.trans hj')]
      linarith only [hcast, hglobal i j hij, chargedLeafWidth_nonneg (rank i) (hnonneg i)]
    · have hj' : (rank j).val = p := by omega
      by_cases hi : (rank i).val = 0
      · exact hexception i j hi hj'
      · have hi' : 0 < (rank i).val := by omega
        have hcast : (1 : ℝ) ≤ (rank i).val := by exact_mod_cast hi'
        rw [chargedLeafWidth_pos_rank hi', chargedLeafWidth_pos_rank (hp.trans_le hj), hj']
        have hglobal' := hglobal i j hij
        push_cast at hglobal'
        linarith only [hcast, hglobal']
  intro i j hij
  by_cases hj : (rank j).val < p
  · by_cases hi : (rank i).val < p
    · exact hearly i j hij hi hj
    · rw [hsymm, add_comm]
      exact later j i hij.symm (le_of_not_gt hi)
  · exact later i j hij (le_of_not_gt hj)

/-- The exceptional pair in the balanced split consists of the distinguished
leaf on the first side and a minimizer of the charged root distance on the
second side. -/
theorem charged_even_split_exception {p : ℕ} (hp : 0 < p) {e u v charge : ℝ}
    (hcharge : 0 ≤ charge) (hfirst : e + u ≤ p) (hmin : v ≤ u) :
    e + v ≤ 2 * charge + (2 * (p : ℝ) - 1) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- From pairwise charged inequalities, obtain the common centre in the
compact convex hull, as in the final step of Lemma 6.3. -/
theorem exists_leaf_center_of_charged_pairs {X ι : Type*} [MetricSpace X]
    [Finite ι] (tree : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, BGW.ContinuumTrees.RealTree.segment a b ⊆ S)
    (leaf : ι → X) (hleaf : ∀ i, leaf i ∈ S) (h : ι) {R : ℝ} (hR : 0 ≤ R)
    (charge width : ι → ℝ) (hh : width h = 2 * charge h)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (leaf i) (leaf j))
    (hpair : ∀ i j, i ≠ j →
      dist (leaf i) (leaf j) - 2 * R + 2 * charge i + 2 * charge j ≤ width i + width j) :
    ∃ x ∈ S, dist x (leaf h) ≤ R ∧
      ∀ i, i ≠ h → dist x (leaf i) ≤ R + width i - 2 * charge i := by
  let l (i : ι) : S := ⟨leaf i, hleaf i⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := ⟨l h⟩
  let radius (i : ι) := R + width i - 2 * charge i
  have hr (i : ι) : 0 ≤ radius i := by
    dsimp only [radius]
    by_cases hi : i = h
    · subst i
      linarith only [hh, hR]
    · linarith only [hpair i h hi, hsep i h hi, hh, hR]
  have hp (i j : ι) : dist (l i) (l j) ≤ radius i + radius j := by
    by_cases hij : i = j
    · subst j
      simpa only [dist_self] using add_nonneg (hr i) (hr i)
    · change dist (leaf i) (leaf j) ≤ _
      dsimp only [radius]
      linarith only [hpair i j hij]
  obtain ⟨x, hx⟩ := finite_closedBall_helly (treeMetric_subtype tree hconv) l radius hr hp
  have hdist (i : ι) : dist x.val (leaf i) ≤ radius i := Metric.mem_closedBall.mp (hx i)
  refine ⟨x.val, x.property, ?_, fun i _ => hdist i⟩
  have hdist' := hdist h
  dsimp only [radius] at hdist'
  linarith only [hdist', hh]

end Burning

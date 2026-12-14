module

public import Burning.FractionalTreeCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace Burning.NormalizedGrid

open Filter
open scoped BigOperators Topology

/-- The normalized discretization scale from §4.2. -/
noncomputable def zeta (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-(1 / 10 : ℝ))

/-- The reserve `r = 1 - 6 * ζ` from §4.2. -/
@[expose] noncomputable def reserveRadius (k : ℕ) : ℝ :=
  1 - 6 * zeta k

/-- The exact number `p = ⌈r / ζ⌉` of radius intervals. -/
noncomputable def intervalCount (k : ℕ) : ℕ :=
  ⌈reserveRadius k / zeta k⌉₊

/-- The right endpoint `s_i`, with zero-indexed `i`. -/
noncomputable def endpoint (k : ℕ) (i : ℕ) : ℝ :=
  min (reserveRadius k) ((i : ℝ) * zeta k)

/-- The width `b_i = s_{i+1} - s_i` of a zero-indexed interval. -/
@[expose] noncomputable def width (k : ℕ) (i : ℕ) : ℝ :=
  endpoint k (i + 1) - endpoint k i

lemma zeta_pos {k : ℕ} (hk : 0 < k) : 0 < zeta k := by
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _

lemma zeta_nonneg (k : ℕ) : 0 ≤ zeta k := by
  exact Real.rpow_nonneg (Nat.cast_nonneg k) _

lemma tendsto_zeta : Tendsto zeta atTop (𝓝 0) := by
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    tendsto_natCast_atTop_atTop

lemma zeta_four_mul_eq_rpow {k : ℕ} (hk : 0 < k) :
    zeta k ^ 4 * (k : ℝ) = (k : ℝ) ^ (3 / 5 : ℝ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc
    zeta k ^ 4 * (k : ℝ) = (zeta k) ^ (4 : ℝ) * (k : ℝ) :=
      congrArg (fun x : ℝ => x * (k : ℝ)) (Real.rpow_natCast (zeta k) 4).symm
    _ = ((k : ℝ) ^ (-(1 / 10 : ℝ))) ^ (4 : ℝ) * (k : ℝ) := by rw [zeta]
    _ = (k : ℝ) ^ ((-(1 / 10 : ℝ)) * 4) * (k : ℝ) := by
      rw [Real.rpow_mul hk'.le]
    _ = (k : ℝ) ^ ((-(1 / 10 : ℝ)) * 4 + 1) := by
      rw [Real.rpow_add hk', Real.rpow_one]
    _ = (k : ℝ) ^ (3 / 5 : ℝ) := by norm_num

lemma tendsto_zeta_four_mul : Tendsto (fun k : ℕ => zeta k ^ 4 * (k : ℝ)) atTop atTop := by
  apply ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 3 / 5)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (zeta_four_mul_eq_rpow hk).symm

lemma zeta_mul_eq_rpow {k : ℕ} (hk : 0 < k) :
    zeta k * (k : ℝ) = (k : ℝ) ^ (9 / 10 : ℝ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc
    zeta k * (k : ℝ) = (k : ℝ) ^ (-(1 / 10 : ℝ)) * (k : ℝ) ^ (1 : ℝ) := by
      rw [zeta, Real.rpow_one]
    _ = (k : ℝ) ^ ((-(1 / 10 : ℝ)) + 1) := by rw [Real.rpow_add hk']
    _ = (k : ℝ) ^ (9 / 10 : ℝ) := by norm_num

lemma tendsto_zeta_mul : Tendsto (fun k : ℕ => zeta k * (k : ℝ)) atTop atTop := by
  apply ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 9 / 10)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (zeta_mul_eq_rpow hk).symm

lemma eventually_zeta_mul_ge (C : ℝ) : ∀ᶠ k : ℕ in atTop, C ≤ zeta k * (k : ℝ) :=
  tendsto_zeta_mul.eventually_ge_atTop C

lemma eventually_one_le_three_mul_zeta :
    ∀ᶠ k : ℕ in atTop, 1 ≤ 3 * (k : ℝ) * zeta k := by
  filter_upwards [eventually_zeta_mul_ge 1] with k hk
  nlinarith

lemma reserveRadius_lt_one {k : ℕ} (hk : 0 < k) : reserveRadius k < 1 := by
  have := zeta_pos hk
  simp only [reserveRadius]
  linarith

lemma tendsto_reserveRadius : Tendsto reserveRadius atTop (𝓝 1) := by
  change Tendsto (fun k : ℕ => 1 - 6 * zeta k) atTop (𝓝 1)
  have h : Tendsto (fun k : ℕ => (6 : ℝ) * zeta k) atTop (𝓝 (6 * 0)) :=
    tendsto_const_nhds.mul tendsto_zeta
  simpa only [mul_zero, sub_zero, reserveRadius] using tendsto_const_nhds.sub h

lemma eventually_zeta_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, zeta k < ε := by
  exact tendsto_zeta.eventually (gt_mem_nhds hε)

lemma eventually_zeta_lt_one_div_six : ∀ᶠ k : ℕ in atTop, zeta k < 1 / 6 :=
  eventually_zeta_lt (by norm_num)

lemma eventually_reserveRadius_pos : ∀ᶠ k : ℕ in atTop, 0 < reserveRadius k := by
  filter_upwards [eventually_zeta_lt_one_div_six] with k hk
  simp only [reserveRadius]
  linarith

lemma endpoint_zero_of_nonneg {k : ℕ} (hr : 0 ≤ reserveRadius k) : endpoint k 0 = 0 := by
  simp [endpoint, hr]

lemma endpoint_le_reserveRadius (k : ℕ) (i : ℕ) : endpoint k i ≤ reserveRadius k :=
  min_le_left _ _

lemma endpoint_mono (k : ℕ) : Monotone (endpoint k) := by
  intro i j hij
  simp only [endpoint]
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (zeta_nonneg k)

lemma endpoint_intervalCount {k : ℕ} (hk : 0 < k) :
    endpoint k (intervalCount k) = reserveRadius k := by
  have h := Nat.le_ceil (reserveRadius k / zeta k)
  apply min_eq_left
  rw [div_le_iff₀ (zeta_pos hk)] at h
  exact h

lemma intervalCount_pos {k : ℕ} (hk : 0 < k) (hr : 0 < reserveRadius k) : 0 < intervalCount k := by
  unfold intervalCount
  apply Nat.lt_ceil.mpr
  exact_mod_cast div_pos hr (zeta_pos hk)

lemma sum_width_range (k : ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, width k i) = endpoint k n - endpoint k 0 := by
  exact Finset.sum_range_sub (endpoint k) n

lemma sum_width_Ico (k : ℕ) {i n : ℕ} (hin : i ≤ n) :
    (∑ j ∈ Finset.Ico i n, width k j) = endpoint k n - endpoint k i := by
  rw [Finset.sum_Ico_eq_sub _ hin, sum_width_range, sum_width_range]
  abel

lemma sum_width_tail {k : ℕ} (hk : 0 < k) {i : ℕ} (hi : i ≤ intervalCount k) :
    (∑ j ∈ Finset.Ico i (intervalCount k), width k j) =
      reserveRadius k - endpoint k i := by
  rw [sum_width_Ico k hi, endpoint_intervalCount hk]

lemma sum_width {k : ℕ} (hk : 0 < k) (hr : 0 ≤ reserveRadius k) :
    (∑ i ∈ Finset.range (intervalCount k), width k i) = reserveRadius k := by
  rw [sum_width_range, endpoint_intervalCount hk, endpoint_zero_of_nonneg hr, sub_zero]

/-- Strict growth before the ceiling index, in the general grid scale. -/
lemma scaled_index_lt_reserveRadius {k : ℕ} {i : ℕ} (hk : 0 < k)
    (hi : i < intervalCount k) : (i : ℝ) * zeta k < reserveRadius k := by
  have hi' : (i : ℝ) < reserveRadius k / zeta k := Nat.lt_ceil.mp hi
  exact (lt_div_iff₀ (zeta_pos hk)).mp hi'

lemma endpoint_eq_scaled {k : ℕ} {i : ℕ} (hk : 0 < k) (hi : i < intervalCount k) :
    endpoint k i = (i : ℝ) * zeta k := by
  exact min_eq_right (scaled_index_lt_reserveRadius hk hi).le

lemma width_eq_zeta {k : ℕ} {i : ℕ} (hk : 0 < k) (hi : i + 1 < intervalCount k) :
    width k i = zeta k := by
  rw [width, endpoint_eq_scaled hk hi, endpoint_eq_scaled hk (by omega)]
  push_cast
  ring

lemma width_pos {k : ℕ} {i : ℕ} (hk : 0 < k)
    (hi : i < intervalCount k) : 0 < width k i := by
  rw [width]
  by_cases hlast : i + 1 = intervalCount k
  · rw [hlast, endpoint_intervalCount hk, endpoint_eq_scaled hk hi]
    exact sub_pos.mpr (scaled_index_lt_reserveRadius hk hi)
  · rw [endpoint_eq_scaled hk (by omega), endpoint_eq_scaled hk hi]
    push_cast
    nlinarith [zeta_pos hk]

lemma width_le_zeta {k : ℕ} (i : ℕ) : width k i ≤ zeta k := by
  simp only [width, endpoint, Nat.cast_add, Nat.cast_one]
  by_cases h : reserveRadius k ≤ ((i : ℝ) + 1) * zeta k
  · rw [min_eq_left h]
    have hlow : reserveRadius k - zeta k ≤ min (reserveRadius k) ((i : ℝ) * zeta k) := by
      apply le_min (sub_le_self _ (zeta_nonneg k))
      calc
        reserveRadius k - zeta k ≤ ((i : ℝ) + 1) * zeta k - zeta k :=
          sub_le_sub_right h _
        _ = (i : ℝ) * zeta k := by ring
    calc
      reserveRadius k - min (reserveRadius k) ((i : ℝ) * zeta k) ≤
          reserveRadius k - (reserveRadius k - zeta k) := sub_le_sub_left hlow _
      _ = zeta k := by ring
  · rw [min_eq_right (le_of_not_ge h)]
    have hstep : (i : ℝ) * zeta k ≤ ((i : ℝ) + 1) * zeta k := by
      nlinarith [zeta_nonneg k]
    have hcurr : (i : ℝ) * zeta k ≤ reserveRadius k :=
      hstep.trans (le_of_not_ge h)
    rw [min_eq_right hcurr]
    apply le_of_eq
    ring

lemma intervalCount_le_two_div_zeta {k : ℕ} (hk : 0 < k)
    (hr : 0 ≤ reserveRadius k) (hr1 : reserveRadius k ≤ 1) (hζ : zeta k ≤ 1) :
    (intervalCount k : ℝ) ≤ 2 / zeta k := by
  have hceil : (intervalCount k : ℝ) < reserveRadius k / zeta k + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hr (zeta_nonneg k))
  have hdiv : reserveRadius k / zeta k ≤ 1 / zeta k := by
    exact div_le_div_of_nonneg_right hr1 (zeta_nonneg k)
  have hone : (1 : ℝ) ≤ 1 / zeta k := by
    exact (le_div_iff₀ (zeta_pos hk)).mpr (by simpa using hζ)
  apply le_of_lt
  calc
    (intervalCount k : ℝ) < reserveRadius k / zeta k + 1 := hceil
    _ ≤ 1 / zeta k + 1 / zeta k := add_le_add hdiv hone
    _ = 2 / zeta k := by ring

lemma eventually_grid_bounds :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 0 < reserveRadius k ∧ reserveRadius k < 1 ∧
      (intervalCount k : ℝ) ≤ 2 / zeta k := by
  filter_upwards [eventually_gt_atTop 0, eventually_zeta_lt_one_div_six] with k hk hζ
  have hζ0 := zeta_pos hk
  have hr : 0 < reserveRadius k := by simp only [reserveRadius]; linarith
  refine ⟨hk, hr, reserveRadius_lt_one hk, ?_⟩
  exact intervalCount_le_two_div_zeta hk hr.le (reserveRadius_lt_one hk).le (by linarith)

end Burning.NormalizedGrid

module

public import Burning.BinnedBallCertificate

public section

namespace Burning.BinnedBallCertificate

open Set Filter NormalizedGrid
open scoped BigOperators Topology

/-- The ceiling of the length packing bound, enlarged by one. -/
@[expose] noncomputable def demandCountLimit (k : ℕ) (B : ℝ) : ℕ := ⌈6 * B / zeta k⌉₊ + 1

/-- The tail budget pays both the grid-width shift and the deterministic loss
from sparsifying the fractional cover. -/
theorem grid_tail_budget {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B)
    (hζ1 : zeta k ≤ 1) (hR : 0 ≤ reserveRadius k)
    (hscale : 12 * B + 4 ≤ zeta k ^ 4 * (k : ℝ))
    (q : Fin (intervalCount k)) :
    (∑ q' ∈ Finset.univ.filter fun q' => q ≤ q',
      ((1 - zeta k) * (k : ℝ)) * gridWidth k q') +
      (Fintype.card (Fin (intervalCount k)) : ℝ) * demandCountLimit k B ≤
      (k : ℝ) * (reserveRadius k - gridRadius k q + 2 * zeta k) := by
  have hζ := zeta_pos hk
  have hC : (demandCountLimit k B : ℝ) ≤ (6 * B + 2) / zeta k := by
    have hb := Nat.ceil_lt_add_one (show 0 ≤ 6 * B / zeta k from
      div_nonneg (mul_nonneg (by norm_num) hB) hζ.le)
    have he : (demandCountLimit k B : ℝ) < 6 * B / zeta k + 2 := by
      unfold demandCountLimit
      push_cast
      linarith
    apply (le_div_iff₀ hζ).mpr
    have hz := mul_le_mul_of_nonneg_right he.le hζ.le
    rw [add_mul, div_mul_cancel₀ _ hζ.ne'] at hz
    linarith
  have hN := intervalCount_le_two_div_zeta hk hR (reserveRadius_lt_one hk).le hζ1
  have herror : (Fintype.card (Fin (intervalCount k)) : ℝ) * demandCountLimit k B ≤ (k : ℝ) * zeta k := by
    rw [Fintype.card_fin]
    have h := mul_le_mul hN hC (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 / zeta k)
    apply h.trans
    have hcalc : 2 / zeta k * ((6 * B + 2) / zeta k) = (12 * B + 4) / zeta k^2 := by
      field_simp [hζ.ne']; ring
    rw [hcalc]
    apply (div_le_iff₀ (sq_pos_of_pos hζ)).mpr
    have hzpow : zeta k^4 ≤ zeta k^3 := by
      calc
        zeta k^4 = zeta k^3 * zeta k := by ring
        _ ≤ zeta k^3 * 1 := mul_le_mul_of_nonneg_left hζ1 (by positivity)
        _ = zeta k^3 := mul_one _
    nlinarith only [hscale, mul_le_mul_of_nonneg_right hzpow (Nat.cast_nonneg k)]
  have hsum : (∑ q' ∈ Finset.univ.filter fun q' => q ≤ q', gridWidth k q') =
      ∑ j ∈ Finset.Ico (q : ℕ) (intervalCount k), width k j := by
    classical
    refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro j hj
      have hm := Finset.mem_Ico.mp hj
      exact ⟨⟨j, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
  rw [← Finset.mul_sum, hsum, sum_width_tail hk q.isLt.le]
  have hw := width_le_zeta (k := k) q
  have htail : 0 ≤ reserveRadius k - endpoint k q := sub_nonneg.mpr (endpoint_le_reserveRadius _ _)
  have hshift : (1 - zeta k) * (reserveRadius k - endpoint k q) + zeta k ≤
      reserveRadius k - gridRadius k q + 2 * zeta k := by
    change (1 - zeta k) * (reserveRadius k - endpoint k q) + zeta k ≤
      reserveRadius k - endpoint k ((q : ℕ)+1) + 2 * zeta k
    unfold width at hw
    nlinarith only [hw, mul_nonneg hζ.le htail]
  calc
    _ ≤ (1 - zeta k) * (k : ℝ) * (reserveRadius k - endpoint k q) + (k : ℝ) * zeta k :=
      add_le_add le_rfl herror
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg k)]

/-- Positive-width bins have positive right endpoints. -/
theorem gridRadius_pos {k : ℕ} (hk : 0 < k) (hR : 0 ≤ reserveRadius k)
    (q : Fin (intervalCount k)) : 0 < gridRadius k q := by
  have hstep : endpoint k q < endpoint k ((q : ℕ)+1) := sub_pos.mp (width_pos hk q.isLt)
  rw [gridRadius, ← endpoint_zero_of_nonneg hR]
  exact (endpoint_mono k (Nat.zero_le _)).trans_lt hstep

/-- Increasing grid endpoints order their indices. -/
theorem gridRadius_order_reflects {k : ℕ} (hk : 0 < k)
    {q q' : Fin (intervalCount k)} (h : gridRadius k q ≤ gridRadius k q') : q ≤ q' := by
  by_contra! hlt
  have hstep : endpoint k q < endpoint k ((q : ℕ)+1) := sub_pos.mp (width_pos hk q.isLt)
  exact (not_le_of_gt ((endpoint_mono k (show (q' : ℕ)+1 ≤ q from hlt)).trans_lt hstep)) h

end Burning.BinnedBallCertificate

module

public import Burning.Widths
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace Burning.FixedMesh

/-- The minimum prescribed rank used in the explicit covering proof. -/
def minRank : ℕ := 10^87

def pieceLength : ℝ := 10^15

noncomputable def mesh : ℝ := 1 / 10^52

def bins : ℕ := 10^52 - 6

noncomputable def outerRadius : ℝ := 1 - 6 * mesh

noncomputable def radius (i : Fin bins) : ℝ := ((i.val : ℝ) + 1) * mesh

def activeBound : ℕ := 2 * 10^33

/-- The uniform loss in the tail rounding lemma at this mesh and length bound. -/
noncomputable def roundingError : ℝ :=
  52 * (activeBound : ℝ) + (36 * pieceLength + 110 * outerRadius) / (mesh * activeBound)

theorem mesh_pos : 0 < mesh := by norm_num [mesh]

theorem radius_pos (i : Fin bins) : 0 < radius i := by
  have : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  exact mul_pos (by linarith) mesh_pos

theorem radius_strictMono : StrictMono radius := by
  intro i j hij
  have hval : (i.val : ℝ) < j.val := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_right (add_lt_add_left hval 1) mesh_pos

theorem bins_mul_mesh : (bins : ℝ) * mesh = outerRadius := by
  norm_num [bins, mesh, outerRadius]

theorem outerRadius_pos : 0 < outerRadius := by norm_num [outerRadius, mesh]

theorem outerRadius_lt_one : outerRadius < 1 := by norm_num [outerRadius, mesh]

theorem radius_le_outerRadius (i : Fin bins) : radius i ≤ outerRadius := by
  rw [← bins_mul_mesh]
  apply mul_le_mul_of_nonneg_right _ mesh_pos.le
  exact_mod_cast Nat.succ_le_of_lt i.isLt

/-- The rounding depth before finishing with one largest ball per active piece. -/
theorem cover_depth :
    3 * pieceLength / 2^51 ≤ 2 * outerRadius ∧
      2 * outerRadius < 3 * pieceLength / 2^50 := by
  norm_num [pieceLength, outerRadius, mesh]

theorem roundingError_lt : roundingError < 3 * 10^35 := by
  norm_num [roundingError, mesh, outerRadius, pieceLength, activeBound]

theorem threshold_allows_rounding {k : ℕ} (hk : minRank ≤ k) :
    roundingError < 4 * mesh * (k : ℝ) - 1 := by
  apply roundingError_lt.trans_le
  have hk' : (10 : ℝ)^87 ≤ k := by exact_mod_cast hk
  calc
    (3 : ℝ) * 10^35 ≤ 4 * mesh * 10^87 - 1 := by norm_num [mesh]
    _ ≤ 4 * mesh * (k : ℝ) - 1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hk' (by positivity [mesh_pos])) _

/-- The sum of the fractional budgets from this bin up is at most the
unrounded tail count used in the fixed-mesh argument. -/
theorem sum_tail_budgets_le (k : ℕ) (q : Fin bins) :
    (∑ _j ∈ Finset.Ici q, (1 - mesh) * (k : ℝ) * mesh) ≤
      (k : ℝ) * (outerRadius - radius q + mesh) := by
  have hcard : ((Finset.Ici q).card : ℝ) = (bins : ℝ) - q.val := by
    rw [Fin.card_Ici, Nat.cast_sub q.isLt.le]
  have hcount : ((Finset.Ici q).card : ℝ) * mesh = outerRadius - radius q + mesh := by
    rw [hcard, radius, sub_mul, bins_mul_mesh]
    ring
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((Finset.Ici q).card : ℝ) * ((k : ℝ) * mesh) := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hk (sub_le_self 1 mesh_pos.le))
          mesh_pos.le) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← hcount]
      ring

/-- The rounded net cover can be enlarged by one mesh step and matched to
distinct half-integer labels in the original metric. -/
theorem covers_of_rounded_net {X ι : Type*} [MetricSpace X] [Fintype ι]
    {S : Set X} {k : ℕ} (hk : minRank ≤ k) (hne : S.Nonempty)
    (centre : ι → X) (bin : ι → Fin bins) (hc : ∀ i, centre i ∈ S)
    (hnet : ∀ x ∈ S, ∃ (i : ι) (y : X),
      dist (centre i) y ≤ (k : ℝ) * radius (bin i) ∧ dist y x ≤ (k : ℝ) * mesh)
    (htail : ∀ q : Fin bins,
      ((Finset.univ.filter fun i => q ≤ bin i).card : ℝ) ≤
        (k : ℝ) * (outerRadius - radius q + mesh) + roundingError) : Covers S k := by
  classical
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k from lt_of_lt_of_le (by norm_num [minRank]) hk)
  let required (i : ι) := (k : ℝ) * (radius (bin i) + mesh)
  refine covers_of_radius_budget hne centre required hc ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, y, hiy, hyx⟩ := hnet x hx
    exact ⟨i, (dist_triangle (centre i) y x).trans (by
      dsimp [required]
      rw [mul_add]
      exact add_le_add hiy hyx)⟩
  · intro i
    exact mul_nonneg hkpos.le (add_nonneg (radius_pos _).le mesh_pos.le)
  · intro i
    have hfilter : (Finset.univ.filter fun j => required i ≤ required j) =
        Finset.univ.filter (fun j => bin i ≤ bin j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, required,
        mul_le_mul_iff_right₀ hkpos, add_le_add_iff_right, radius_strictMono.le_iff_le]
    rw [hfilter]
    apply (htail (bin i)).trans
    have he := threshold_allows_rounding hk
    dsimp [required]
    unfold outerRadius
    linarith only [he]

end Burning.FixedMesh

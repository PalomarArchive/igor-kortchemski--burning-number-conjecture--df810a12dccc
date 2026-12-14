/-
The first, count-reducing phase of the simultaneous rounding argument.

The lists indexing balls retain multiplicities.  A normalized local cover has
radius sum at most the length of its piece plus `r`; the abstract statement
below takes precisely this consequence as its hypothesis.
-/
module

public import Burning.Explicit.TailCoordinates
public import Burning.Explicit.CoverNormalization

@[expose] public section

namespace Burning.TailCountReduction

open scoped BigOperators

open CoverNormalization

/-- The `i`-th allowed radius, for `i : Fin b`, is `(i + 1) * z`. -/
def gridRadius {b : ℕ} (z : ℝ) (i : Fin b) : ℝ := (i.val + 1 : ℕ) * z

/-- The real-valued number of balls whose radius is at least the `i`-th grid
radius. -/
noncomputable def gridTail {X : Type*} {b : ℕ} (z : ℝ)
    (balls : List (CoverBall X)) (i : Fin b) : ℝ :=
  radiusTail (gridRadius z i) balls

private lemma gridRadius_le_gridRadius_iff {b : ℕ} {z : ℝ} (hz : 0 < z)
    (i j : Fin b) : gridRadius z i ≤ gridRadius z j ↔ i ≤ j := by
  simp only [gridRadius, Fin.le_iff_val_le_val]
  constructor <;> intro h
  · have hc : (i.val + 1 : ℝ) ≤ (j.val + 1 : ℝ) :=
      (mul_le_mul_iff_left₀ hz).mp (by
        simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h)
    have hn : i.val + 1 ≤ j.val + 1 := by exact_mod_cast hc
    omega
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) hz.le

private lemma sum_gridRadius_indicator {b : ℕ} {z : ℝ} (hz : 0 < z) (i : Fin b) :
    (∑ q : Fin b, if gridRadius z q ≤ gridRadius z i then (1 : ℝ) else 0) = i.val + 1 := by
  classical
  have hfilter : (Finset.univ.filter fun q : Fin b =>
      gridRadius z q ≤ gridRadius z i) = Finset.Iic i := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact gridRadius_le_gridRadius_iff hz q i
  rw [← Finset.sum_filter, hfilter]
  simp

private lemma countP_antitone (radii : List ℝ) {q q' : ℝ} (hqq : q ≤ q') :
    radii.countP (fun s => decide (q' ≤ s)) ≤ radii.countP (fun s => decide (q ≤ s)) := by
  induction radii with
  | nil => simp
  | cons a radii ih =>
      simp only [List.countP_cons]
      by_cases h' : q' ≤ a
      · have h : q ≤ a := hqq.trans h'
        simp [h, h']
        omega
      · by_cases h : q ≤ a
        · simp [h, h']
          omega
        · simp [h, h']
          omega

private lemma radiusTail_antitone_of_le {X : Type*} (balls : List (CoverBall X))
    {q q' : ℝ} (hqq : q ≤ q') : radiusTail q' balls ≤ radiusTail q balls :=
  countP_antitone (balls.map CoverBall.radius) hqq

/-- On the `Fin b` grid, the sum of all tail counts is exactly the sum of the
radii divided by the mesh.  Duplicate balls are counted with multiplicity. -/
theorem grid_tail_radiusSum {X : Type*} {b : ℕ} {z : ℝ} (hz : 0 < z)
    (balls : List (CoverBall X))
    (hgrid : ∀ a ∈ balls, ∃ i : Fin b, a.radius = gridRadius z i) :
    z * (∑ i : Fin b, gridTail z balls i) = (balls.map CoverBall.radius).sum := by
  induction balls with
  | nil => simp [gridTail, radiusTail]
  | cons a balls ih =>
      obtain ⟨i, hi⟩ := hgrid a (by simp)
      have hgrid' : ∀ c ∈ balls, ∃ q : Fin b, c.radius = gridRadius z q :=
        fun c hc => hgrid c (by simp [hc])
      have htail : gridTail z (a :: balls) = fun q : Fin b =>
          (if gridRadius z q ≤ a.radius then 1 else 0) + gridTail z balls q := by
        funext q
        simp only [gridTail, radiusTail, List.map_cons, List.countP_cons]
        by_cases h : gridRadius z q ≤ a.radius <;> simp [h, add_comm]
      rw [htail]
      simp only [Finset.sum_add_distrib, mul_add]
      rw [ih hgrid', hi, sum_gridRadius_indicator hz i]
      simp only [List.map_cons, List.sum_cons]
      rw [hi, gridRadius]
      push_cast
      ring

private lemma gridTail_nonneg {X : Type*} {b : ℕ} (z : ℝ)
    (balls : List (CoverBall X)) (i : Fin b) : 0 ≤ gridTail z balls i := by
  exact Nat.cast_nonneg _

private lemma gridTail_antitone {X : Type*} {b : ℕ} {z : ℝ} (hz : 0 < z)
    (balls : List (CoverBall X)) : Antitone (gridTail (b := b) z balls) := by
  intro i j hij
  change (radiusTail (gridRadius z j) balls : ℝ) ≤ radiusTail (gridRadius z i) balls
  exact_mod_cast radiusTail_antitone_of_le balls ((gridRadius_le_gridRadius_iff hz i j).2 hij)

private lemma normalized_grid_mixture_sum {I X : Type*} [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] {b : ℕ} {z L r : ℝ} (hz : 0 < z)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ covers i j → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((covers i j).map CoverBall.radius).sum ≤ L + r) :
    z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (covers i j) k) ≤
      (Fintype.card I : ℝ) * (L + r) := by
  have hone (i : I) (j : C i) :
      z * (∑ k : Fin b, gridTail z (covers i j) k) = ((covers i j).map CoverBall.radius).sum :=
    grid_tail_radiusSum hz (covers i j) (hgrid i j)
  calc
    z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (covers i j) k) =
        ∑ i, ∑ j, w i j * (z * ∑ k : Fin b, gridTail z (covers i j) k) := by
      simp only [Finset.mul_sum]
      calc
        (∑ k : Fin b, ∑ i, ∑ j, z * (w i j * gridTail z (covers i j) k)) =
            ∑ i, ∑ k : Fin b, ∑ j, z * (w i j * gridTail z (covers i j) k) :=
          Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k : Fin b, z * (w i j * gridTail z (covers i j) k) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k : Fin b, w i j * (z * gridTail z (covers i j) k) := by
          congr 1 with i
          congr 1 with j
          congr 1 with k
          ring
    _ = ∑ i, ∑ j, w i j * ((covers i j).map CoverBall.radius).sum := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hone]
    _ ≤ ∑ i, ∑ j, w i j * (L + r) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hnormalized i j) (hw i j)
    _ = (Fintype.card I : ℝ) * (L + r) := by
      calc
        (∑ i, ∑ j, w i j * (L + r)) = ∑ i, (∑ j, w i j) * (L + r) := by
          congr 1 with i
          rw [Finset.sum_mul]
        _ = (Fintype.card I : ℝ) * (L + r) := by simp [hunit, mul_add]

/-- One simultaneous-rounding step.  Every input piece is represented by a
finite probability distribution on normalized local covers.  At most `m`
pieces remain genuinely mixed; every other piece is fixed at `choice i`.
The final equality is the required accounting between those fixed choices and
the active mixture, and the last bound holds simultaneously for every tail. -/
theorem exists_two_mul_compression {I X : Type*} [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] {b m : ℕ} (hm : 0 < m)
    {z L r : ℝ} (hz : 0 < z) (hLr : 0 < L + r)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ covers i j → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((covers i j).map CoverBall.radius).sum ≤ L + r)
    (hpieces : Fintype.card I ≤ 2 * m) :
    ∃ (v : (i : I) → C i → ℝ) (mixed : Finset I) (choice : (i : I) → C i),
      (∀ i j, 0 ≤ v i j) ∧
      (∀ i, ∑ j, v i j = 1) ∧
      mixed.card ≤ m ∧
      (∀ i, i ∉ mixed → v i (choice i) = 1) ∧
      (∀ i, i ∉ mixed → ∀ j, j ≠ choice i → v i j = 0) ∧
      (∀ tail : (i : I) → C i → ℝ,
        (∑ i, ∑ j, v i j * tail i j) =
          (∑ i ∈ mixedᶜ, tail i (choice i)) +
            ∑ i ∈ mixed, ∑ j, v i j * tail i j) ∧
      ∀ k : Fin b, (∑ i, ∑ j, v i j * gridTail z (covers i j) k) ≤
        (∑ i, ∑ j, w i j * gridTail z (covers i j) k) +
          4 * (L + r) / (z * m) := by
  classical
  let a : (i : I) → C i → Fin b → ℝ := fun i j k => gridTail z (covers i j) k
  let ε : ℝ := 4 * (L + r) / (z * m)
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) hLr) (mul_pos hz hmreal)
  have hgridSum : z * (∑ k, ∑ i, ∑ j, w i j * a i j k) ≤
      (2 * m : ℝ) * (L + r) := by
    calc
      z * (∑ k, ∑ i, ∑ j, w i j * a i j k) ≤
          (Fintype.card I : ℝ) * (L + r) :=
        normalized_grid_mixture_sum hz covers w hw hunit hgrid hnormalized
      _ ≤ (2 * m : ℝ) * (L + r) := by
        apply mul_le_mul_of_nonneg_right _ hLr.le
        exact_mod_cast hpieces
  have hsumUpper : (∑ k, ∑ i, ∑ j, w i j * a i j k) ≤
      (2 * (m : ℝ) * (L + r)) / z := by
    apply (le_div_iff₀ hz).2
    simpa only [mul_assoc, Nat.cast_ofNat, mul_comm] using hgridSum
  have heq : ε * (m : ℝ) * ((m : ℝ) + 1) / 2 =
      (2 * (L + r) * ((m : ℝ) + 1)) / z := by
    dsimp only [ε]
    field_simp
    ring
  have hstrict : (2 * (m : ℝ) * (L + r)) / z <
      ε * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    rw [heq]
    apply (div_lt_div_iff_of_pos_right hz).2
    nlinarith
  have hsum : (∑ k, ∑ i, ∑ j, w i j * a i j k) <
      ε * (m : ℝ) * ((m : ℝ) + 1) / 2 := hsumUpper.trans_lt hstrict
  obtain ⟨v, mixed, choice, hv, hvunit, hmixed, hpureUnit, hpure, htail, hbound⟩ :=
    TailCoordinates.exists_mixture_compression_with_retained_coordinates a w hw hunit
      (fun i j k => gridTail_nonneg z (covers i j) k)
      (fun i j => gridTail_antitone hz (covers i j)) hε hsum
  exact ⟨v, mixed, choice, hv, hvunit, hmixed, hpureUnit, hpure, htail,
    fun k => by simpa only [a, ε] using hbound k⟩


/-- Iterate the `2m → m` step down to at most `Q` active pieces.  The return
value keeps the final active finite distribution and separates it from the
real-valued contribution of all choices fixed along the way.  Its last line is
the joint fixed-plus-active tail estimate. -/
theorem exists_iterated_compression (J Q : ℕ) (hQ : 0 < Q)
    {I X : Type} [Fintype I] [DecidableEq I]
    {C : I → Type} [∀ i, Fintype (C i)] {b : ℕ}
    {z L r : ℝ} (hz : 0 < z) (hLr : 0 < L + r)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ covers i j → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((covers i j).map CoverBall.radius).sum ≤ L + r)
    (hpieces : Fintype.card I ≤ 2 ^ (J + 1) * Q) :
    ∃ (K : Type) (_ : Fintype K) (D : K → Type) (_ : ∀ k, Fintype (D k))
      (out : (k : K) → D k → List (CoverBall X)) (u : (k : K) → D k → ℝ)
      (fixed : Fin b → ℝ),
      Fintype.card K ≤ Q ∧
      (∀ k d, 0 ≤ u k d) ∧
      (∀ k, ∑ d, u k d = 1) ∧
      ∀ q : Fin b, fixed q + (∑ k, ∑ d, u k d * gridTail z (out k d) q) ≤
        (∑ i, ∑ j, w i j * gridTail z (covers i j) q) +
          ∑ j ∈ Finset.range (J + 1), 4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := by
  classical
  induction J generalizing I with
  | zero =>
      obtain ⟨v, mixed, choice, hv, hvunit, hmixed, hpureUnit, hpure, htail, hbound⟩ :=
        exists_two_mul_compression (b := b) hQ hz hLr covers w hw hunit
          hgrid hnormalized (by simpa using hpieces)
      let fixed : Fin b → ℝ := fun q =>
        ∑ i ∈ mixedᶜ, gridTail z (covers i (choice i)) q
      refine ⟨mixed, inferInstance, fun i => C i.1, inferInstance,
        fun i j => covers i.1 j, fun i j => v i.1 j, fixed, ?_, ?_,
        (fun i => hvunit i.1), ?_⟩
      · simpa using hmixed
      · intro i j
        exact hv i.1 j
      · intro q
        have hsum : (∑ i ∈ mixed, ∑ j, v i j * gridTail z (covers i j) q) =
            ∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q := by
          rw [← mixed.sum_attach]
          rfl
        have hacc := htail (fun i j => gridTail z (covers i j) q)
        calc
          fixed q + (∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q) =
              ∑ i, ∑ j, v i j * gridTail z (covers i j) q := by
            rw [hacc, hsum]
          _ ≤ (∑ i, ∑ j, w i j * gridTail z (covers i j) q) +
              4 * (L + r) / (z * Q) := hbound q
          _ = _ := by simp
  | succ J ih =>
      let m := 2 ^ (J + 1) * Q
      have hm : 0 < m := Nat.mul_pos (Nat.pow_pos (by omega)) hQ
      have hpieces' : Fintype.card I ≤ 2 * m := by
        dsimp only [m]
        simpa only [Nat.succ_eq_add_one, pow_succ, Nat.mul_comm,
          Nat.mul_left_comm, Nat.mul_assoc] using hpieces
      obtain ⟨v, mixed, choice, hv, hvunit, hmixed, hpureUnit, hpure, htail, hbound⟩ :=
        exists_two_mul_compression (b := b) hm hz hLr covers w hw hunit
          hgrid hnormalized hpieces'
      let out₀ : (i : mixed) → C i.1 → List (CoverBall X) := fun i j => covers i.1 j
      let w₀ : (i : mixed) → C i.1 → ℝ := fun i j => v i.1 j
      have hw₀ : ∀ i j, 0 ≤ w₀ i j := fun i j => hv i.1 j
      have hw₀unit : ∀ i, ∑ j, w₀ i j = 1 := fun i => hvunit i.1
      have hgrid₀ : ∀ i j a, a ∈ out₀ i j → ∃ k : Fin b, a.radius = gridRadius z k :=
        fun i j a ha => hgrid i.1 j a ha
      have hnormalized₀ : ∀ i j, ((out₀ i j).map CoverBall.radius).sum ≤ L + r :=
        fun i j => hnormalized i.1 j
      have hcard₀ : Fintype.card mixed ≤ 2 ^ (J + 1) * Q := by simpa using hmixed
      obtain ⟨K, instK, D, instD, out, u, fixed₁, hK, hu, huunit, hfinal⟩ :=
        ih out₀ w₀ hw₀ hw₀unit hgrid₀ hnormalized₀ hcard₀
      let fixed₀ : Fin b → ℝ := fun q =>
        ∑ i ∈ mixedᶜ, gridTail z (covers i (choice i)) q
      refine ⟨K, instK, D, instD, out, u, fixed₀ + fixed₁, hK, hu, huunit, fun q => ?_⟩
      have hsum : (∑ i ∈ mixed, ∑ j, v i j * gridTail z (covers i j) q) =
          ∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q := by
        rw [← mixed.sum_attach]
        rfl
      have hacc := htail (fun i j => gridTail z (covers i j) q)
      have hcompose : fixed₀ q + fixed₁ q +
            (∑ k, ∑ d, u k d * gridTail z (out k d) q) ≤
          (∑ i, ∑ j, v i j * gridTail z (covers i j) q) +
            ∑ j ∈ Finset.range (J + 1), 4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := by
        calc
          fixed₀ q + fixed₁ q + (∑ k, ∑ d, u k d * gridTail z (out k d) q) =
              fixed₀ q + (fixed₁ q + ∑ k, ∑ d, u k d * gridTail z (out k d) q) := by
            ring
          _ ≤ fixed₀ q + ((∑ i : mixed, ∑ j, w₀ i j * gridTail z (out₀ i j) q) +
              ∑ j ∈ Finset.range (J + 1),
                4 * (L + r) / (z * (2 ^ j * Q) : ℝ)) :=
            add_le_add le_rfl (hfinal q)
          _ = fixed₀ q + (∑ i ∈ mixed, ∑ j, v i j * gridTail z (covers i j) q) +
              ∑ j ∈ Finset.range (J + 1),
                4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := by
            rw [hsum]
            dsimp only [w₀, out₀]
            ring
          _ = (∑ i, ∑ j, v i j * gridTail z (covers i j) q) +
              ∑ j ∈ Finset.range (J + 1),
                4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := by rw [hacc]
      calc
        (fixed₀ + fixed₁) q + (∑ k, ∑ d, u k d * gridTail z (out k d) q) =
            fixed₀ q + fixed₁ q + (∑ k, ∑ d, u k d * gridTail z (out k d) q) := rfl
        _ ≤ (∑ i, ∑ j, v i j * gridTail z (covers i j) q) +
            ∑ j ∈ Finset.range (J + 1),
              4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := hcompose
        _ ≤ (∑ i, ∑ j, w i j * gridTail z (covers i j) q) +
            4 * (L + r) / (z * m) +
              ∑ j ∈ Finset.range (J + 1),
                4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := by linarith [hbound q]
        _ = (∑ i, ∑ j, w i j * gridTail z (covers i j) q) +
            ∑ j ∈ Finset.range (Nat.succ J + 1),
              4 * (L + r) / (z * (2 ^ j * Q) : ℝ) := by
          have hlast :
              (∑ j ∈ Finset.range (Nat.succ J + 1),
                4 * (L + r) / (z * (2 ^ j * Q) : ℝ)) =
              (∑ j ∈ Finset.range (J + 1),
                4 * (L + r) / (z * (2 ^ j * Q) : ℝ)) +
              4 * (L + r) / (z * (2 ^ (J + 1) * Q) : ℝ) := by
            convert Finset.sum_range_succ
              (fun j => 4 * (L + r) / (z * (2 ^ j * Q) : ℝ)) (J + 1) using 1
          rw [hlast]
          dsimp only [m]
          push_cast
          simp only [pow_succ]
          ring


private lemma geometric_compression_loss_le {z A : ℝ} (hz : 0 < z) (hA : 0 ≤ A)
    (Q : ℕ) (hQ : 0 < Q) (J : ℕ) :
    (∑ j ∈ Finset.range J, 4 * A / (z * (2 ^ j * Q) : ℝ)) ≤ 8 * A / (z * Q) := by
  have hQreal : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hbase : 0 ≤ 4 * A / (z * Q) :=
    div_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg hz.le hQreal.le)
  have hterm (j : ℕ) : 4 * A / (z * (2 ^ j * Q) : ℝ) =
      (4 * A / (z * Q)) * ((1 : ℝ) / 2) ^ j := by
    have hpow : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    simp [hpow]
  have hsum : (∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
    have hp0 : 0 ≤ ((1 : ℝ) / 2) ^ J := by positivity
    have hp1 : ((1 : ℝ) / 2) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have heq : (((1 : ℝ) / 2) ^ J - 1) / ((1 : ℝ) / 2 - 1) =
        2 * (1 - ((1 : ℝ) / 2) ^ J) := by
      field_simp
      ring
    rw [heq]
    nlinarith
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc
    (4 * A / (z * Q)) * ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j ≤
        (4 * A / (z * Q)) * 2 := mul_le_mul_of_nonneg_left hsum hbase
    _ = 8 * A / (z * Q) := by ring

/-- The first phase of simultaneous rounding ends with at most `Q` active
pieces.  Every tail of the frozen choices plus the active mixture exceeds its
original expectation by at most `8 * (L + r) / (z * Q)`. -/
theorem exists_iterated_compression_eight (J Q : ℕ) (hQ : 0 < Q)
    {I X : Type} [Fintype I] [DecidableEq I]
    {C : I → Type} [∀ i, Fintype (C i)] {b : ℕ}
    {z L r : ℝ} (hz : 0 < z) (hLr : 0 < L + r)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ covers i j → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((covers i j).map CoverBall.radius).sum ≤ L + r)
    (hpieces : Fintype.card I ≤ 2 ^ (J + 1) * Q) :
    ∃ (K : Type) (_ : Fintype K) (D : K → Type) (_ : ∀ k, Fintype (D k))
      (out : (k : K) → D k → List (CoverBall X)) (u : (k : K) → D k → ℝ)
      (fixed : Fin b → ℝ),
      Fintype.card K ≤ Q ∧
      (∀ k d, 0 ≤ u k d) ∧
      (∀ k, ∑ d, u k d = 1) ∧
      ∀ q : Fin b, fixed q + (∑ k, ∑ d, u k d * gridTail z (out k d) q) ≤
        (∑ i, ∑ j, w i j * gridTail z (covers i j) q) + 8 * (L + r) / (z * Q) := by
  obtain ⟨K, instK, D, instD, out, u, fixed, hK, hu, huunit, hfinal⟩ :=
    exists_iterated_compression J Q hQ hz hLr covers w hw hunit hgrid hnormalized hpieces
  refine ⟨K, instK, D, instD, out, u, fixed, hK, hu, huunit, fun q => ?_⟩
  exact (hfinal q).trans (add_le_add le_rfl
    (geometric_compression_loss_le hz hLr.le Q hQ (J + 1)))

end Burning.TailCountReduction

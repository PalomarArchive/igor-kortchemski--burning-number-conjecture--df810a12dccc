module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

namespace Burning

open Set
open scoped BigOperators

variable {I D : Type*} [Fintype I] [Fintype D]
variable {C : I → Type*} [∀ i, Fintype (C i)]

private def coverageMap (a : (i : I) → C i → D → ℝ) :
    ((i : I) → C i → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun u d := ∑ i, ∑ c, u i c * a i c d
  map_add' u v := by
    ext d
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' t u := by
    ext d
    simp [mul_assoc, Finset.mul_sum]

private def budgetSet (cap : I → ℝ) : Set ((i : I) → C i → ℝ) :=
  Set.pi univ fun i =>
    (Set.pi univ fun _ : C i => Icc 0 (cap i)) ∩
      {u | ∑ c, u c ≤ cap i}

omit [Fintype I] in
private theorem budgetSet_compact (cap : I → ℝ) :
    IsCompact (budgetSet (C := C) cap) := by
  refine isCompact_univ_pi fun i => (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
  exact isClosed_le (continuous_finsetSum _ (fun c _ => continuous_apply c)) continuous_const

omit [Fintype I] in
private theorem budgetSet_convex (cap : I → ℝ) : Convex ℝ (budgetSet (C := C) cap) := by
  refine convex_pi fun i _ => (convex_pi fun _ _ => convex_Icc _ _).inter ?_
  intro u hu v hv s t hs ht htotal
  change ∑ c, u c ≤ cap i at hu
  change ∑ c, v c ≤ cap i at hv
  change ∑ c, (s * u c + t * v c) ≤ cap i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ s * cap i + t * cap i :=
      add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
    _ = cap i := by rw [← add_mul, htotal, one_mul]

omit [Fintype I] in
private theorem budgetSet_spec {cap : I → ℝ} {a : (i : I) → C i → ℝ}
    (ha : a ∈ budgetSet cap) :
    (∀ i c, 0 ≤ a i c) ∧ ∀ i, ∑ c, a i c ≤ cap i := by
  exact ⟨fun i c => ((ha i (mem_univ _)).1 c (mem_univ _)).1,
    fun i => (ha i (mem_univ _)).2⟩

/-- Finite covering duality with separate budgets for the bins of columns.
The input matrix is indexed first by bin, then by column, then by demand.
Infeasibility yields nonnegative demand weights and nonnegative bin prices. -/
theorem exists_prices_of_infeasible [∀ i, Nonempty (C i)]
    (a : (i : I) → C i → D → ℝ) (ha : ∀ i c d, 0 ≤ a i c d)
    (cap : I → ℝ) (hcap : ∀ i, 0 ≤ cap i)
    (hbad : ¬ ∃ u : (i : I) → C i → ℝ, (∀ i c, 0 ≤ u i c) ∧
      (∀ i, ∑ c, u i c ≤ cap i) ∧
      (∀ d, 1 ≤ ∑ i, ∑ c, u i c * a i c d)) :
    ∃ (w : D → ℝ) (price : I → ℝ), (∀ d, 0 ≤ w d) ∧
      (∀ i, 0 ≤ price i) ∧
      (∀ i c, ∑ d, w d * a i c d ≤ price i) ∧
      ∑ i, cap i * price i < ∑ d, w d := by
  classical
  let L := coverageMap a
  let K := L '' budgetSet (C := C) cap
  let Q : Set (D → ℝ) := Set.pi univ fun _ => Ici 1
  have hK : IsCompact K := (budgetSet_compact cap).image L.continuous_of_finiteDimensional
  have hKconv : Convex ℝ K := (budgetSet_convex cap).linear_image L
  have hQ : IsClosed Q := isClosed_set_pi fun _ _ => isClosed_Ici
  have hQconv : Convex ℝ Q := convex_pi fun _ _ => convex_Ici _
  have hdisj : Disjoint K Q := by
    rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ hz
    exact hbad ⟨u, (budgetSet_spec hu).1, (budgetSet_spec hu).2,
      fun d => hz d (mem_univ _)⟩
  obtain ⟨f, low, high, hlow, hgap, hhigh⟩ :=
    geometric_hahn_banach_compact_closed hKconv hK hQconv hQ hdisj
  let w (d : D) : ℝ := f (Pi.single d 1)
  have f_apply (x : D → ℝ) : f x = ∑ d, w d * x d := by
    calc
      f x = f (∑ d, Pi.single d (x d)) := by rw [Finset.univ_sum_single]
      _ = ∑ d, f (Pi.single d (x d)) := map_sum _ _ _
      _ = ∑ d, w d * x d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [show Pi.single d (x d) = x d • (Pi.single d 1 : D → ℝ) by
          ext e
          by_cases h : e = d
          · subst e; simp
          · simp [Pi.single_eq_of_ne h]]
        simp [w, mul_comm]
  have hw (d : D) : 0 ≤ w d := by
    by_contra! hneg
    let s : ℝ := max 0 ((high - f 1) / w d)
    have hs : 0 ≤ s := le_max_left _ _
    have hsq : (1 : D → ℝ) + s • Pi.single d 1 ∈ Q := by
      intro e _
      change 1 ≤ 1 + s * (Pi.single d (1 : ℝ) : D → ℝ) e
      have hsingle : (0 : D → ℝ) ≤ Pi.single d 1 := Pi.single_nonneg.mpr zero_le_one
      exact le_add_of_nonneg_right (mul_nonneg hs (hsingle e))
    have hh := hhigh _ hsq
    rw [map_add, map_smul] at hh
    change high < f 1 + s * w d at hh
    have hh' : s * w d ≤ high - f 1 := by
      have h := mul_le_mul_of_nonpos_right (le_max_right 0 ((high - f 1) / w d)) hneg.le
      rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at h
    linarith
  let mass (i : I) (c : C i) := ∑ d, w d * a i c d
  have hmax (i : I) : ∃ c : C i, ∀ b : C i, mass i b ≤ mass i c := by
    obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (C i))
      (mass i) Finset.univ_nonempty
    exact ⟨c, fun b => hc b (Finset.mem_univ _)⟩
  choose best hbest using hmax
  let u (i : I) : C i → ℝ := Pi.single (best i) (cap i)
  have hu : u ∈ budgetSet (C := C) cap := by
    intro i _
    constructor
    · intro c _
      by_cases hc : c = best i
      · subst c
        simpa [u] using hcap i
      · simp [u, Pi.single_eq_of_ne hc, hcap]
    · change ∑ c, Pi.single (best i) (cap i) c ≤ cap i
      simp
  have hLu (d : D) : L u d = ∑ i, cap i * a i (best i) d := by
    change (∑ i, ∑ c, u i c * a i c d) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (best i)]
    · simp [u]
    · intro b _ hb
      simp [u, Pi.single_eq_of_ne hb]
    · simp
  have hbound := (hlow (L u) ⟨u, hu, rfl⟩).trans
    (hgap.trans (hhigh 1 (fun _ _ => le_rfl)))
  rw [f_apply, f_apply] at hbound
  simp only [Pi.one_apply, mul_one, hLu, Finset.mul_sum] at hbound
  rw [Finset.sum_comm] at hbound
  refine ⟨w, fun i => mass i (best i), hw,
    fun i => Finset.sum_nonneg fun d _ => mul_nonneg (hw d) (ha i (best i) d),
    hbest, ?_⟩
  simpa only [mass, Finset.mul_sum, mul_left_comm] using hbound

end Burning

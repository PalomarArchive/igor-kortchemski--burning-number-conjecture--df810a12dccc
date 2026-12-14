module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

namespace Burning

open scoped BigOperators

private noncomputable def realSupport {A : Type*} [Fintype A] (x : A → ℝ) : Finset A :=
  Finset.univ.filter fun a => x a ≠ 0

private theorem mem_realSupport {A : Type*} [Fintype A] {x : A → ℝ} {a : A} :
    a ∈ realSupport x ↔ x a ≠ 0 := by
  classical
  simp [realSupport]

private noncomputable def extendSupport {A : Type*} [Fintype A] [DecidableEq A]
    (s : Finset A) (v : s → ℝ) : A → ℝ :=
  fun a => if h : a ∈ s then v ⟨a, h⟩ else 0

private theorem extendSupport_eq_sum {A : Type*} [Fintype A] [DecidableEq A]
    (s : Finset A) (v : s → ℝ) :
    extendSupport s v = ∑ a : s, v a • Pi.single (a : A) (1 : ℝ) := by
  classical
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases ha : a ∈ s
  · rw [Fintype.sum_eq_single (⟨a, ha⟩ : s)]
    · simp [extendSupport, ha]
    · intro b hba
      have hne : a ≠ (b : A) := fun h => hba (Subtype.ext h.symm)
      simp [hne]
  · have he : extendSupport s v a = 0 := by simp [extendSupport, ha]
    rw [he]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hne : (b : A) ≠ a := fun h => ha (h ▸ b.property)
    simp [Ne.symm hne]

private theorem map_extendSupport {A V : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup V] [Module ℝ V] (L : (A → ℝ) →ₗ[ℝ] V)
    (s : Finset A) (v : s → ℝ) :
    L (extendSupport s v) = ∑ a : s, v a • L (Pi.single (a : A) (1 : ℝ)) := by
  rw [extendSupport_eq_sum, map_sum]
  simp only [map_smul]

/-- A null direction supported on the support of a nonnegative vector can be
followed until one coordinate becomes zero, without losing nonnegativity. -/
private theorem exists_perturbation_support_lt {A V : Type*} [Fintype A]
    [AddCommGroup V] [Module ℝ V] (L : (A → ℝ) →ₗ[ℝ] V)
    (y w : A → ℝ) (hy : ∀ a, 0 ≤ y a)
    (hw : ∀ a, a ∉ realSupport y → w a = 0) (hLw : L w = 0)
    {a : A} (ha : a ∈ realSupport y) (hwa : w a < 0) :
    ∃ z : A → ℝ, (∀ b, 0 ≤ z b) ∧ L z = L y ∧
      (realSupport z).card < (realSupport y).card := by
  classical
  let negative := (realSupport y).filter fun b => w b < 0
  have hnegative : negative.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hwa⟩⟩
  obtain ⟨a₀, ha₀, hmin⟩ := negative.exists_min_image
    (fun b => -y b / w b) hnegative
  have ha₀mem := (Finset.mem_filter.mp ha₀).1
  have ha₀neg := (Finset.mem_filter.mp ha₀).2
  let t := -y a₀ / w a₀
  have ht : 0 ≤ t := div_nonneg_of_nonpos (neg_nonpos.mpr (hy a₀)) ha₀neg.le
  let z := fun b => y b + t * w b
  have hza₀ : z a₀ = 0 := by
    dsimp [z, t]
    rw [div_mul_cancel₀ _ (ne_of_lt ha₀neg)]
    ring
  have hznonneg : ∀ b, 0 ≤ z b := by
    intro b
    by_cases hb : 0 ≤ w b
    · exact add_nonneg (hy b) (mul_nonneg ht hb)
    · have hbneg : w b < 0 := lt_of_not_ge hb
      have hbmem : b ∈ realSupport y := by
        by_contra hbmem
        rw [hw b hbmem] at hbneg
        exact (lt_irrefl 0 hbneg)
      have hbnegative : b ∈ negative := Finset.mem_filter.mpr ⟨hbmem, hbneg⟩
      have hle := hmin b hbnegative
      have hmul := mul_le_mul_of_nonpos_right hle hbneg.le
      rw [div_mul_cancel₀ _ (ne_of_lt hbneg)] at hmul
      dsimp [z, t]
      linarith
  have hsubset : realSupport z ⊆ realSupport y := by
    intro b hb
    rw [mem_realSupport] at hb ⊢
    intro hyb
    apply hb
    have hbmem : b ∉ realSupport y := by
      simpa only [mem_realSupport, not_not] using hyb
    simp [z, hyb, hw b hbmem]
  have hstrict : realSupport z ⊂ realSupport y :=
    (Finset.ssubset_iff_of_subset hsubset).mpr ⟨a₀, ha₀mem, by
      simpa only [mem_realSupport, not_not] using hza₀⟩
  refine ⟨z, hznonneg, ?_, Finset.card_lt_card hstrict⟩
  have hzy : z = y + t • w := by
    ext b
    simp [z]
  calc
    L z = L y + t • L w := by rw [hzy, map_add, map_smul]
    _ = L y := by rw [hLw]; simp

/-- Every nonnegative finite vector has another nonnegative vector with the same
image under `L` and at most `finrank ℝ V` nonzero coordinates. -/
theorem exists_nonneg_support_card_le_finrank {A V : Type*} [Fintype A]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (L : (A → ℝ) →ₗ[ℝ] V) (x : A → ℝ) (hx : ∀ a, 0 ≤ x a) :
    ∃ y : A → ℝ, (∀ a, 0 ≤ y a) ∧ L y = L x ∧
      (Finset.univ.filter fun a => y a ≠ 0).card ≤ Module.finrank ℝ V := by
  classical
  let sizes : Set ℕ := {n | ∃ y : A → ℝ, (∀ a, 0 ≤ y a) ∧ L y = L x ∧
    (realSupport y).card = n}
  have hsizes : sizes.Nonempty := ⟨(realSupport x).card, x, hx, rfl, rfl⟩
  obtain ⟨y, hy, hyL, hycard⟩ := Nat.sInf_mem hsizes
  refine ⟨y, hy, hyL, ?_⟩
  suffices (realSupport y).card ≤ Module.finrank ℝ V by
    simpa only [realSupport]
  by_contra! hlarge
  have hdep : ¬ LinearIndependent ℝ
      (fun a : realSupport y => L (Pi.single (a : A) (1 : ℝ))) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hcard
    exact (Nat.not_le_of_lt hlarge) hcard
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨v, hv, a, ha⟩ := hdep
  let w₀ := extendSupport (realSupport y) v
  have hLw₀ : L w₀ = 0 := by
    rw [map_extendSupport]
    exact hv
  let ε : ℝ := if v a < 0 then 1 else -1
  let w := ε • w₀
  have hwa : w (a : A) < 0 := by
    have hne : v a ≠ 0 := ha
    change ε * w₀ (a : A) < 0
    have hw₀ : w₀ (a : A) = v a := by simp [w₀, extendSupport]
    rw [hw₀]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · simp [ε, hneg]
    · simp [ε, not_lt.mpr hpos.le, hpos]
  have hLw : L w = 0 := by
    change L (ε • w₀) = 0
    rw [map_smul, hLw₀, smul_zero]
  have hwsupport : ∀ b, b ∉ realSupport y → w b = 0 := by
    intro b hb
    simp [w, w₀, extendSupport, hb]
  obtain ⟨z, hz, hzL, hzcard⟩ := exists_perturbation_support_lt L y w hy hwsupport hLw
    a.property hwa
  have hmin : sInf sizes ≤ (realSupport z).card :=
    Nat.sInf_le ⟨z, hz, hzL.trans hyL, rfl⟩
  rw [hycard] at hzcard
  omega

private noncomputable def mixtureConstraint {I B : Type*} [Fintype I] [Fintype B]
    {C : I → Type*} [∀ i, Fintype (C i)] (a : (Σ i, C i) → B → ℝ) :
    ((Σ i, C i) → ℝ) →ₗ[ℝ] (I → ℝ) × (B → ℝ) where
  toFun x := (fun i => ∑ c, x ⟨i, c⟩, fun b => ∑ ic, x ic * a ic b)
  map_add' x y := by
    apply Prod.ext
    · funext i
      change (∑ c, (x ⟨i, c⟩ + y ⟨i, c⟩)) =
        (∑ c, x ⟨i, c⟩) + ∑ c, y ⟨i, c⟩
      exact Finset.sum_add_distrib
    · funext b
      change (∑ ic, (x ic + y ic) * a ic b) =
        (∑ ic, x ic * a ic b) + ∑ ic, y ic * a ic b
      simp only [add_mul, Finset.sum_add_distrib]
  map_smul' t x := by
    apply Prod.ext
    · funext i
      change (∑ c, t * x ⟨i, c⟩) = t * ∑ c, x ⟨i, c⟩
      rw [Finset.mul_sum]
    · funext b
      change (∑ ic, (t * x ic) * a ic b) = t * ∑ ic, x ic * a ic b
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ic _
      rw [mul_assoc]

/-- A nonnegative mixture of finitely many alternatives, grouped by pieces,
can be thinned without changing either the mass on each piece or the bin
loads. Its number of positive alternatives is at most pieces plus bins. -/
theorem exists_mixture_support_reduction {I B : Type*} [Fintype I] [Fintype B]
    {C : I → Type*} [∀ i, Fintype (C i)] (a : (Σ i, C i) → B → ℝ)
    (x : (Σ i, C i) → ℝ) (hx : ∀ ic, 0 ≤ x ic) :
    ∃ y : (Σ i, C i) → ℝ, (∀ ic, 0 ≤ y ic) ∧
      (∀ i, ∑ c, y ⟨i, c⟩ = ∑ c, x ⟨i, c⟩) ∧
      (∀ b, ∑ ic, y ic * a ic b = ∑ ic, x ic * a ic b) ∧
      (Finset.univ.filter fun ic => y ic ≠ 0).card ≤ Fintype.card I + Fintype.card B := by
  obtain ⟨y, hy, hyL, hycard⟩ := exists_nonneg_support_card_le_finrank
    (mixtureConstraint a) x hx
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · exact congrFun (congrArg Prod.fst hyL)
  · exact congrFun (congrArg Prod.snd hyL)
  · simpa using hycard

end Burning

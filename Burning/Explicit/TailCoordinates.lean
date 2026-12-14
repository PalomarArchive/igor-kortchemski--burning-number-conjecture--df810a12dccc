module

public import Mathlib
public import Burning.Explicit.TailCompression

public section

namespace Burning
namespace TailCoordinates

open scoped BigOperators

private lemma val_le_of_strictMono {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f)
    (i : Fin n) : i.val ≤ f i := by
  let s := (Finset.Iic i).image f
  have hs : s ⊆ Finset.range (f i + 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hji : j ≤ i := Finset.mem_Iic.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf.monotone hji))
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hf.injective] at hc
  simpa using hc

private lemma range_sum_le_sum (s : Finset ℕ) :
    (∑ k ∈ Finset.range s.card, k) ≤ ∑ x ∈ s, x := by
  let e := s.orderEmbOfFin rfl
  calc
    (∑ k ∈ Finset.range s.card, k) = ∑ i : Fin s.card, i.val :=
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => k) s.card).symm
    _ ≤ ∑ i : Fin s.card, e i :=
      Finset.sum_le_sum fun i _ => val_le_of_strictMono (fun i => e i) e.strictMono i
    _ = ∑ x ∈ s, x := by
      apply Finset.sum_bij (fun i _ => e i)
      · intro i hi
        exact s.orderEmbOfFin_mem rfl i
      · intro i hi k hk hik
        exact e.injective hik
      · intro x hx
        have hx' : x ∈ Set.range e := by
          rw [show Set.range e = s from s.range_orderEmbOfFin rfl]
          exact hx
        obtain ⟨i, hi⟩ := hx'
        exact ⟨i, Finset.mem_univ _, hi⟩
      · intro i hi
        rfl

private lemma gauss_real (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => simp
  | succ n =>
      have h := Finset.sum_range_id_mul_two (n + 1)
      simp only [Nat.add_sub_cancel] at h
      have hr : (∑ k ∈ Finset.range (n + 1), (k : ℝ)) * 2 =
          (((n + 1) * n : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast h
      push_cast at hr
      push_cast
      linarith

private lemma triangular_real_le_sum (s : Finset ℕ) :
    (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 ≤ ∑ x ∈ s, (x : ℝ) := by
  rw [← gauss_real]
  have h : (((∑ k ∈ Finset.range s.card, k) : ℕ) : ℝ) ≤
      (((∑ x ∈ s, x) : ℕ) : ℝ) := by
    exact_mod_cast range_sum_le_sum s
  simpa only [Nat.cast_sum] using h

/-- A nonnegative antitone tail with small total mass has a set of at most `m`
retained coordinates such that every coordinate is approximated from the left
by a retained coordinate, with additive error at most `ε`. -/
theorem exists_retained_coordinates {b m : ℕ} (t : Fin b → ℝ)
    (ht : ∀ i, 0 ≤ t i) (_hanti : Antitone t) {ε : ℝ} (hε : 0 < ε)
    (hsum : (∑ i, t i) < ε * (m : ℝ) * ((m : ℝ) + 1) / 2) :
    ∃ R : Finset (Fin b), R.card ≤ m ∧
      ∀ i, ∃ j ∈ R, j ≤ i ∧ t j ≤ t i + ε := by
  classical
  let bucket : Fin b → ℕ := fun i => ⌊t i / ε⌋₊
  let R : Finset (Fin b) := Finset.univ.filter fun i =>
    ∀ j, j < i → bucket j ≠ bucket i
  have hRinj : Set.InjOn bucket R := by
    intro i hi k hk hik
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Finset.mem_filter.mp hk).2 i hlt hik
    · exact (Finset.mem_filter.mp hi).2 k hgt hik.symm
  have hcardImage : (R.image bucket).card = R.card :=
    Finset.card_image_of_injOn hRinj
  have htri : (R.card : ℝ) * ((R.card : ℝ) - 1) / 2 ≤
      ∑ i ∈ R, (bucket i : ℝ) := by
    rw [← hcardImage]
    simpa only [Finset.sum_image hRinj] using triangular_real_le_sum (R.image bucket)
  have hlower : ε * ((R.card : ℝ) * ((R.card : ℝ) - 1) / 2) ≤ ∑ i, t i := by
    calc
      ε * ((R.card : ℝ) * ((R.card : ℝ) - 1) / 2) ≤
          ε * ∑ i ∈ R, (bucket i : ℝ) := mul_le_mul_of_nonneg_left htri hε.le
      _ = ∑ i ∈ R, ε * (bucket i : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ R, t i := by
        apply Finset.sum_le_sum
        intro i hi
        have hfloor := Nat.floor_le (div_nonneg (ht i) hε.le)
        have hfloor' : ((bucket i : ℕ) : ℝ) ≤ t i / ε := hfloor
        have := mul_le_mul_of_nonneg_left hfloor' hε.le
        calc
          ε * (bucket i : ℝ) ≤ ε * (t i / ε) := this
          _ = t i := by field_simp
      _ ≤ ∑ i, t i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi hRi
        exact ht i
  have hcard : R.card ≤ m := by
    by_contra hnot
    have hm : m + 1 ≤ R.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hmn : (m : ℝ) + 1 ≤ (R.card : ℝ) := by exact_mod_cast hm
    have hprod : ((m : ℝ) + 1) * m ≤
        (R.card : ℝ) * ((R.card : ℝ) - 1) := by
      apply mul_le_mul hmn (by linarith) (by positivity) (by positivity)
    have htriangle : ε * (m : ℝ) * ((m : ℝ) + 1) / 2 ≤
        ε * ((R.card : ℝ) * ((R.card : ℝ) - 1) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hprod hε.le
      nlinarith
    exact (not_lt_of_ge (htriangle.trans hlower)) hsum
  refine ⟨R, hcard, fun i => ?_⟩
  let same : Finset (Fin b) := Finset.univ.filter fun j => bucket j = bucket i
  have hne : same.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let j := same.min' hne
  have hjmem : j ∈ same := Finset.min'_mem same hne
  have hjb : bucket j = bucket i := (Finset.mem_filter.mp hjmem).2
  have hji : j ≤ i := Finset.min'_le same i (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rfl⟩)
  have hjR : j ∈ R := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun k hkj => ?_⟩
    intro hkb
    have hk : k ∈ same := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hkb.trans hjb⟩
    exact (not_le_of_gt hkj) (Finset.min'_le same k hk)
  refine ⟨j, hjR, hji, ?_⟩
  have hdiv : t j / ε < t i / ε + 1 := by
    calc
      t j / ε < (bucket j : ℝ) + 1 := Nat.lt_floor_add_one _
      _ = (bucket i : ℝ) + 1 := by rw [hjb]
      _ ≤ t i / ε + 1 := add_le_add (Nat.floor_le (div_nonneg (ht i) hε.le)) le_rfl
  have hdiff : (t j - t i) / ε < 1 := by
    rw [sub_div]
    linarith
  simpa only [add_comm] using (sub_lt_iff_lt_add.mp ((div_lt_one hε).mp hdiff)).le


/-- Compress a nonnegative mixture while retaining at most `m` mixed pieces and
controlling every antitone tail coordinate to within `ε`. The mixture is exactly
preserved at the selected coordinates; antitonicity transports the resulting
approximation to all coordinates. -/
theorem exists_mixture_compression_with_retained_coordinates
    {I : Type*} [Fintype I] [DecidableEq I] {C : I → Type*} [∀ i, Fintype (C i)]
    {b m : ℕ} (a : (i : I) → C i → Fin b → ℝ) (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (ha : ∀ i j k, 0 ≤ a i j k) (haanti : ∀ i j, Antitone (a i j))
    {ε : ℝ} (hε : 0 < ε)
    (hsum : (∑ k, ∑ i, ∑ j, w i j * a i j k) <
      ε * (m : ℝ) * ((m : ℝ) + 1) / 2) :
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
      ∀ k, (∑ i, ∑ j, v i j * a i j k) ≤
        (∑ i, ∑ j, w i j * a i j k) + ε := by
  classical
  let t : Fin b → ℝ := fun k => ∑ i, ∑ j, w i j * a i j k
  have ht (k : Fin b) : 0 ≤ t k := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hw i j) (ha i j k)
  have htanti : Antitone t := by
    intro k l hkl
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (haanti i j hkl) (hw i j)
  have hsum' : (∑ k, t k) < ε * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    simpa only [t] using hsum
  obtain ⟨R, hRcard, hrep⟩ := exists_retained_coordinates t ht htanti hε hsum'
  obtain ⟨v, mixed, choice, hv, hvunit, hvload, hmixed, hpureUnit, hpure, htail⟩ :=
    TailCompression.exists_mixture_compression
      (B := {k : Fin b // k ∈ R}) (fun i j k => a i j k.1) w hw hunit
  refine ⟨v, mixed, choice, hv, hvunit, ?_, hpureUnit, hpure, htail, fun k => ?_⟩
  · exact hmixed.trans (by simpa using hRcard)
  obtain ⟨l, hlR, hlk, hlapprox⟩ := hrep k
  have hnew : (∑ i, ∑ j, v i j * a i j k) ≤ ∑ i, ∑ j, v i j * a i j l := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (haanti i j hlk) (hv i j)
  calc
    (∑ i, ∑ j, v i j * a i j k) ≤ ∑ i, ∑ j, v i j * a i j l := hnew
    _ = ∑ i, ∑ j, w i j * a i j l := hvload ⟨l, hlR⟩
    _ ≤ (∑ i, ∑ j, w i j * a i j k) + ε := hlapprox

end TailCoordinates
end Burning

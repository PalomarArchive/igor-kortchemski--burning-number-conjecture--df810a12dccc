module

public import Burning.SweepSchedule
public import Burning.SweepMultiplicity

public section

namespace Burning

open Set Finset SweepOverlap SweepMultiplicity

/-- Some open third of the diameter has at most a third of the total graft
length. The two division points can be assigned arbitrarily. -/
theorem exists_light_third {ι : Type*} [Fintype ι] (position length : ι → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hlen : ∀ i, 0 ≤ length i) :
    ∃ L R : ℝ, 0 ≤ L ∧ 0 ≤ R ∧ L + R = 2 * D / 3 ∧
      ∀ s : Finset ι, (∀ i ∈ s, L < position i ∧ position i < D - R) →
        ∑ i ∈ s, length i ≤ (∑ i, length i) / 3 := by
  classical
  let part (x : ℝ) : Fin 3 := if x < D / 3 then 0 else if x < 2 * D / 3 then 1 else 2
  let E (j : Fin 3) : ℝ := ∑ i ∈ Finset.univ with part (position i) = j, length i
  have hsum : ∑ j, E j = ∑ i, length i := Finset.sum_fiberwise _ _ _
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) E Finset.univ_nonempty
  have hsmall : E j ≤ (∑ i, length i) / 3 := by
    rw [← hsum, Fin.sum_univ_three]
    linarith [hj 0 (Finset.mem_univ _), hj 1 (Finset.mem_univ _), hj 2 (Finset.mem_univ _)]
  have sub (j : Fin 3) (s : Finset ι) (h : ∀ i ∈ s, part (position i) = j) :
      ∑ i ∈ s, length i ≤ E j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩) (fun i _ _ => hlen i)
  fin_cases j
  · refine ⟨0, 2 * D / 3, le_rfl, by linarith, by ring, ?_⟩
    intro s hs
    apply (sub 0 s ?_).trans hsmall
    intro i hi
    have hb : position i < D / 3 := by linarith [(hs i hi).2]
    simp [part, hb]
  · refine ⟨D / 3, D / 3, by linarith, by linarith, by ring, ?_⟩
    intro s hs
    apply (sub 1 s ?_).trans hsmall
    intro i hi
    have ha : ¬ position i < D / 3 := by linarith [(hs i hi).1]
    have hb : position i < 2 * D / 3 := by linarith [(hs i hi).2]
    simp [part, ha, hb]
  · refine ⟨2 * D / 3, 0, by linarith, le_rfl, by ring, ?_⟩
    intro s hs
    apply (sub 2 s ?_).trans hsmall
    intro i hi
    have ha : ¬ position i < D / 3 := by linarith [(hs i hi).1]
    have hb : ¬ position i < 2 * D / 3 := by linarith [(hs i hi).1]
    simp [part, ha, hb]

namespace ShallowDiameter.SweepRun

variable {X ι : Type*} [MetricSpace X] [Fintype ι] {S : Set X} {D H : ℝ}
variable {A : ShallowDiameter (ι := ι) S D H} {d k lo hi : ℝ}

/-- The used widths equal net advance up to the summed overlap bound. -/
theorem sum_widths_le {s t : SweepState ι} (P : SweepRun A d k lo hi s t) :
    ∑ j ∈ P.labels, oddWidth j ≤ t.front - s.front + 2 * H * P.labels.card := by
  rw [P.advance]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ P.labels, 2 * H := Finset.sum_le_sum P.overlap_le_height
    _ = _ := by simp [mul_comm]

/-- Uniform width bounds allow a sweep until it reaches its target or the
remaining diameter is shorter than the prescribed fitting margin. -/
theorem exists_cutoff_run (s : SweepState ι) (stock : Finset ℕ) {target margin : ℝ}
    (hk : 0 < k) (hH : 0 ≤ H) (hmargin : hi ≤ margin)
    (hfrom : 0 ≤ s.front) (hto : d ≤ D) (hfit : s.front ≤ d)
    (hleft : ∀ i ∈ s.remaining, s.front ≤ A.toShallowSweepFamily.leftEndpoint i)
    (hwidth : ∀ j ∈ stock, oddWidth j ∈ Icc lo hi)
    (hstock : ∀ (t : SweepState ι) (P : SweepRun A d k lo hi s t),
      P.labels ⊆ stock → t.front < target → margin ≤ d - t.front → k / 30 ≤ (stock \ t.used).card) :
    ∃ t, ∃ P : SweepRun A d k lo hi s t,
      (target ≤ t.front ∨ d - t.front < margin) ∧
      t.front ≤ max s.front (target + hi) ∧ P.labels ⊆ stock ∧
      ∀ j ∈ P.labels, P.starts j < target := by
  let valid (t : SweepState ι) := t.front ≤ max s.front (target + hi)
  let stop (t : SweepState ι) := target ≤ t.front ∨ d - t.front < margin
  have hcan (t : SweepState ι) (P : SweepRun A d k lo hi s t)
      (_ : valid t) (hPstock : P.labels ⊆ stock) (_ : ∀ j ∈ P.labels, P.starts j ∈ Iio target) (ht : ¬ stop t) :
      t.front ∈ Iio target ∧ ∃ allowed : Finset ℕ,
        allowed ⊆ stock \ t.used ∧ k / 30 ≤ allowed.card ∧
        (∀ j ∈ allowed, oddWidth j ∈ Icc lo hi ∧ t.front + oddWidth j ≤ d ∧
          valid (afterStep A t j)) := by
    change ¬ (target ≤ t.front ∨ d - t.front < margin) at ht
    have hl := lt_of_not_ge (not_or.mp ht).1
    have hs := le_of_not_gt (not_or.mp ht).2
    refine ⟨hl, stock \ t.used, Finset.Subset.rfl, hstock t P hPstock hl hs, ?_⟩
    intro j hj
    have hwidth' := hwidth j (Finset.mem_sdiff.mp hj).1
    refine ⟨hwidth', by linarith [hwidth'.2], ?_⟩
    have he := A.toShallowSweepFamily.correctedEndpoint_le t.remaining (t.front + oddWidth j)
    exact he.trans ((by linarith [hwidth'.2] : t.front + oddWidth j ≤ target + hi).trans
      (le_max_right _ _))
  obtain ⟨t, P, hv, hs, hp, hw⟩ := exists_run_until_stopped s stock (Iio target)
    stop valid hk hH hfrom hto hfit (le_max_left _ _) hleft hcan
  exact ⟨t, P, hs, hv, hp, hw⟩

/-- Every label advances by at least the minimum width less twice the
height bound, measured in total over the run. -/
theorem card_mul_minAdvance_le {s t : SweepState ι} (P : SweepRun A d k lo hi s t) :
    (P.labels.card : ℝ) * (lo - 2 * H) ≤ t.front - s.front := by
  have hwidth : (P.labels.card : ℝ) * lo ≤ ∑ j ∈ P.labels, oddWidth j := by
    simpa using (Finset.sum_le_sum (fun j hj => (P.width_bounds j hj).1) :
      (∑ _j ∈ P.labels, lo) ≤ ∑ j ∈ P.labels, oddWidth j)
  linarith [P.sum_widths_le]

/-- Actual overlap is bounded by the band-based accounting used to control
repeated charges to an attachment. -/
theorem sum_overlap_le_possibleCharges {s t : SweepState ι}
    (P : SweepRun A d k lo hi s t) (hk : 0 < k) (hband : lo ≤ hi) :
    ∑ j ∈ P.labels, P.overlap j ≤
      ∑ j ∈ P.labels, ∑ i, possibleCharge k (P.starts j) (A.position i) (A.height i) lo hi := by
  classical
  apply Finset.sum_le_sum
  intro j hj
  apply (P.overlap_le_average j hj).trans
  have hnonneg (i : ι) : 0 ≤ averageBound k (A.height i) := by
    unfold averageBound
    have h := A.height_nonneg i
    positivity
  have hpos (i : ι) (hi' : i ∈ P.charged j) (hstrict : 0 < A.height i) :
      Possible (P.starts j) (A.position i) (A.height i) lo hi := by
    have hw := P.charge_window j hj i hi'
    change A.position i - A.height i - hi < P.starts j ∧
      P.starts j < A.position i + A.height i - lo at hw
    use max lo (min hi (A.position i - P.starts j))
    refine ⟨le_max_left _ _, max_le hband (min_le_left _ _), ?_, ?_⟩
    · have hmin : A.position i - A.height i - P.starts j <
          min hi (A.position i - P.starts j) := lt_min (by linarith [hw.1]) (by linarith)
      linarith [hmin.trans_le (le_max_right lo (min hi (A.position i - P.starts j)))]
    · have hmax : max lo (min hi (A.position i - P.starts j)) <
          A.position i + A.height i - P.starts j :=
        max_lt (by linarith [hw.2]) ((min_le_right _ _).trans_lt (by linarith))
      linarith
  calc
    _ = ∑ i ∈ P.charged j, possibleCharge k (P.starts j) (A.position i) (A.height i) lo hi := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hh : 0 < A.height i
      · rw [possibleCharge, ite_eq_left (hpos i hi hh), averageBound]
      · have hz := le_antisymm (le_of_not_gt hh) (A.height_nonneg i)
        simp [possibleCharge, averageBound, hz]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
      unfold possibleCharge
      split <;> first | exact hnonneg i | exact le_rfl

/-- Account for a right sweep in the original coordinates without changing
which attachment can contribute at each step. -/
theorem sum_right_overlap_le_possibleCharges {s t : SweepState ι} {d' : ℝ}
    (P : SweepRun A.reverse d' k lo hi s t) (hk : 0 < k) (hband : lo ≤ hi) :
    ∑ j ∈ P.labels, P.overlap j ≤
      ∑ j ∈ P.labels, ∑ i, possibleCharge k (D - P.starts j - lo - hi)
        (A.position i) (A.height i) lo hi := by
  have h := P.sum_overlap_le_possibleCharges hk hband
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi'
  have heq : Possible (P.starts j) (D - A.position i) (A.height i) lo hi ↔
      Possible (D - P.starts j - lo - hi) (A.position i) (A.height i) lo hi := by
    constructor <;> rintro ⟨w, hw₁, hw₂, hp₁, hp₂⟩ <;>
      exact ⟨lo + hi - w, by linarith, by linarith, by linarith, by linarith⟩
  by_cases hpossible : Possible (P.starts j) (D - A.position i) (A.height i) lo hi
  · have hp : Possible (P.starts j) (A.reverse.position i) (A.reverse.height i) lo hi := hpossible
    simp only [possibleCharge, ite_eq_left hp, ite_eq_left (heq.mp hpossible)]
    rfl
  · have hp : ¬ Possible (P.starts j) (A.reverse.position i) (A.reverse.height i) lo hi := hpossible
    simp only [possibleCharge, ite_eq_right hp, ite_eq_right (mt heq.mpr hpossible)]

/-- A low sweep that begins with diameter less than `5k` uses at most ten labels. -/
theorem low_card_le_ten {s t : SweepState ι} (P : SweepRun A d k (k / 2) (3 * k / 4) s t)
    (hk : 0 < k) (hH : H = k / 256) (hd : d - s.front < 5 * k) : P.labels.card ≤ 10 := by
  by_contra! hcount
  have hm : (11 : ℝ) ≤ P.labels.card := by exact_mod_cast hcount
  have hadvance := P.card_mul_minAdvance_le
  have hn := mul_le_mul_of_nonneg_right hm (show 0 ≤ k / 2 - 2 * H by rw [hH]; linarith)
  have hcalc := hn.trans hadvance
  rw [hH] at hcalc
  linarith [P.final_le_right]

end ShallowDiameter.SweepRun
end Burning

module

public import Burning.PriceCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Burning.PriceCalculus

open Set Metric MeasureTheory
open scoped ENNReal Interval

/-- Positive radii at which the primitive equals the square. -/
def contactRadii (M : ℝ → ℝ) : Set ℝ := {r ∈ Ioc (0 : ℝ) 1 | primitive M r = r^2}

/-- The first positive contact, which may have infimum zero. -/
noncomputable def firstContact (M : ℝ → ℝ) : ℝ := sInf (contactRadii M)

private theorem contactRadii_bddBelow (M : ℝ → ℝ) : BddBelow (contactRadii M) :=
  ⟨0, fun _ hr => hr.1.1.le⟩

private theorem contactRadii_one {M : ℝ → ℝ} (hFone : primitive M 1 = 1) :
    (1 : ℝ) ∈ contactRadii M := ⟨⟨zero_lt_one, le_rfl⟩, by simpa using hFone⟩

theorem firstContact_nonneg_le_one {M : ℝ → ℝ} (hFone : primitive M 1 = 1) :
    0 ≤ firstContact M ∧ firstContact M ≤ 1 :=
  ⟨le_csInf ⟨1, contactRadii_one hFone⟩ (fun _ hr => hr.1.1.le),
    csInf_le (contactRadii_bddBelow M) (contactRadii_one hFone)⟩

/-- At a positive first contact the square is attained, and all smaller positive radii
satisfy the strict square inequality. -/
theorem firstContact_spec {M : ℝ → ℝ} (hint : IntervalIntegrable M volume 0 1)
    (hFone : primitive M 1 = 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r^2 ≤ primitive M r) :
    firstContact M ≤ 1 ∧ primitive M (firstContact M) = (firstContact M)^2 ∧
      ∀ r ∈ Ioo (0 : ℝ) (firstContact M), r^2 < primitive M r := by
  let a := firstContact M
  have ha := (firstContact_nonneg_le_one hFone).2
  have hIcc : IntegrableOn M (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint
  have hF : ContinuousOn (primitive M) (Icc 0 1) := by
    change ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, M t) (Icc 0 1)
    have hc := intervalIntegral.continuousOn_primitive_interval
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := M) (μ := volume)
      (by simpa only [uIcc_of_le zero_le_one] using hIcc)
    simpa only [uIcc_of_le zero_le_one] using hc
  have hC : IsClosed {r ∈ Icc (0 : ℝ) 1 | primitive M r = r^2} :=
    isClosed_Icc.isClosed_eq hF (continuous_id.pow 2).continuousOn
  have hsub : contactRadii M ⊆ {r ∈ Icc (0 : ℝ) 1 | primitive M r = r^2} :=
    fun _ hr => ⟨⟨hr.1.1.le, hr.1.2⟩, hr.2⟩
  have hCmem := closure_minimal hsub hC (csInf_mem_closure
    (show (contactRadii M).Nonempty from ⟨1, contactRadii_one hFone⟩) (contactRadii_bddBelow M))
  refine ⟨ha, hCmem.2, ?_⟩
  intro r hr
  apply lt_of_le_of_ne (hFlower r ⟨hr.1.le, hr.2.le.trans ha⟩)
  intro he
  exact hr.2.not_ge (csInf_le (contactRadii_bddBelow M) ⟨⟨hr.1, hr.2.le.trans ha⟩, he.symm⟩)

/-- If the infimum of positive contacts is zero, every positive neighborhood
of zero contains a contact. -/
theorem exists_contact_below_of_firstContact_zero {M : ℝ → ℝ} (hFone : primitive M 1 = 1)
    (hzero : firstContact M = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ contactRadii M, r < δ := by
  by_contra! h
  have hδa : δ ≤ firstContact M := le_csInf ⟨1, contactRadii_one hFone⟩ (fun r hr => h r hr)
  exact (hδ.not_ge (hzero ▸ hδa))

/-- The mass has no atoms if contacts accumulate at zero. -/
theorem measure_point_zero_of_firstContact_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFone : primitive M 1 = 1) (hzero : firstContact M = 0) (x : X) :
    σ {x} = 0 := by
  have hreal : (σ {x}).toReal = 0 := by
    apply le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra! hpos
    obtain ⟨r, hr, hsmall⟩ := exists_contact_below_of_firstContact_zero hFone hzero
      (by linarith : 0 < (σ {x}).toReal / 2)
    let s := r/2
    have hr' := hr.1
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [hr'.1], by dsimp [s]; linarith [hr'.2]⟩
    have hsr : s ≤ r := by dsimp [s]; linarith [hr'.1]
    have h0s : IntervalIntegrable M volume 0 s := by
      apply hint.mono_set
      rw [uIcc_of_le hs.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hs.2.le
    have hsrInt : IntervalIntegrable M volume s r := by
      apply hint.mono_set
      rw [uIcc_of_le hsr, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hs.1.le hr'.2
    have hhead : 0 ≤ ∫ t in (0 : ℝ)..s, M t := by
      have hh := intervalIntegral.integral_mono_on_of_le_Ioo hs.1.le
        (intervalIntegrable_const (c := (0 : ℝ))) h0s
        (fun t ht => ENNReal.toReal_nonneg.trans (hprice x t ⟨ht.1, ht.2.trans hs.2⟩))
      simpa only [intervalIntegral.integral_zero] using hh
    have htail : (r-s) * M s ≤ ∫ t in s..r, M t := by
      calc
        (r-s) * M s = ∫ _t in s..r, M s := by simp
        _ ≤ ∫ t in s..r, M t := intervalIntegral.integral_mono_on_of_le_Ioo hsr
          intervalIntegrable_const hsrInt (fun t ht =>
            hmono ⟨hs.1.le, hs.2.le⟩ ⟨hs.1.le.trans ht.1.le, ht.2.le.trans hr'.2⟩ ht.1.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h0s hsrInt
    change _ = primitive M r at hsplit
    rw [hr.2] at hsplit
    have hmul : (r/2) * M s ≤ (r/2) * (2*r) := by
      dsimp [s] at htail
      nlinarith
    have hup := (mul_le_mul_iff_right₀ (by linarith [hr'.1] : 0 < r/2)).mp hmul
    have hmono : (σ {x}).toReal ≤ M s := by
      have hsub : ({x} : Set X) ⊆ closedBall x s := by
        intro y hy
        have he : y = x := hy
        subst y
        exact mem_closedBall_self hs.1.le
      exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hsub)).trans (hprice x s hs)
    linarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top σ _)

end Burning.PriceCalculus

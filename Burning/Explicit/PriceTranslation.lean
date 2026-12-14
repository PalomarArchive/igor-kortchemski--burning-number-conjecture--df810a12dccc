/-
Scalar integral estimates used in the translation of the price in Appendix B.2.
The geometric input is deliberately expressed through pointwise inequalities and
integrability hypotheses, so that this module has no dependence on tree geometry.
-/
module

public import Burning.PriceCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning.PriceTranslation

open MeasureTheory Set
open scoped Interval

private theorem intervalIntegrable_of_le {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume c d) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (hca.trans (hab.trans hbd))]
  exact Icc_subset_Icc hca hbd

/-- The elementary consequence of the diameter and slack estimates: the
length-minus-diameter defect is less than `161 * η`. -/
theorem diameter_gap_lt {b e δ η : ℝ} (hη : 0 < η) (hb : 0 ≤ b)
    (hb_sq : b ^ 2 ≤ e ^ 2 + 4 * δ) (he : 0 ≤ e) (heη : e ≤ 160 * η)
    (hδ : δ ≤ 3 * η ^ 2) : b < 161 * η := by
  have he_sq : e ^ 2 ≤ (160 * η) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr heη) (add_nonneg he (by positivity : 0 ≤ 160 * η))]
  by_contra! hblarge
  have hp : 0 ≤ (b - 161 * η) * (b + 161 * η) :=
    mul_nonneg (sub_nonneg.mpr hblarge) (by positivity)
  nlinarith

/-- Change variables twice in the integral of the translated two-radius defect.
Only integrability on the common target interval is needed. -/
theorem integral_G (Q G : ℝ → ℝ) (m D b : ℝ)
    (hG : ∀ x, G x = Q (x + b) + Q (D - x + b) - m)
    (hQ : IntervalIntegrable Q volume (2 * b) D) :
    (∫ x in b..(D - b), G x) =
      2 * (∫ w in (2 * b)..D, Q w) - (D - 2 * b) * m := by
  have hleft : IntervalIntegrable (fun x ↦ Q (x + b)) volume b (D - b) := by
    simpa only [show 2 * b - b = b by ring] using hQ.comp_add_right b
  have hright : IntervalIntegrable (fun x ↦ Q (D - x + b)) volume b (D - b) := by
    have hr := (hQ.comp_sub_left (D + b)).symm
    have heq : (fun x ↦ Q (D - x + b)) = (fun x ↦ Q (D + b - x)) := by
      funext x
      exact congrArg Q (by ring)
    rw [heq]
    simpa only [show D + b - 2 * b = D - b by ring, show D + b - D = b by ring] using hr
  have hleft_eval : (∫ x in b..(D - b), Q (x + b)) = ∫ w in (2 * b)..D, Q w := by
    simpa only [show b + b = 2 * b by ring, show D - b + b = D by ring] using
      intervalIntegral.integral_comp_add_right Q (a := b) (b := D - b) b
  have hright_eval : (∫ x in b..(D - b), Q (D - x + b)) = ∫ w in (2 * b)..D, Q w := by
    calc
      (∫ x in b..(D - b), Q (D - x + b)) = ∫ x in b..(D - b), Q (D + b - x) := by
        apply intervalIntegral.integral_congr
        intro x _hx
        exact congrArg Q (by ring)
      _ = ∫ w in (2 * b)..D, Q w := by
        simpa only [show D + b - (D - b) = 2 * b by ring, show D + b - b = D by ring] using
          intervalIntegral.integral_comp_sub_left Q (a := b) (b := D - b) (D + b)
  calc
    (∫ x in b..(D - b), G x) =
        ∫ x in b..(D - b), (Q (x + b) + Q (D - x + b) - m) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      exact hG x
    _ = (∫ x in b..(D - b), Q (x + b)) + (∫ x in b..(D - b), Q (D - x + b)) -
        ∫ _x in b..(D - b), m := by
      rw [intervalIntegral.integral_sub (hleft.add hright) intervalIntegrable_const,
        intervalIntegral.integral_add hleft hright]
    _ = 2 * (∫ w in (2 * b)..D, Q w) - (D - 2 * b) * m := by
      rw [hleft_eval, hright_eval]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- The total price integral bounds the translated defect integral. -/
theorem integral_G_le (Q G : ℝ → ℝ) (m D b e : ℝ)
    (hG : ∀ x, G x = Q (x + b) + Q (D - x + b) - m)
    (hQ : IntervalIntegrable Q volume 0 2) (hb : 0 ≤ b) (hbD : 2 * b ≤ D) (hD : D ≤ 2)
    (hDform : D = 2 - e - b)
    (hQ_nonneg : ∀ w ∈ Icc 0 (2 * b), 0 ≤ Q w)
    (hQm : ∀ w ∈ Icc D 2, m ≤ Q w) (hQtotal : (∫ w in (0 : ℝ)..2, Q w) ≤ 2) :
    (∫ x in b..(D - b), G x) ≤ 4 - m * (2 + e - b) := by
  have hb2 : 2 * b ≤ 2 := hbD.trans hD
  have h02b : IntervalIntegrable Q volume 0 (2 * b) :=
    intervalIntegrable_of_le hQ (by rfl) (by linarith) hb2
  have h2bD : IntervalIntegrable Q volume (2 * b) D :=
    intervalIntegrable_of_le hQ (by linarith) hbD hD
  have hD2 : IntervalIntegrable Q volume D 2 :=
    intervalIntegrable_of_le hQ (by linarith) (by linarith) (by rfl)
  have h0D : IntervalIntegrable Q volume 0 D := h02b.trans h2bD
  have hlow : 0 ≤ ∫ w in (0 : ℝ)..(2 * b), Q w :=
    intervalIntegral.integral_nonneg (by linarith) hQ_nonneg
  have htail : (2 - D) * m ≤ ∫ w in D..2, Q w := by
    calc
      (2 - D) * m = ∫ _w in D..2, m := by simp
      _ ≤ ∫ w in D..2, Q w :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hD2 hQm
  have hsplit_left := intervalIntegral.integral_add_adjacent_intervals h02b h2bD
  have hsplit_total := intervalIntegral.integral_add_adjacent_intervals h0D hD2
  have hmid : (∫ w in (2 * b)..D, Q w) ≤ 2 - ∫ w in D..2, Q w := by
    linarith
  rw [integral_G Q G m D b hG h2bD]
  calc
    2 * (∫ w in (2 * b)..D, Q w) - (D - 2 * b) * m ≤
        4 - 2 * (2 - D) * m - (D - 2 * b) * m := by linarith
    _ = 4 - m * (2 + e - b) := by rw [hDform]; ring

/-- Algebraic relaxation of the defect bound, exposing the three errors used
in the manuscript. -/
theorem integral_G_le_quadratic {I m b e δ : ℝ} (hI : I ≤ 4 - m * (2 + e - b))
    (he : 0 ≤ e) (he1 : e ≤ 1) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hm : 2 - e - δ ≤ m) (hA : 0 ≤ 2 + e - b) : I ≤ e ^ 2 + 2 * b + 3 * δ := by
  have hmul : (2 - e - δ) * (2 + e - b) ≤ m * (2 + e - b) :=
    mul_le_mul_of_nonneg_right hm hA
  have hid : e ^ 2 + 2 * b + 3 * δ - (4 - (2 - e - δ) * (2 + e - b)) =
      δ * (1 - e + b) + e * b := by ring
  have hδ' : 0 ≤ δ * (1 - e + b) := mul_nonneg hδ (by linarith)
  have heb : 0 ≤ e * b := mul_nonneg he hb
  nlinarith

/-- Numerical form of the translated defect estimate. -/
theorem integral_G_lt_323 {I b e δ η : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 100000)
    (hI : I ≤ e ^ 2 + 2 * b + 3 * δ) (he : 0 ≤ e) (heη : e ≤ 160 * η)
    (hb : b < 161 * η) (hδη : δ ≤ 3 * η ^ 2) : I < 323 * η := by
  have he_sq : e ^ 2 ≤ (160 * η) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr heη) (add_nonneg he (by positivity : 0 ≤ 160 * η))]
  have hηprod : 0 < η * (1 - 25609 * η) := mul_pos hη (by linarith)
  nlinarith

/-- Restrict a global upper bound for a nonnegative defect to a subinterval. -/
theorem integral_G_subinterval_le {G : ℝ → ℝ} {b D X h J : ℝ}
    (hbX : b ≤ X) (hXR : X ≤ 2 - h) (hRD : 2 - h ≤ D - b)
    (hGint : IntervalIntegrable G volume b (D - b))
    (hG_nonneg : ∀ x ∈ Ioc b (D - b), 0 ≤ G x)
    (hGtotal : (∫ x in b..(D - b), G x) ≤ J) :
    (∫ x in X..(2 - h), G x) ≤ J := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc b (D - b))] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hG_nonneg x hx
  exact (intervalIntegral.integral_mono_interval hbX hXR hRD hnonneg hGint).trans hGtotal

/-- The explicit numerical lower bound in the near-endpoint argument. -/
theorem near_endpoint_lower_bound {h b z η : ℝ} (hη : 0 < η)
    (hh : 1000 * η ≤ h) (hhsmall : h ≤ 1 / 4) (hb : b < 161 * η)
    (hz : z = 5 * η / 2) : 400 * η < (1 - 2 * h) * (h - b - 2 * z) := by
  have hf : 0 < 1 - 2 * h := by linarith
  have hc : 800 * η < h - b - 2 * z := by rw [hz]; linarith
  have hmul := mul_lt_mul_of_pos_left hc hf
  have hf400 : 400 * η ≤ (1 - 2 * h) * (800 * η) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - 2 * h by linarith)
      (show 0 ≤ 800 * η by positivity)]
  nlinarith

/-- Separate interface for the exclusion of the near-endpoint case.  The
margin lemma supplies `hGlower`; no tree or projection occurs here. -/
theorem near_endpoint_contradiction {G : ℝ → ℝ} {b D h y z η : ℝ}
    (hη : 0 < η) (hh : 1000 * η ≤ h) (hhsmall : h ≤ 1 / 4) (hb : b < 161 * η)
    (hz : z = 5 * η / 2)
    (hGlower : h ≤ y → ∀ x ∈ Ioo (1 + h) (2 - h), h - b - 2 * z ≤ G x)
    (hbInt : b ≤ 1 + h) (hRD : 2 - h ≤ D - b)
    (hGint : IntervalIntegrable G volume b (D - b))
    (hG_nonneg : ∀ x ∈ Ioc b (D - b), 0 ≤ G x)
    (hGtotal : (∫ x in b..(D - b), G x) < 323 * η) : y < h := by
  by_contra! hy
  have hInt : 1 + h ≤ 2 - h := by linarith
  have hsub : IntervalIntegrable G volume (1 + h) (2 - h) :=
    intervalIntegrable_of_le hGint hbInt hInt hRD
  have hlow : (1 - 2 * h) * (h - b - 2 * z) ≤ ∫ x in (1 + h)..(2 - h), G x := by
    calc
      (1 - 2 * h) * (h - b - 2 * z) = ∫ _x in (1 + h)..(2 - h), (h - b - 2 * z) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ ∫ x in (1 + h)..(2 - h), G x :=
        intervalIntegral.integral_mono_on_of_le_Ioo hInt intervalIntegrable_const hsub (hGlower hy)
  have huppersub : (∫ x in (1 + h)..(2 - h), G x) ≤ ∫ x in b..(D - b), G x :=
    integral_G_subinterval_le hbInt hInt hRD hGint hG_nonneg (le_refl _)
  have hnumeric : 400 * η < (1 - 2 * h) * (h - b - 2 * z) :=
    near_endpoint_lower_bound hη hh hhsmall hb hz
  linarith

/-- Integrate the translated-price inequality on an arbitrary subinterval. -/
theorem translated_integral_lower_bound {Q G : ℝ → ℝ} {X h b z J : ℝ}
    (hXR : X ≤ 2 - h)
    (hQshift : IntervalIntegrable (fun x ↦ Q (x + h)) volume X (2 - h))
    (hQ : IntervalIntegrable Q volume X (2 - h))
    (hG : IntervalIntegrable G volume X (2 - h))
    (hpoint : ∀ x ∈ Ioo X (2 - h), Q x - G x + h - b - 2 * z ≤ Q (x + h))
    (hGtotal : (∫ x in X..(2 - h), G x) ≤ J) :
    (2 - h - X) * (h - b - 2 * z) - J ≤
      ∫ x in X..(2 - h), (Q (x + h) - Q x) := by
  have hmono : (∫ _x in X..(2 - h), (h - b - 2 * z)) ≤
      ∫ x in X..(2 - h), ((Q (x + h) - Q x) + G x) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hXR intervalIntegrable_const
      ((hQshift.sub hQ).add hG)
    intro x hx
    have hp := hpoint x hx
    linarith
  rw [intervalIntegral.integral_add (hQshift.sub hQ) hG,
    intervalIntegral.integral_sub hQshift hQ] at hmono
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [intervalIntegral.integral_sub hQshift hQ]
  linarith

/-- Exact difference-of-integrals identity for a translate. -/
theorem translated_integral_eq {Q : ℝ → ℝ} {X h : ℝ}
    (hQfirst : IntervalIntegrable Q volume X (X + h))
    (hQmiddle : IntervalIntegrable Q volume (X + h) (2 - h))
    (hQlast : IntervalIntegrable Q volume (2 - h) 2) :
    (∫ x in X..(2 - h), (Q (x + h) - Q x)) =
      (∫ x in (2 - h)..2, Q x) - ∫ x in X..(X + h), Q x := by
  have hQshift : IntervalIntegrable (fun x ↦ Q (x + h)) volume X (2 - h) := by
    simpa only [show X + h - h = X by ring, show 2 - h - h = 2 - 2 * h by ring] using
      (hQmiddle.trans hQlast).comp_add_right h
  rw [intervalIntegral.integral_sub hQshift (hQfirst.trans hQmiddle)]
  have hchange : (∫ x in X..(2 - h), Q (x + h)) = ∫ x in (X + h)..2, Q x := by
    simpa only [show X + h = X + h by rfl, show 2 - h + h = 2 by ring] using
      intervalIntegral.integral_comp_add_right Q (a := X) (b := 2 - h) h
  have hsplit_left := intervalIntegral.integral_add_adjacent_intervals hQfirst hQmiddle
  have hsplit_right := intervalIntegral.integral_add_adjacent_intervals hQmiddle hQlast
  rw [hchange]
  linarith

/-- Separate interface for the last integral comparison.  The final interval
bound is an input, while monotonicity of `Q` is only needed on the first one. -/
theorem last_integral_comparison {Q : ℝ → ℝ} {X h x0 : ℝ} (hh : 0 < h)
    (hQfirst : IntervalIntegrable Q volume X (X + h))
    (hQmiddle : IntervalIntegrable Q volume (X + h) (2 - h))
    (hQlast : IntervalIntegrable Q volume (2 - h) 2)
    (hQmono : ∀ x ∈ Icc X (X + h), Q x0 ≤ Q x)
    (htail : (∫ x in (2 - h)..2, Q x) ≤ 2 * h) :
    (∫ x in X..(2 - h), (Q (x + h) - Q x)) ≤ 2 * h - h * Q x0 := by
  have hfirst : h * Q x0 ≤ ∫ x in X..(X + h), Q x := by
    calc
      h * Q x0 = ∫ _x in X..(X + h), Q x0 := by simp
      _ ≤ ∫ x in X..(X + h), Q x :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hQfirst hQmono
  rw [translated_integral_eq hQfirst hQmiddle hQlast]
  linarith

/-- Scalar conclusion of Appendix B.2.  It combines the two integral
interfaces and the numerical inequalities, but no geometric assertions. -/
theorem translated_price_upper_bound {Q : ℝ → ℝ} {η h b z x0 X : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hhη : 1000 * η ≤ h) (hx0 : 0 ≤ x0)
    (hb : 0 ≤ b) (hbη : b < 161 * η) (hz : z = 5 * η / 2) (hX : X ≤ x0 + h)
    (hlower : (2 - h - X) * (h - b - 2 * z) - 323 * η ≤
      ∫ x in X..(2 - h), (Q (x + h) - Q x))
    (hlast : (∫ x in X..(2 - h), (Q (x + h) - Q x)) ≤ 2 * h - h * Q x0) :
    Q x0 ≤ x0 + 2 * h + 660 * η / h := by
  have hc : 0 ≤ h - b - 2 * z := by rw [hz]; linarith
  have hd : 0 ≤ b + 2 * z := by rw [hz]; positivity
  have hdη : b + 2 * z < 166 * η := by rw [hz]; linarith
  have hlen : (2 - x0 - 2 * h) * (h - b - 2 * z) ≤ (2 - h - X) * (h - b - 2 * z) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have hcoef : (2 - x0 - 2 * h) * (b + 2 * z) ≤ 2 * (b + 2 * z) :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have hfinal : h * Q x0 ≤ h * x0 + 2 * h ^ 2 + 660 * η := by
    nlinarith
  have htarget : x0 + 2 * h + 660 * η / h = (h * (x0 + 2 * h) + 660 * η) / h := by
    field_simp [hh.ne']
  rw [htarget]
  apply (le_div_iff₀ hh).2
  nlinarith

/-- Pointwise version of the scalar price estimate.  Near-arc and margin
arguments can discharge `hpoint`, `hGupper`, and `htail` independently. -/
theorem translated_price_upper_bound_of_pointwise {Q G : ℝ → ℝ} {η h b z x0 X : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hhη : 1000 * η ≤ h) (hx0 : 0 ≤ x0)
    (hb : 0 ≤ b) (hbη : b < 161 * η) (hz : z = 5 * η / 2)
    (hX0 : 0 ≤ X) (hXh : h ≤ X) (hX : X ≤ x0 + h) (hXR : X ≤ 2 - h)
    (hXmid : X + h ≤ 2 - h)
    (hQ : IntervalIntegrable Q volume 0 2) (hG : IntervalIntegrable G volume X (2 - h))
    (hpoint : ∀ x ∈ Ioo h (2 - h), Q x - G x + h - b - 2 * z ≤ Q (x + h))
    (hGupper : (∫ x in X..(2 - h), G x) ≤ 323 * η)
    (hQmono : ∀ x ∈ Icc X (X + h), Q x0 ≤ Q x)
    (htail : (∫ x in (2 - h)..2, Q x) ≤ 2 * h) :
    Q x0 ≤ x0 + 2 * h + 660 * η / h := by
  have hXhSelf : X ≤ X + h := by linarith
  have hmiddle : X + h ≤ 2 - h := hXmid
  have hlast2 : (2 : ℝ) - h ≤ 2 := by linarith
  have hQfirst : IntervalIntegrable Q volume X (X + h) :=
    intervalIntegrable_of_le hQ hX0 hXhSelf (by linarith)
  have hQmiddle : IntervalIntegrable Q volume (X + h) (2 - h) :=
    intervalIntegrable_of_le hQ (by linarith) hmiddle hlast2
  have hQlast : IntervalIntegrable Q volume (2 - h) 2 :=
    intervalIntegrable_of_le hQ (by linarith) hlast2 (by rfl)
  have hQlocal : IntervalIntegrable Q volume X (2 - h) := hQfirst.trans hQmiddle
  have hQshift : IntervalIntegrable (fun x ↦ Q (x + h)) volume X (2 - h) := by
    simpa only [show X + h - h = X by ring] using (hQmiddle.trans hQlast).comp_add_right h
  have hpointX : ∀ x ∈ Ioo X (2 - h), Q x - G x + h - b - 2 * z ≤ Q (x + h) := by
    intro x hx
    exact hpoint x ⟨hXh.trans_lt hx.1, hx.2⟩
  have hlower := translated_integral_lower_bound hXR hQshift hQlocal hG hpointX hGupper
  have hlast := last_integral_comparison hh hQfirst hQmiddle hQlast hQmono htail
  exact translated_price_upper_bound hη hh hhη hx0 hb hbη hz hX hlower hlast

end Burning.PriceTranslation

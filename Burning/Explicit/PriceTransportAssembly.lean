/-
Long-core price transport: the geometric projection estimates are assembled
with the scalar integral inequalities from Appendix B.2.
-/
module

public import Burning.Explicit.PriceSlack
public import Burning.Explicit.PriceBootstrap
public import Burning.Explicit.PriceTranslationGeometry
public import Burning.Explicit.ExteriorGroupPrice

@[expose] public section

namespace Burning.PriceTransportAssembly

open Set Metric MeasureTheory BGW.ContinuumTrees PriceCalculus
open RealTree (segment)
open PriceTranslation PriceTranslationGeometry CoreArcGeometry
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem intervalIntegrable_of_le {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume c d) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (hca.trans (hab.trans hbd))]
  exact Icc_subset_Icc hca hbd


set_option maxHeartbeats 800000 in
/-- Transport the price along a closed exterior direction.  The set `S` has
length `l`, diameter `l - b`, and a root admitting the near-arc mass premise
at every scale needed below.  The diameter ball, root projection and
near-arc-set hypotheses are the literal geometric inputs to the argument. -/
theorem translated_price_of_longDirection (h : TreeMetric X)
    {S : Set X} {u w v c : X} (hS : IsCompact S) (hvS : v ∈ S)
    (hAxis : segment u w ⊆ S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {l b L δ η h₀ : ℝ} (hLength : RealTree.lengthMeasure X S = ENNReal.ofReal l)
    (hDb : dist u w = l - b) (hb : 0 ≤ b) (hDpos : 0 < l - b) (hDlt : l - b < 2)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (hcover : S ⊆ closedBall c ((l - b) / 2))
    (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 3 * η ^ 2)
    (hl : 2 - 160 * η ≤ l) (hle : l ≤ 2)
    (σ : Measure X) [IsFiniteMeasure σ]
    (hmass : l - δ ≤ (σ S).toReal)
    {M : ℝ → ℝ} (hmono : Monotone M) (hM0 : 0 ≤ M 0) (hbudget : primitive M 1 ≤ 1)
    (hprice : ClosedBallPrice σ M) (hL : 0 < L) (hL_one : 1 ≤ L)
    (hquad : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - δ / L) * r ^ 2 ≤ primitive M r)
    (hyhalf : dist u (arcProjection h u w v) ≤ (l - b) / 2)
    (hvOff : dist v (arcProjection h u w v) ≤ b)
    (hvPrefix : ∀ x, h₀ ≤ x → v ∈ projectionPrefix h S u w x)
    (hnear : ∀ a : ℝ, 0 ≤ a → 0 ≤ h₀ - b - 5 * η / 2 - a →
      ∃ E : Set X, MeasurableSet E ∧ Disjoint S E ∧
        (∀ p ∈ E, dist v p ≤ a) ∧ a - 5 * η / 2 ≤ (σ E).toReal)
    (hh : 1000 * η ≤ h₀) (hhsmall : h₀ ≤ 1 / 4)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    M s ≤ 2 * s + 2 * h₀ + 660 * η / h₀ := by
  let m := (σ S).toReal
  let z := 5 * η / 2
  let Q : ℝ → ℝ := fun x => M (x / 2)
  let A : ℝ → ℝ := fun x => (σ (projectionPrefix h S u w x)).toReal
  let G : ℝ → ℝ := fun x => Q (x + b) + Q (l - b - x + b) - m
  have hhpos : 0 < h₀ := lt_of_lt_of_le (by positivity : 0 < 1000 * η) hh
  have ll : 1 ≤ l := by linarith
  have hlpos : 0 < l := by linarith
  have he : 0 ≤ 2 - l := by linarith
  have hDle : l - b ≤ 2 := by linarith
  have hq : (l - b) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hmQ : m ≤ Q (l - b) := by
    have hp := hprice c ((l - b) / 2) hq
    exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hcover)).trans hp
  have hprice_tail : ∀ r ∈ Ioo ((l - b) / 2) 1, m ≤ M r := by
    intro r hr
    exact hmQ.trans (hmono (by dsimp [Q] at hmQ; linarith [hr.1]))
  have hSfin : RealTree.lengthMeasure X S ≠ ∞ := by
    rw [hLength]
    exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hqquad : ((l - b) / 2) ^ 2 * m / l ≤ primitive M ((l - b) / 2) := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    have hm := mass_bound_subtree_of_finiteAtomic h hS ⟨v, hvS⟩ hconv σ
      (fun x _ => hprice x) hInt (finiteAtomicEstimate (treeMetric_subtype h hconv))
      hSfin hq.1 hq.2.le (by rw [hLength, ENNReal.toReal_ofReal (by linarith : 0 ≤ l)]; linarith)
    rw [hLength, ENNReal.toReal_ofReal (by linarith : 0 ≤ l)] at hm
    apply (div_le_iff₀ hlpos).2
    dsimp [m]
    nlinarith only [hm]
  have hslack := PriceSlack.excess_le_of_monotone M hmono hlpos hq.1.le hq.2.le
    (by linarith) hδ hmass hbudget hprice_tail
  rw [max_eq_left he] at hslack
  have hbsq : b ^ 2 ≤ (2 - l) ^ 2 + 4 * δ := by
    nlinarith only [hqquad, hslack]
  have hbη : b < 161 * η :=
    PriceTranslation.diameter_gap_lt hη hb hbsq he (by linarith) hδsmall
  have hbD : 2 * b ≤ l - b := by nlinarith
  have hQ : IntervalIntegrable Q volume 0 2 := by
    have hi := (hmono.intervalIntegrable (μ := volume) (a := 0) (b := 1)).comp_mul_right
      (c := (2 : ℝ)⁻¹)
    simpa only [Q, div_eq_mul_inv, zero_mul, one_mul, inv_zero, inv_inv] using hi
  have hQtotal : (∫ x in (0 : ℝ)..2, Q x) ≤ 2 := by
    have heval : (∫ x in (0 : ℝ)..2, Q x) = 2 * primitive M 1 := by
      simpa only [Q, zero_div, show (2 : ℝ) / 2 = 1 by norm_num, smul_eq_mul,
        primitive] using
        (intervalIntegral.integral_comp_div M (a := 0) (b := 2) (c := 2) (by norm_num))
    rw [heval]
    linarith
  have hQnonneg : ∀ x ∈ Icc (0 : ℝ) (2 * b), 0 ≤ Q x := by
    intro x hx
    dsimp [Q]
    exact hM0.trans (hmono (by linarith [hx.1]))
  have hQm : ∀ x ∈ Icc (l - b) 2, m ≤ Q x := by
    intro x hx
    exact hmQ.trans (hmono (by linarith [hx.1]))
  have hGform : ∀ x, G x = Q (x + b) + Q (l - b - x + b) - m := fun _ => rfl
  have hGI : (∫ x in b..(l - b - b), G x) ≤ 4 - m * (2 + (2 - l) - b) :=
    PriceTranslation.integral_G_le Q G m (l - b) b (2 - l) hGform hQ hb hbD hDle
      (by ring) hQnonneg hQm hQtotal
  have hGI' : (∫ x in b..(l - b - b), G x) ≤ (2 - l) ^ 2 + 2 * b + 3 * δ :=
    PriceTranslation.integral_G_le_quadratic hGI he (by linarith) hb hδ
      (by dsimp [m]; linarith) (by nlinarith)
  have hGtotal : (∫ x in b..(l - b - b), G x) < 323 * η :=
    PriceTranslation.integral_G_lt_323 hη hηsmall hGI' he (by linarith) hbη hδsmall
  have hQmid : IntervalIntegrable Q volume (2 * b) (l - b) :=
    intervalIntegrable_of_le hQ (by positivity) hbD hDle
  have hleft : IntervalIntegrable (fun x => Q (x + b)) volume b (l - b - b) := by
    simpa only [show 2 * b - b = b by ring] using
      hQmid.comp_add_right b
  have hright : IntervalIntegrable (fun x => Q (l - b - x + b)) volume b (l - b - b) := by
    have hr := (hQmid.comp_sub_left (l - b + b)).symm
    have heq : (fun x => Q (l - b - x + b)) = (fun x => Q (l - b + b - x)) := by
      funext x
      exact congrArg Q (by ring)
    rw [heq]
    simpa only [show l - b + b - 2 * b = l - b - b by ring,
      show l - b + b - (l - b) = b by ring] using hr
  have hGint : IntervalIntegrable G volume b (l - b - b) := by
    change IntervalIntegrable (fun x => Q (x + b) + Q (l - b - x + b) - m) volume b (l - b - b)
    exact (hleft.add hright).sub intervalIntegrable_const
  have hQ_mono : Monotone Q := by
    intro x y hxy
    exact hmono (by linarith)
  have hdefect (x : ℝ) (hx : x ∈ Ioo b (l - b - b)) :
      max 0 (Q x - A x) ≤ G x := by
    have hp := projection_defect_nonneg h hS hAxis hconv hb (by simpa [hDb] using hx)
      (by linarith [hDb]) hOff σ hprice hmono
    simpa only [G, A, Q, hDb] using hp
  have hG_nonneg : ∀ x ∈ Ioc b (l - b - b), 0 ≤ G x := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hxr | hxr
    · exact (le_max_left _ _).trans (hdefect x ⟨hx.1, hxr⟩)
    · have hmend : m ≤ Q (l - b) := hmQ
      have hnonneg : 0 ≤ Q (2 * b) := hQnonneg (2 * b) ⟨by positivity, le_rfl⟩
      have hxeq : x = l - b - b := hxr
      subst x
      dsimp [G]
      have hm : m ≤ Q (l - b) + Q (2 * b) := hmend.trans (le_add_of_nonneg_right hnonneg)
      apply sub_nonneg.mpr
      simpa only [show l - b - b + b = l - b by ring,
        show l - b - (l - b - b) + b = 2 * b by ring] using hm
  have hRD : 2 - h₀ ≤ l - b - b := by nlinarith only [hl, hbη, hh, hη]
  have hGlower : h₀ ≤ dist u (arcProjection h u w v) →
      ∀ x ∈ Ioo (1 + h₀) (2 - h₀), h₀ - b - 2 * z ≤ G x := by
    intro hy x hx
    have hxI : x ∈ Ioo b (l - b - b) := ⟨by nlinarith only [hx.1, hbη, hh, hη], by linarith only [hx.2, hRD]⟩
    let a := h₀ - b - z
    have ha : 0 ≤ a := by dsimp [a, z]; nlinarith
    have haa : a ≤ min (dist u (arcProjection h u w v))
        (x - dist u (arcProjection h u w v)) - b := by
      dsimp [a, z]
      have hy' : h₀ ≤ dist u (arcProjection h u w v) := hy
      have hy'' : dist u (arcProjection h u w v) ≤ (l - b) / 2 := hyhalf
      apply le_sub_iff_add_le.mpr
      apply le_min
      · nlinarith only [hy', hη]
      · have hy_le_one : dist u (arcProjection h u w v) ≤ 1 := by linarith only [hy'', hDle]
        nlinarith only [hx.1, hy_le_one, hη]
    obtain ⟨E, hE, hdisj, hEnear, hEmass⟩ := hnear a ha (by dsimp [a, z]; linarith)
    have hnear' : ∀ p ∈ E, dist v p ≤ a := hEnear
    have hg := projection_defect_ge_near_mass_of_margin h hS hAxis hconv hb
      (by simpa [hDb] using hxI) (by linarith [hDb]) hOff
      hvOff haa hnear' hE hdisj σ hprice
    have hmass' : a - z ≤ (σ E).toReal := hEmass
    rw [hDb] at hg
    dsimp [Q, A, G]
    linarith
  have hy : dist u (arcProjection h u w v) < h₀ := by
    apply PriceTranslation.near_endpoint_contradiction (G := G) hη hh hhsmall hbη rfl
      hGlower (by linarith) hRD hGint hG_nonneg hGtotal
  let x0 := 2 * s
  let X := max x0 h₀
  have hx0 : 0 ≤ x0 := by dsimp [x0]; linarith [hs.1]
  have hx01 : x0 ≤ 1 := by dsimp [x0]; linarith [hs.2]
  have hX0 : 0 ≤ X := le_max_of_le_right hhpos.le
  have hXh : h₀ ≤ X := le_max_right _ _
  have hX : X ≤ x0 + h₀ := by
    dsimp [X]
    exact max_le (by linarith) (by linarith)
  have hXone : X ≤ 1 := max_le hx01 (by linarith)
  have hXR : X ≤ 2 - h₀ := by linarith
  have hXmid : X + h₀ ≤ 2 - h₀ := by linarith
  have hbX : b ≤ X := by nlinarith
  have hGsub : (∫ x in X..(2 - h₀), G x) ≤ 323 * η :=
    PriceTranslation.integral_G_subinterval_le hbX hXR hRD hGint hG_nonneg hGtotal.le
  have hGlocal : IntervalIntegrable G volume X (2 - h₀) :=
    intervalIntegrable_of_le hGint hbX hXR hRD
  have hnear_shift (x : ℝ) (hx : x ∈ Ioo h₀ (2 - h₀)) :
      A x + (h₀ - b - 2 * z) ≤ Q (x + h₀) := by
    let a := h₀ - b - z
    have ha : 0 ≤ a := by dsimp [a, z]; nlinarith
    obtain ⟨E, hE, hdisj, hEnear, hEmass⟩ := hnear a ha (by dsimp [a, z]; linarith)
    have hvP : v ∈ projectionPrefix h S u w x := hvPrefix x hx.1.le
    have hxD : x ≤ dist u w := by rw [hDb]; linarith only [hx.2, hRD, hb]
    have hr : (x + h₀) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hEnear' : ∀ p ∈ E, dist v p ≤ h₀ - b := by
      intro p hp
      exact (hEnear p hp).trans (by dsimp [a, z] at hEnear ⊢; linarith [hη])
    have hp := price_shift_of_near_mass h hAxis hconv hb (by linarith [hx.1]) hxD
      (by nlinarith) hx.1.le hr hOff hvP hEnear' hE hdisj σ hprice
    dsimp [A, Q]
    have hmass' : a - z ≤ (σ E).toReal := hEmass
    dsimp [a, z] at hmass' ⊢
    linarith
  have hpoint : ∀ x ∈ Ioo h₀ (2 - h₀), Q x - G x + h₀ - b - 2 * z ≤ Q (x + h₀) := by
    intro x hx
    have hxI : x ∈ Ioo b (l - b - b) := ⟨by nlinarith only [hx.1, hbη, hh, hη], by linarith only [hx.2, hRD]⟩
    have hd := (le_max_right (0 : ℝ) (Q x - A x)).trans (hdefect x hxI)
    have hs' := hnear_shift x hx
    linarith
  have hQfirst : ∀ x ∈ Icc X (X + h₀), Q x0 ≤ Q x := by
    intro x hx
    exact hQ_mono ((le_max_left x0 h₀).trans hx.1)
  have hu : 1 - h₀ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (μ := volume) (a := 0) (b := 1 - h₀ / 2))
    (hmono.intervalIntegrable (μ := volume) (a := 1 - h₀ / 2) (b := 1))
  have hchange : (∫ x in (2 - h₀)..2, Q x) =
      2 * (∫ x in (1 - h₀ / 2)..1, M x) := by
    simpa only [Q, show (2 - h₀) / 2 = 1 - h₀ / 2 by ring,
      show (2 : ℝ) / 2 = 1 by norm_num, smul_eq_mul] using
      (intervalIntegral.integral_comp_div M (a := 2 - h₀) (b := 2) (c := 2) (by norm_num))
  have htail_upper : (∫ x in (2 - h₀)..2, Q x) ≤
      2 * (1 - (1 - δ / L) * (1 - h₀ / 2) ^ 2) := by
    have hq := hquad (1 - h₀ / 2) hu
    change primitive M (1 - h₀ / 2) + (∫ x in (1 - h₀ / 2)..1, M x) = primitive M 1 at hsplit
    rw [hchange]
    linarith
  have hδL : δ / L ≤ h₀ ^ 2 / 4 := by
    apply (div_le_iff₀ hL).2
    have hsquare : (1000 * η) ^ 2 ≤ h₀ ^ 2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hh)
        (add_nonneg hhpos.le (by positivity : 0 ≤ 1000 * η))
      nlinarith only [hp]
    have hprod : h₀ ^ 2 ≤ h₀ ^ 2 * L := by
      nlinarith only [mul_nonneg (sq_nonneg h₀) (sub_nonneg.mpr hL_one)]
    nlinarith only [hδsmall, hsquare, hprod]
  have htail : (∫ x in (2 - h₀)..2, Q x) ≤ 2 * h₀ := by
    have hr : 0 ≤ δ / L := div_nonneg hδ hL.le
    have hu2 : (1 - h₀ / 2) ^ 2 ≤ 1 := by nlinarith
    have hprod : (δ / L) * (1 - h₀ / 2) ^ 2 ≤ δ / L := by
      have hp := mul_le_mul_of_nonneg_left hu2 hr
      nlinarith only [hp]
    rw [hchange] at htail_upper ⊢
    nlinarith only [htail_upper, hprod, hδL]
  have hfinal := PriceTranslation.translated_price_upper_bound_of_pointwise hη hhpos hh hx0 hb hbη rfl
    hX0 hXh hX hXR hXmid hQ hGlocal hpoint hGsub hQfirst htail
  change M s ≤ 2 * s + 2 * h₀ + 660 * η / h₀
  simpa only [x0, Q, show 2 * s / 2 = s by ring] using hfinal

end Burning.PriceTransportAssembly

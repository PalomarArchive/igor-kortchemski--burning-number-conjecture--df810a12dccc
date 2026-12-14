/-
Appendix B.2 of burning_simplified_explicit_v3.tex, lines 2313–2491.
-/
module

public import Burning.Explicit.NearArcMassAssembly
import Burning.Explicit.ExteriorGroupPrice
import all Burning.Explicit.PriceTranslationGeometry

public section

namespace Burning.PriceLong

open Set Metric MeasureTheory BGW.ContinuumTrees PriceCalculus
open RealTree (segment segment_comm mem_segment_iff)
open CoreArcGeometry PriceTranslationGeometry
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {S : Set X} {L δ : ℝ} {M : ℝ → ℝ} {σ : Measure X} [IsFiniteMeasure σ]

private theorem length_segment (h : TreeMetric X) (v w : X) :
    RealTree.lengthMeasure X (segment v w) = ENNReal.ofReal (dist v w) :=
  RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h v w).1

private theorem quadratic (h : TreeMetric X) (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (hL2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hmono : Monotone M)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : (1 - δ / L) * r ^ 2 ≤ primitive M r := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hlen : (RealTree.lengthMeasure X S).toReal = L := by
    rw [hL, ENNReal.toReal_ofReal (by linarith)]
  have hm := mass_bound_subtree_of_finiteAtomic h hS hne hconv σ hprice hInt
    (finiteAtomicEstimate (treeMetric_subtype h hconv)) hfin hr.1 hr.2.le
    (by rw [hlen]; linarith [hr.2])
  rw [hlen] at hm
  have hpos : 0 < L := by linarith
  rw [show 1 - δ / L = (L - δ) / L by field_simp, div_mul_eq_mul_div]
  exact (div_le_iff₀ hpos).mpr (by nlinarith only [hm, mul_le_mul_of_nonneg_right hmass (sq_nonneg r)])

private theorem restricted_price (h : TreeMetric X) (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r) :
    ClosedBallPrice (σ.restrict S) M := by
  intro c r hr
  let p := treeProjection h hS hne hconv c
  rw [Measure.restrict_apply measurableSet_closedBall]
  have hsub : closedBall c r ∩ S ⊆ closedBall p r := by
    intro q hq
    have hd := dist_eq_dist_treeProjection_add_dist h hS hne hconv (z := c) hq.2
    change dist c q = dist c p + dist p q at hd
    have hqc := mem_closedBall.mp hq.1
    rw [mem_closedBall, dist_comm q p]
    linarith only [hd, hqc, dist_comm q c, dist_nonneg (x := c) (y := p)]
  exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hsub)).trans
    (hprice p (treeProjection_mem h hS hne hconv c) r hr)

private theorem near_inward (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) (hSpan : S = span x) (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (hL2 : 2 ≤ L)
    (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hmass : L - δ ≤ (σ S).toReal)
    (hbound : CompactSubtreeMassBound S σ) (hmono : Monotone M) (hbudget : primitive M 1 ≤ 1)
    (hprice : ClosedBallPrice σ M) (hsupp : σ.restrict S = σ)
    {v w : X} (hv : v ∈ lengthCore S L) (hw : w ∈ lengthCore S L)
    {a : ℝ} (ha : NearArcMass.radius < a)
    (haw : a - NearArcMass.radius ≤ dist v w) (hasmall : a ≤ 1 / 100) :
    ∃ E : Set X, MeasurableSet E ∧ E ⊆ treeDirection S v w ∧
      (∀ p ∈ E, dist v p ≤ a) ∧ a - 2 * NearArcMass.radius ≤ (σ E).toReal := by
  let z := NearArcMass.radius
  have hz : 0 ≤ z := by norm_num [z, NearArcMass.radius, NearArcMass.eta]
  have hu : 0 < a - z := sub_pos.mpr ha
  obtain ⟨q, hq, hvq, _⟩ := exists_point_on_segment_at_dist h hu.le haw
  have hqC := segment_subset_lengthCore h hS hconv hL hL2 hv hv hw hq
  have hneq : v ≠ q := dist_pos.mp (hvq.symm ▸ hu)
  have hfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  obtain ⟨feet, ⟨d⟩⟩ := exists_finiteArcGraftData h hS hconv hfin x hSpan.le hv.1 hqC.1
  obtain ⟨T, hT, _, hTnear, hTproj, hTmass⟩ :=
    d.exists_measurable_near_openArc_of_core h σ hS hconv hL hL2 hmass hbound hv hqC
      hneq hLmax hδ hδmax hmono hbudget (fun c _ => hprice c)
      (by rw [hvq]; linarith)
  refine ⟨T ∩ S, hT.inter hS.isClosed.measurableSet, ?_, ?_, ?_⟩
  · intro p hp
    have hproj := mem_openArc.mp (hTproj ⟨p, hp.1, rfl⟩)
    rw [d.projection_eq_arcProjection h hp.2] at hproj
    refine ⟨hp.2, ?_⟩
    change p ∈ openTreeDirection v w
    rw [openTreeDirection_eq_of_mem_segment h.1 hq hneq.symm]
    by_contra hpout
    exact hproj.2.1 ((arcProjection_eq_left_iff h v q p).mpr hpout)
  · intro p hp
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hTnear hp.1)
    obtain ⟨htarc, hpt⟩ := mem_iUnion.mp ht
    have hdt := mem_segment_iff.mp (mem_openArc.mp htarc).1
    linarith [dist_triangle v t p, mem_closedBall.mp hpt, dist_comm t p,
      dist_nonneg (x := t) (y := q)]
  · rw [← Measure.restrict_apply hT, hsupp]
    rw [hvq] at hTmass
    linarith

private theorem intervalIntegrable_of_le {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume c d) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (hca.trans (hab.trans hbd))]
  exact Icc_subset_Icc hca hbd

private theorem diameter_gap (h : TreeMetric X)
    {S : Set X} {v c : X} (hS : IsCompact S) (hvS : v ∈ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {l b δ η : ℝ} (hLength : RealTree.lengthMeasure X S = ENNReal.ofReal l)
    (hb : 0 ≤ b) (hDpos : 0 < l - b) (hcover : S ⊆ closedBall c ((l - b) / 2))
    (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 3 * η ^ 2)
    (hl : 2 - 160 * η ≤ l) (hle : l ≤ 2)
    (σ : Measure X) [IsFiniteMeasure σ] (hmass : l - δ ≤ (σ S).toReal)
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : primitive M 1 ≤ 1)
    (hprice : ClosedBallPrice σ M) : b < 161 * η := by
  let m := (σ S).toReal
  have ll : 1 ≤ l := by linarith
  have hlpos : 0 < l := by linarith
  have he : 0 ≤ 2 - l := by linarith
  have hq0 : 0 < (l - b) / 2 := by positivity
  have hq1 : (l - b) / 2 ≤ 1 := by linarith
  have hprice_tail : ∀ r ∈ Ioo ((l - b) / 2) 1, m ≤ M r := by
    intro r hr
    exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hcover)).trans
      ((hprice c ((l - b) / 2) ⟨hq0, hr.1.trans hr.2⟩).trans (hmono hr.1.le))
  have hSfin : RealTree.lengthMeasure X S ≠ ∞ := by
    rw [hLength]
    exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hqquad : ((l - b) / 2) ^ 2 * m / l ≤ primitive M ((l - b) / 2) := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    have hm := mass_bound_subtree_of_finiteAtomic h hS ⟨v, hvS⟩ hconv σ
      (fun x _ => hprice x) hInt (finiteAtomicEstimate (treeMetric_subtype h hconv))
      hSfin hq0 hq1 (by rw [hLength, ENNReal.toReal_ofReal (by linarith : 0 ≤ l)]; linarith)
    rw [hLength, ENNReal.toReal_ofReal (by linarith : 0 ≤ l)] at hm
    apply (div_le_iff₀ hlpos).2
    dsimp [m]
    nlinarith only [hm]
  have hslack := PriceSlack.excess_le_of_monotone M hmono hlpos hq0.le hq1
    (by linarith) hδ hmass hbudget hprice_tail
  rw [max_eq_left he] at hslack
  have hbsq : b ^ 2 ≤ (2 - l) ^ 2 + 4 * δ := by
    nlinarith only [hqquad, hslack]
  exact PriceTranslation.diameter_gap_lt hη hb hbsq he (by linarith) hδsmall

set_option maxHeartbeats 1200000 in
/-- The translation uses the single near-arc set of lines 2466–2468 and
allows the unit covering radius of lines 2351–2352. -/
private theorem transport (h : TreeMetric X)
    {S : Set X} {u w v c : X} (hS : IsCompact S) (hvS : v ∈ S)
    (hAxis : segment u w ⊆ S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {l b L δ η h₀ : ℝ}
    (hDb : dist u w = l - b) (hb : 0 ≤ b) (hDpos : 0 < l - b) (hbη : b < 161 * η)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (hcover : S ⊆ closedBall c ((l - b) / 2))
    (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 3 * η ^ 2)
    (hl : 2 - 160 * η ≤ l) (hle : l ≤ 2)
    (σ : Measure X) [IsFiniteMeasure σ]
    (hmass : l - δ ≤ (σ S).toReal)
    {M : ℝ → ℝ} (hmono : Monotone M) (hM0 : 0 ≤ M 0) (hbudget : primitive M 1 ≤ 1)
    (hprice : ClosedBallPrice σ M) (hM1 : (σ S).toReal ≤ M 1) (hL : 0 < L) (hL_one : 1 ≤ L)
    (hquad : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - δ / L) * r ^ 2 ≤ primitive M r)
    (hyhalf : dist u (arcProjection h u w v) ≤ (l - b) / 2)
    (hvOff : dist v (arcProjection h u w v) ≤ b)
    {E : Set X} (hE : MeasurableSet E) (hdisj : Disjoint S E)
    (hEnear : ∀ p ∈ E, dist v p ≤ h₀ - b)
    (hEmass : h₀ - b - 5 * η ≤ (σ E).toReal)
    (hh : 1000 * η ≤ h₀) (hhsmall : h₀ ≤ 1 / 4)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    M s ≤ 2 * s + 2 * h₀ + 660 * η / h₀ := by
  let m := (σ S).toReal
  let z := 5 * η / 2
  let Q : ℝ → ℝ := fun x => M (x / 2)
  let A : ℝ → ℝ := fun x => (σ (projectionPrefix h S u w x)).toReal
  let G : ℝ → ℝ := fun x => Q (x + b) + Q (l - b - x + b) - m
  have hhpos : 0 < h₀ := lt_of_lt_of_le (by positivity : 0 < 1000 * η) hh
  have he : 0 ≤ 2 - l := by linarith
  have hDle : l - b ≤ 2 := by linarith
  have hq0 : 0 < (l - b) / 2 := by positivity
  have hq1 : (l - b) / 2 ≤ 1 := by linarith
  have hmQ : m ≤ Q (l - b) := by
    rcases lt_or_eq_of_le hq1 with hlt | heq
    · exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hcover)).trans
        (hprice c ((l - b) / 2) ⟨hq0, hlt⟩)
    · simpa only [Q, heq] using hM1
  have hbD : 2 * b ≤ l - b := by nlinarith
  have hQ_mono : Monotone Q := by
    intro x y hxy
    exact hmono (by linarith)
  have hQ : IntervalIntegrable Q volume 0 2 := hQ_mono.intervalIntegrable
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
  have hGint : IntervalIntegrable G volume b (l - b - b) := by
    have hleft : Monotone (fun x => Q (x + b)) :=
      fun x y hxy => hQ_mono (by linarith)
    have hright : Antitone (fun x => Q (l - b - x + b)) :=
      fun x y hxy => hQ_mono (by linarith)
    exact (hleft.intervalIntegrable.add hright.intervalIntegrable).sub intervalIntegrable_const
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
    have haa : h₀ - b ≤ min (dist u (arcProjection h u w v))
        (x - dist u (arcProjection h u w v)) - b := by
      have hy' : h₀ ≤ dist u (arcProjection h u w v) := hy
      have hy'' : dist u (arcProjection h u w v) ≤ (l - b) / 2 := hyhalf
      apply le_sub_iff_add_le.mpr
      apply le_min
      · nlinarith only [hy', hη]
      · have hy_le_one : dist u (arcProjection h u w v) ≤ 1 := by linarith only [hy'', hDle]
        nlinarith only [hx.1, hy_le_one, hη]
    have hg := projection_defect_ge_near_mass_of_margin h hS hAxis hconv hb
      (by simpa [hDb] using hxI) (by linarith [hDb]) hOff
      hvOff haa hEnear hE hdisj σ hprice
    rw [hDb] at hg
    dsimp [Q, G, z]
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
    have hvP : v ∈ projectionPrefix h S u w x := by
      rw [projectionPrefix, mem_ofPred_eq]
      exact ⟨hvS, hy.le.trans hx.1.le⟩
    have hxD : x ≤ dist u w := by rw [hDb]; linarith only [hx.2, hRD, hb]
    have hr : (x + h₀) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp := price_shift_of_near_mass h hAxis hconv hb (by linarith [hx.1]) hxD
      (by nlinarith) hx.1.le hr hOff hvP hEnear hE hdisj σ hprice
    dsimp [A, Q, z]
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


private theorem exterior_length_le_two (h : TreeMetric X)
    (hS : IsCompact S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (hL2 : 2 ≤ L)
    {v w a : X} (hv : v ∈ lengthCore S L) (hw : w ∈ lengthCore S L)
    (hmax : ∀ p ∈ lengthCore S L, ∀ q ∈ lengthCore S L, dist p q ≤ dist v w)
    (ha : a ∈ S) (hav : a ≠ v) (hext : openTreeDirection v a ≠ openTreeDirection v w) :
    RealTree.lengthMeasure X (treeDirection S v a) ≤ ENNReal.ofReal 2 := by
  have hins : treeDirection S v a ⊆ S \ lengthCore S L := by
    intro p hp
    refine ⟨hp.1, fun hpC => ?_⟩
    have hpout := disjoint_left.mp (treeDirection_disjoint_of_ne h.1 hext) hp.2
    have hprod : gromovProduct v w p = 0 :=
      le_antisymm (le_of_not_gt hpout) (gromovProduct_nonneg ..)
    rw [gromovProduct_eq] at hprod
    have hpv : p ≠ v := fun he => root_notMem_treeDirection v a (he ▸ hp.2)
    linarith [hmax p hpC w hw, dist_pos.mpr hpv, dist_comm v p, dist_comm w p]
  have haD : a ∈ treeDirection S v a := ⟨ha, mem_own_treeDirection hav⟩
  have hsub : treeDirection S v a ⊆ connectedComponentIn (S \ lengthCore S L) a := by
    intro p hp
    have hseg : segment a p ⊆ treeDirection S v a :=
      subset_inter (hconv a ha p hp.1) (segment_subset_treeDirection h.1 haD.2 hp.2)
    exact (isPreconnected_segment h a p).subset_connectedComponentIn
      (RealTree.left_mem_segment a p) (hseg.trans hins) (RealTree.right_mem_segment a p)
  exact (measure_mono hsub).trans
    (measure_connectedComponentIn_lengthCore_compl_le h hS hconv hL hL2 hv (hins haD))

set_option maxHeartbeats 1200000 in
private theorem price_both_of_global_price (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) (hSpan : S = span x) (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (h8 : 8 < L)
    (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hmass : L - δ ≤ (σ S).toReal)
    (hmono : Monotone M) (hbudget : primitive M 1 ≤ 1) (hprice : ClosedBallPrice σ M)
    (hsupp : σ.restrict S = σ) (hM0 : 0 ≤ M 0) (hM1 : (σ S).toReal ≤ M 1)
    {k : ℝ} (hk : 1000 * NearArcMass.eta ≤ k) (hksmall : k ≤ 10 ^ (-7 : ℤ))
    (hdiam : k ≤ diam (lengthCore S L))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    M s ≤ 2 * s + 2 * k + 660 * NearArcMass.eta / k := by
  let η := NearArcMass.eta
  let z := NearArcMass.radius
  have hz : z = 5 * η / 2 := by simp [z, η, NearArcMass.radius]; ring
  have hη : 0 < η := by norm_num [η, NearArcMass.eta]
  have hηsmall : η ≤ 1 / 100000 := by norm_num [η, NearArcMass.eta]
  have hδsmall : δ ≤ 3 * η ^ 2 := hδmax.trans (by norm_num [η, NearArcMass.eta])
  have hkpos : 0 < k := lt_of_lt_of_le (by positivity : 0 < 1000 * η) hk
  have hkquarter : k ≤ 1 / 4 := hksmall.trans (by norm_num)
  have hL2 : 2 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hSfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hCne : (lengthCore S L).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, diam_empty] at hdiam
    exact hkpos.not_ge hdiam
  obtain ⟨r, hr⟩ := hCne
  have hCc := (isClosed_lengthCore h hS hL hL2 hr).isCompact
  obtain ⟨v, hv, w, hw, hmax⟩ := exists_diameter_pair hCc ⟨r, hr⟩
  have hvw : k ≤ dist v w := hdiam.trans (diam_le_of_forall_dist_le dist_nonneg hmax)
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hbound := compactSubtreeMassBound_of_price h hSfin σ (fun c _ => hprice c) hInt hbudget
  have hquad := fun r hr => quadratic h hS ⟨v, hv.1⟩ hconv hL hL2 hmass hmono
    (fun c _ => hprice c) (r := r) hr
  have hupper : M (1 - 77 * η) ≤ 2 - 76 * η := by
    have hr : 1 - 77 * η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hp := PriceSlack.price_le_one_add hmono hr hLpos hδ.le hbudget (hquad _ hr)
    have hden : 0 < L * (77 * η) := mul_pos hLpos (by positivity)
    have hδle : δ / (L * (77 * η)) ≤ η := by
      apply (div_le_iff₀ hden).mpr
      have hmul := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ L by linarith) (sq_nonneg η)
      nlinarith only [hmul, hδsmall, sq_nonneg η]
    rw [show 1 - (1 - 77 * η) = 77 * η by ring] at hp
    linarith
  obtain ⟨E₀, hE₀, hE₀in, hE₀near, hE₀mass⟩ :=
    near_inward h x hSpan hS hconv hL hL2 hLmax hδ hδmax hmass hbound hmono hbudget hprice
      hsupp hv hw (a := 6 * η) (by linarith) (by linarith [hvw])
      (by norm_num [η, NearArcMass.eta])
  obtain ⟨a, ha, hav, hext, hlong⟩ :=
    ExteriorDirectionGroup.exists_longExteriorDirection_of_nearMass h x hSpan hS hconv hL h8
      hv hw.1 hη hηsmall hδ.le hδsmall σ hmass hmono hbudget (fun c _ => hprice c)
      hupper hE₀ hE₀in hE₀near hE₀mass (by linarith)
  let U := treeDirection S v a
  let B := insert v U
  let μ := RealTree.lengthMeasure X
  let l := (μ U).toReal
  have hUfin : μ U ≠ ∞ := ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
  have hUmeas : MeasurableSet U := hS.isClosed.measurableSet.inter
    (isOpen_treeDirection v a).measurableSet
  have hvB : v ∈ B := mem_insert _ _
  have haB : a ∈ B := mem_insert_of_mem _ ⟨ha, mem_own_treeDirection hav⟩
  have hBeq : B = S ∩ insert v (openTreeDirection v a) := by
    ext p
    change (p = v ∨ (p ∈ S ∧ p ∈ openTreeDirection v a)) ↔
      p ∈ S ∧ (p = v ∨ p ∈ openTreeDirection v a)
    constructor
    · rintro (rfl | ⟨hp, hd⟩)
      · exact ⟨hv.1, Or.inl rfl⟩
      · exact ⟨hp, Or.inr hd⟩
    · rintro ⟨hp, he | hd⟩
      · exact Or.inl he
      · exact Or.inr ⟨hp, hd⟩
  have hBS : B ⊆ S := hBeq ▸ inter_subset_left
  have hB : IsCompact B := by
    rw [hBeq, ← closure_treeDirection h hav]
    exact hS.inter_right isClosed_closure
  have hBconv (p : X) (hp : p ∈ B) (q : X) (hq : q ∈ B) : segment p q ⊆ B := by
    rw [hBeq] at hp hq ⊢
    exact subset_inter (hconv p hp.1 q hq.1) (segment_subset_closedTreeDirection h.1 hp.2 hq.2)
  have hBlength : μ B = ENNReal.ofReal l := by
    have heq : B = {v} ∪ U := singleton_union.symm
    have hd : Disjoint ({v} : Set X) U := by
      simp only [disjoint_singleton_left]
      exact fun hvU => root_notMem_treeDirection v a hvU.2
    rw [heq, measure_union hd hUmeas, skeletal_length_singleton h v, zero_add,
      ENNReal.ofReal_toReal hUfin]
  have hlle : l ≤ 2 := by
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (exterior_length_le_two h hS hconv hL hL2 hv hw hmax ha hav hext)
    simpa [l, μ] using hl
  have hBmass : l - δ ≤ (σ B).toReal :=
    (CoreArcGeometry.FiniteArcGraftData.direction_mass_lower h σ hS hconv hL hL2 hmass hbound hv ha).trans
      (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono (subset_insert _ _)))
  obtain ⟨u₀, hu₀, w₀, hw₀, hmaxB⟩ := exists_diameter_pair hB ⟨v, hvB⟩
  have horient : ∃ u ∈ B, ∃ t ∈ B,
      (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ dist u t) ∧
      dist u (arcProjection h u t v) ≤ dist u t / 2 := by
    let p := arcProjection h u₀ w₀ v
    have hsum := mem_segment_iff.mp (arcProjection_mem h u₀ w₀ v)
    by_cases hhalf : dist u₀ p ≤ dist u₀ w₀ / 2
    · exact ⟨u₀, hu₀, w₀, hw₀, hmaxB, hhalf⟩
    · refine ⟨w₀, hw₀, u₀, hu₀, fun p hp q hq => ?_, ?_⟩
      · rw [dist_comm w₀ u₀]
        exact hmaxB p hp q hq
      · rw [arcProjection_swap h u₀ w₀ v, dist_comm w₀ u₀]
        change dist w₀ p ≤ dist u₀ w₀ / 2
        rw [dist_comm w₀ p]
        change dist u₀ p + dist p w₀ = dist u₀ w₀ at hsum
        linarith only [hsum, hhalf]
  obtain ⟨u, hu, t, ht, hBdiam, hyhalf⟩ := horient
  let D := dist u t
  let b := l - D
  have hAxis := hBconv u hu t ht
  have hDle : D ≤ l := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
    rw [← length_segment h u t, ← hBlength]
    exact measure_mono hAxis)
  have hb : 0 ≤ b := sub_nonneg.mpr hDle
  have hDpos : 0 < D := (dist_pos.mpr hav).trans_le (hBdiam a haB v hvB)
  have hDb : dist u t = l - b := by dsimp [b, D]; ring
  have hOff : μ (B \ segment u t) ≤ ENNReal.ofReal b := by
    have hadd := measure_sdiff_add_inter (μ := μ) B
      (RealTree.isClosed_segment u t).measurableSet
    rw [inter_eq_right.mpr hAxis, length_segment h, hBlength] at hadd
    have hf : μ (B \ segment u t) ≠ ∞ :=
      ne_top_of_le_ne_top hSfin (measure_mono (sdiff_subset.trans hBS))
    apply (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).mp
    have he := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at he
    rw [ENNReal.toReal_ofReal hb]
    exact le_of_eq (by dsimp [b, D]; linarith)
  obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le h ⟨v, hvB⟩ (w := D) hBdiam
  have hvOff : dist v (arcProjection h u t v) ≤ b := by
    let p := arcProjection h u t v
    have hpAxis := arcProjection_mem h u t v
    have hsub : segment v p ⊆ (B \ segment u t) ∪ {p} := by
      intro q hq
      by_cases hqAxis : q ∈ segment u t
      · refine Or.inr (mem_singleton_iff.mpr (dist_eq_zero.mp ?_))
        have hd := arcProjection_dist h (x := v) hqAxis
        have hdist := mem_segment_iff.mp hq
        change dist v q = dist v p + dist p q at hd
        linarith [dist_comm q p]
      · exact Or.inl ⟨hBconv v hvB p (hAxis hpAxis) hq, hqAxis⟩
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [← length_segment h v p]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [skeletal_length_singleton h p, add_zero]
      exact hOff))
  have hcover : B ⊆ closedBall c ((l - b) / 2) := hDb ▸ hc
  have hl : 2 - 160 * η ≤ l := hlong
  have hgap := diameter_gap h hB hvB hBconv hBlength hb (by linarith : 0 < l - b)
    hcover hη hηsmall hδ.le hδsmall hl hlle σ hBmass hmono hbudget hprice
  obtain ⟨E, hE, hEin, hEnear, hEmass⟩ :=
    near_inward h x hSpan hS hconv hL hL2 hLmax hδ hδmax hmass hbound hmono hbudget hprice
      hsupp hv hw (a := k - b) (by linarith) (by linarith)
      (by have hsmall : k ≤ 1 / 100 := hksmall.trans (by norm_num); linarith)
  have hdisj : Disjoint B E := by
    apply disjoint_left.mpr
    intro p hp hpe
    rcases (show p = v ∨ p ∈ U from hp) with rfl | hpU
    · exact root_notMem_treeDirection _ _ (hEin hpe).2
    · exact disjoint_left.mp (treeDirection_disjoint_of_ne h.1 hext) hpU.2 (hEin hpe).2
  exact transport h hB hvB hAxis hBconv hDb hb (by linarith) hgap hOff hcover
    hη hηsmall hδ.le hδsmall hl hlle σ hBmass hmono hM0 hbudget hprice
    ((ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hBS)).trans hM1)
    hLpos (by linarith) hquad (by rwa [← hDb]) hvOff hE hdisj
    hEnear (by change k - b - 2 * z ≤ (σ E).toReal at hEmass; linarith) hk hkquarter hs

/-- The common upper bound in Appendix B.2, equation `price-both`. -/
theorem price_both (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) (hSpan : S = span x) (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (h8 : 8 < L)
    (hLmax : L ≤ 4 * 10 ^ 15)
    (_hδ : 0 ≤ δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hmass : L - δ ≤ (σ S).toReal)
    (hmono : Monotone M) (hbudget : primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    {k : ℝ} (hk : 1000 * NearArcMass.eta ≤ k) (hksmall : k ≤ 10 ^ (-7 : ℤ))
    (hdiam : k ≤ diam (lengthCore S L))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    M s ≤ 2 * s + 2 * k + 660 * NearArcMass.eta / k := by
  -- Use the maximal allowed defect so the near-arc lemma also covers δ = 0.
  let Δ : ℝ := 10 ^ (-35 : ℤ)
  let μ := σ.restrict S
  have hμS : μ S = σ S := by
    rw [Measure.restrict_apply hS.isClosed.measurableSet, inter_self]
  have hμmass : L - Δ ≤ (μ S).toReal := by rw [hμS]; linarith
  have hne : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hL
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < L)).ne' hL.symm
  have hp := restricted_price h hS hne hconv hprice
  -- Normalize the two endpoint values, which are outside the priced radii.
  let cap := (μ S).toReal
  let P (r : ℝ) := max 0 (max (M r) (if 1 ≤ r then cap else 0))
  have hP : Monotone P := by
    intro a b hab
    apply max_le_max le_rfl (max_le_max (hmono hab) ?_)
    by_cases ha : 1 ≤ a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
    · rw [ite_eq_right ha]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · rfl
  have hP_eq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : P r = M r := by
    have hr₀ := ENNReal.toReal_nonneg.trans (hp hne.choose r hr)
    simp [P, ite_eq_right hr.2.not_ge, max_eq_left hr₀, max_eq_right hr₀]
  have hP_budget : primitive P 1 ≤ 1 := by
    have heq : primitive P 1 = primitive M 1 := by
      unfold primitive
      apply intervalIntegral.integral_congr_ae'
      · filter_upwards [volume.ae_ne (1 : ℝ)] with t ht htI
        exact hP_eq t ⟨htI.1, lt_of_le_of_ne htI.2 ht⟩
      · simp
    rw [heq]
    exact hbudget
  have hPprice : ClosedBallPrice μ P := fun c r hr => (hP_eq r hr).symm ▸ hp c r hr
  have hsupp : μ.restrict S = μ := by
    simp [μ, Measure.restrict_restrict hS.isClosed.measurableSet]
  have hP0 : 0 ≤ P 0 := le_max_left _ _
  have hP1 : cap ≤ P 1 := (le_max_right (M 1) cap).trans (by simp [P])
  have hout := price_both_of_global_price h x hSpan hS hconv hL h8 hLmax
    (by norm_num [Δ] : 0 < Δ) (le_refl Δ) hμmass hP hP_budget hPprice hsupp hP0 hP1
    hk hksmall hdiam hs
  rwa [hP_eq s ⟨hs.1, hs.2.trans_lt (by norm_num)⟩] at hout

/-- Both conclusions of Appendix B.2, Lemma `lem:price-long`. -/
theorem price_long (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) (hSpan : S = span x) (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (h8 : 8 < L)
    (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hmass : L - δ ≤ (σ S).toReal)
    (hmono : Monotone M) (hbudget : primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r) :
    (10 ^ (-7 : ℤ) ≤ diam (lengthCore S L) → ∀ s ∈ Ioc (0 : ℝ) (1 / 2), M s ≤ 2 * s + 10 ^ (-6 : ℤ)) ∧
    (2 * 10 ^ (-15 : ℤ) ≤ diam (lengthCore S L) → M (1 / 10) < 9 / 10) := by
  have hb (k : ℝ) := price_both h x hSpan hS hconv hL h8 hLmax hδ hδmax hmass hmono hbudget hprice (k := k)
  constructor
  · intro hd s hs
    have hp := hb (10 ^ (-7 : ℤ)) (by norm_num [NearArcMass.eta]) le_rfl hd hs
    norm_num [NearArcMass.eta] at hp ⊢
    linarith
  · intro hd
    have hp := hb (2 * 10 ^ (-15 : ℤ)) (by norm_num [NearArcMass.eta]) (by norm_num) hd
      (show (1 / 10 : ℝ) ∈ Ioc 0 (1 / 2) by constructor <;> norm_num)
    norm_num [NearArcMass.eta] at hp ⊢
    linarith

end Burning.PriceLong

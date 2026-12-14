/-
The normalized atomic certificates of §4.3, their mass profile, and the
uniform price bounds used by the diagonal argument.
-/
module

public import Burning.FiniteAtomicMass
public import Burning.MassDeficit
public import Burning.MassLengthBridge
public import Burning.PriceDiagonal

@[expose] public section

namespace Burning.AlternativeMassProfile

open Filter Set MeasureTheory BGW.ContinuumTrees
open PriceCalculus
open scoped BigOperators Topology

/-- A nonnegative monotone price, integrable on `(0,1)`, whose primitive at
`r` has the normalized dual budget `1`. -/
structure NormalizedPrice (r : ℝ) where
  M : ℝ → ℝ
  radius_pos : 0 < r
  radius_le_one : r ≤ 1
  monotone : MonotoneOn M (Ioo (0 : ℝ) 1)
  nonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ M s
  integrable : IntegrableOn M (Ioo (0 : ℝ) 1) volume
  primitive_le : primitive M r ≤ 1

namespace NormalizedPrice

variable {r : ℝ} (p : NormalizedPrice r)

/-- The normalized integral budget gives a pointwise bound at every radius
strictly below the budget radius.  The constant depends only on the gap. -/
theorem le_inverse_gap (p : NormalizedPrice r) {s : ℝ}
    (hs : 0 < s) (hsr : s < r) : p.M s ≤ 1 / (r - s) := by
  have hr0 : IntervalIntegrable p.M volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := p.M) (μ := volume) p.radius_pos.le).mpr
      (p.integrable.mono_set (Ioo_subset_Ioo le_rfl p.radius_le_one))
  have h0s : IntervalIntegrable p.M volume 0 s := by
    apply hr0.mono_set
    rw [uIcc_of_le hs.le, uIcc_of_le p.radius_pos.le]
    exact Icc_subset_Icc le_rfl hsr.le
  have hsrInt : IntervalIntegrable p.M volume s r := by
    apply hr0.mono_set
    rw [uIcc_of_le hsr.le, uIcc_of_le p.radius_pos.le]
    exact Icc_subset_Icc hs.le le_rfl
  have hhead : 0 ≤ ∫ t in (0 : ℝ)..s, p.M t := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hs.le
      (intervalIntegrable_const (c := (0 : ℝ))) h0s
      (fun t ht => p.nonneg t ⟨ht.1, ht.2.trans (hsr.trans_le p.radius_le_one)⟩)
    simpa only [intervalIntegral.integral_zero] using h
  have htail : (r - s) * p.M s ≤ ∫ t in s..r, p.M t := by
    calc
      (r - s) * p.M s = ∫ _t in s..r, p.M s := by simp
      _ ≤ ∫ t in s..r, p.M t :=
        intervalIntegral.integral_mono_on_of_le_Ioo hsr.le intervalIntegrable_const hsrInt
          (fun t ht => p.monotone ⟨hs, hsr.trans_le p.radius_le_one⟩
            ⟨hs.trans ht.1, ht.2.trans_le p.radius_le_one⟩ ht.1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0s hsrInt
  change (∫ t in (0 : ℝ)..s, p.M t) + (∫ t in s..r, p.M t) = primitive p.M r at hsplit
  have hbudget : (r - s) * p.M s ≤ 1 := by
    calc
      (r - s) * p.M s ≤ (∫ t in (0 : ℝ)..s, p.M t) + ∫ t in s..r, p.M t :=
        htail.trans (le_add_of_nonneg_left hhead)
      _ = primitive p.M r := hsplit
      _ ≤ 1 := p.primitive_le
  apply (le_div_iff₀ (sub_pos.mpr hsr)).2
  simpa only [mul_comm] using hbudget

/-- Radii tending to one make the local inverse-gap bounds uniform on every
fixed compact part of the open parameter interval, hence eventually bounded
at every fixed radius. -/
theorem eventually_bounded_of_tendsto_one {R : ℕ → ℝ}
    (p : ∀ n, NormalizedPrice (R n)) (hR : Tendsto R atTop (𝓝 1))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (p n).M s ≤ C := by
  have hgap : ∀ᶠ n in atTop, s < R n :=
    hR.eventually (Ioi_mem_nhds hs.2)
  have hden : Tendsto (fun n => R n - s) atTop (𝓝 (1 - s)) := hR.sub_const s
  have hinv : Tendsto (fun n => 1 / (R n - s)) atTop (𝓝 (1 / (1 - s))) := by
    simpa only [one_div] using hden.inv₀ (sub_ne_zero.mpr hs.2.ne')
  refine ⟨1 / (1 - s) + 1, ?_⟩
  filter_upwards [hgap, hinv.eventually (Iio_mem_nhds (lt_add_one (1 / (1 - s))))] with n hn hC
  exact ((p n).le_inverse_gap hs.1 hn).trans hC.le

end NormalizedPrice

/-- The three hypotheses needed by `PriceDiagonal.exists_price_subsequence_limit`,
obtained directly from normalized prices whose budget radii tend to one. -/
theorem normalizedPrice_sequence_hypotheses {R : ℕ → ℝ}
    (p : ∀ n, NormalizedPrice (R n)) (hR : Tendsto R atTop (𝓝 1)) :
    (∀ n, MonotoneOn ((p n).M) (Ioo (0 : ℝ) 1)) ∧
      (∀ n s, s ∈ Ioo (0 : ℝ) 1 → 0 ≤ (p n).M s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ᶠ n in atTop, (p n).M s ≤ C) := by
  exact ⟨fun n => (p n).monotone, fun n => (p n).nonneg,
    fun _s hs => NormalizedPrice.eventually_bounded_of_tendsto_one p hR hs⟩

/-- Helly selection for normalized prices.  This relays the exact conclusion
of `PriceDiagonal.exists_price_subsequence_limit` after discharging its three
hypotheses by the normalized integral budget. -/
theorem exists_normalizedPrice_subsequence_limit {R : ℕ → ℝ}
    (p : ∀ n, NormalizedPrice (R n)) (hR : Tendsto R atTop (𝓝 1)) :
    ∃ (φ : ℕ → ℕ) (L : PriceDiagonal.RationalRadius → ℝ)
      (M : PriceDiagonal.Radius → ℝ),
      StrictMono φ ∧
      (∀ q : PriceDiagonal.RationalRadius,
        Tendsto (fun n => (p (φ n)).M (q : ℝ)) atTop (𝓝 (L q))) ∧
      Monotone L ∧ (∀ q : PriceDiagonal.RationalRadius, 0 ≤ L q) ∧
      Monotone M ∧ (∀ x : PriceDiagonal.Radius, 0 ≤ M x) ∧
      (∀ x : PriceDiagonal.Radius, ContinuousWithinAt M (Ici x) x) ∧
      (∀ x : PriceDiagonal.Radius, ContinuousAt M x →
        Tendsto (fun n => (p (φ n)).M (x : ℝ)) atTop (𝓝 (M x))) := by
  obtain ⟨hmono, hnonneg, hbound⟩ := normalizedPrice_sequence_hypotheses p hR
  exact PriceDiagonal.exists_price_subsequence_limit (fun n => (p n).M) hmono hnonneg hbound

/-- The radii `1 - 6 * zeta` tend to one when `zeta` tends to zero. -/
theorem normalizedRadius_tendsto_one {zeta : ℕ → ℝ} (hz : Tendsto zeta atTop (𝓝 0)) :
    Tendsto (fun n => 1 - 6 * zeta n) atTop (𝓝 1) := by
  convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hz) using 1
  norm_num

universe u

variable {I : Type*} [Fintype I]
variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A finite normalized atomic dual certificate carried by actual compact
convex subtrees of an ambient real tree.  The price is a common upper
bound for every closed ball on every piece. -/
structure AtomicDualCertificate (I : Type*) [Fintype I]
    (X : Type u) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] where
  zeta : ℝ
  k : ℝ
  B : ℝ
  piece : I → Set X
  piece_compact : ∀ i, IsCompact (piece i)
  piece_nonempty : ∀ i, (piece i).Nonempty
  piece_convex : ∀ i a, a ∈ piece i → ∀ b, b ∈ piece i → RealTree.segment a b ⊆ piece i
  length_finite : ∀ i, RealTree.lengthMeasure X (piece i) ≠ ⊤
  length_lower : ∀ i, B ≤ (RealTree.lengthMeasure X (piece i)).toReal
  length_upper : ∀ i, (RealTree.lengthMeasure X (piece i)).toReal ≤ 3 * B
  sigma : ∀ i, Measure (piece i)
  sigma_finite : ∀ i, IsFiniteMeasure (sigma i)
  price : NormalizedPrice (1 - 6 * zeta)
  price_closedBall : ∀ i (x : piece i) s, s ∈ Ioo (0 : ℝ) 1 →
    (sigma i (Metric.closedBall x s)).toReal ≤ price.M s
  two_radius_le_B : 2 * (1 - 6 * zeta) ≤ B
  zeta_nonneg : 0 ≤ zeta
  zeta_lt : zeta < 1 / 6
  k_nonneg : 0 ≤ k
  mass_sum : (1 - zeta) * k < ∑ i, (sigma i univ).toReal
  length_sum : ∑ i, (RealTree.lengthMeasure X (piece i)).toReal ≤ k

namespace AtomicDualCertificate

variable (c : AtomicDualCertificate I X)

/-- Skeletal length of one piece. -/
noncomputable def ell (c : AtomicDualCertificate I X) (i : I) : ℝ :=
  (RealTree.lengthMeasure X (c.piece i)).toReal

/-- Total atomic mass carried by one piece. -/
noncomputable def mass (c : AtomicDualCertificate I X) (i : I) : ℝ :=
  (c.sigma i univ).toReal

/-- The radius at which the common mass estimate is applied. -/
def radius (c : AtomicDualCertificate I X) : ℝ := 1 - 6 * c.zeta

lemma radius_pos (c : AtomicDualCertificate I X) : 0 < c.radius := c.price.radius_pos

lemma radius_le_one (c : AtomicDualCertificate I X) : c.radius ≤ 1 := c.price.radius_le_one

/-- Every piece has length in the common scale interval `[B, 3 * B]`. -/
theorem ell_mem_Icc (c : AtomicDualCertificate I X) (i : I) : c.ell i ∈ Icc c.B (3 * c.B) :=
  ⟨c.length_lower i, c.length_upper i⟩

/-- Apply the compact finite-atomic mass estimate directly on the subtype of
an actual piece. -/
theorem mass_mul_radius_sq_le_ell (h : TreeMetric X) (c : AtomicDualCertificate I X) (i : I) :
    c.mass i * c.radius ^ 2 ≤ c.ell i := by
  let S := c.piece i
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (c.piece_compact i)
  let _ : Nonempty S := (c.piece_nonempty i).to_subtype
  let _ : IsFiniteMeasure (c.sigma i) := c.sigma_finite i
  have htree : TreeMetric S := treeMetric_subtype h (c.piece_convex i)
  have hlen : RealTree.lengthMeasure S univ = RealTree.lengthMeasure X S :=
    lengthMeasure_subtype_univ_eq h (c.piece_compact i) (c.piece_nonempty i) (c.piece_convex i)
  have hlen_ne : RealTree.lengthMeasure S univ ≠ ⊤ := by
    rw [hlen]
    exact c.length_finite i
  have hrL : 2 * c.radius ≤ (RealTree.lengthMeasure S univ).toReal := by
    rw [hlen]
    exact (c.two_radius_le_B).trans (c.length_lower i)
  have hb := mass_bound_of_finiteAtomic htree (c.sigma i) (c.price_closedBall i)
    c.price.integrable (finiteAtomicEstimate htree) hlen_ne
    c.radius_pos c.radius_le_one hrL
  have hprimitive : primitive c.price.M c.radius ≤ 1 := c.price.primitive_le
  calc
    c.mass i * c.radius ^ 2 ≤
        (RealTree.lengthMeasure S univ).toReal * primitive c.price.M c.radius := hb
    _ ≤ (RealTree.lengthMeasure S univ).toReal * 1 :=
      mul_le_mul_of_nonneg_left hprimitive ENNReal.toReal_nonneg
    _ = c.ell i := by simp only [mul_one, hlen, ell, S]

/-- The capacity bound required by `MassDeficit.Input`. -/
theorem mass_le_ell_div_radius_sq (h : TreeMetric X) (c : AtomicDualCertificate I X) (i : I) :
    c.mass i ≤ c.ell i / c.radius ^ 2 := by
  exact (le_div_iff₀ (sq_pos_of_pos c.radius_pos)).2 (c.mass_mul_radius_sq_le_ell h i)

/-- Package the geometric certificate as the quantitative input of §4.3. -/
noncomputable def toMassDeficitInput (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    MassDeficit.Input I where
  zeta := c.zeta
  k := c.k
  ell := c.ell
  sigma := c.mass
  zeta_nonneg := c.zeta_nonneg
  zeta_lt := c.zeta_lt
  k_nonneg := c.k_nonneg
  ell_pos i := lt_of_lt_of_le
    (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) c.radius_pos) c.two_radius_le_B)
    (c.length_lower i)
  sigma_nonneg _ := ENNReal.toReal_nonneg
  sigma_le i := by
    simpa only [radius] using c.mass_le_ell_div_radius_sq h i
  mass_sum := c.mass_sum
  length_sum := c.length_sum

@[simp] theorem toMassDeficitInput_zeta (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    (c.toMassDeficitInput h).zeta = c.zeta := rfl

@[simp] theorem toMassDeficitInput_k (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    (c.toMassDeficitInput h).k = c.k := rfl

@[simp] theorem toMassDeficitInput_radius (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    (c.toMassDeficitInput h).radius = c.radius := rfl

@[simp] theorem toMassDeficitInput_ell (h : TreeMetric X) (c : AtomicDualCertificate I X) (i : I) :
    (c.toMassDeficitInput h).ell i = c.ell i := rfl

@[simp] theorem toMassDeficitInput_mass (h : TreeMetric X) (c : AtomicDualCertificate I X) (i : I) :
    (c.toMassDeficitInput h).sigma i = c.mass i := rfl

/-- A typical piece has mass at least `(1 - sqrt zeta)` times its exact
capacity `ell / radius²`. -/
theorem typical_mass_lower (h : TreeMetric X) (c : AtomicDualCertificate I X) {i : I}
    (hi : (c.toMassDeficitInput h).IsTypical i) :
    (1 - Real.sqrt c.zeta) * (c.ell i / c.radius ^ 2) ≤ c.mass i := by
  simpa only [MassDeficit.Input.IsTypical, MassDeficit.Input.capacity,
    toMassDeficitInput_radius, toMassDeficitInput_ell, toMassDeficitInput_mass,
    toMassDeficitInput_zeta] using hi

/-- The exact total-length lower bound, before replacing its polynomial by a
linear error term. -/
theorem totalLength_lower_exact (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    (1 - 13 * c.zeta + 48 * c.zeta ^ 2 - 36 * c.zeta ^ 3) * c.k < ∑ i, c.ell i := by
  exact (c.toMassDeficitInput h).totalLength_lower_exact

/-- The exact two-sided linear bound on the deviation of total length from
`k`. -/
theorem totalLength_deviation_le (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    |(∑ i, c.ell i) - c.k| ≤ 13 * c.zeta * c.k := by
  exact (c.toMassDeficitInput h).totalLength_deviation_le

/-- The atypical length, with its square-root normalizing factor, is bounded
by the exact total deficit. -/
theorem sqrt_mul_atypicalLength_le (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    (Real.sqrt c.zeta / c.radius ^ 2) * (c.toMassDeficitInput h).atypicalLength ≤
      (c.toMassDeficitInput h).totalDeficit := by
  simpa only [toMassDeficitInput_radius, toMassDeficitInput_zeta] using
    (c.toMassDeficitInput h).sqrt_mul_atypicalLength_le

/-- The total length of atypical pieces is at most `13 * sqrt(zeta) * k`. -/
theorem atypicalLength_le (h : TreeMetric X) (c : AtomicDualCertificate I X) :
    (c.toMassDeficitInput h).atypicalLength ≤ 13 * Real.sqrt c.zeta * c.k := by
  simpa only [toMassDeficitInput_zeta, toMassDeficitInput_k] using
    (c.toMassDeficitInput h).atypicalLength_le

end AtomicDualCertificate

end Burning.AlternativeMassProfile

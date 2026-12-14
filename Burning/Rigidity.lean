module

public import Burning.PositiveContact
public import Burning.RigidityGrafts
public import Burning.RigidityInterval
public import Burning.RigidityIntervalMeasure
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Burning

open Filter Set Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus CompactMassBound
open RigidityInterval (CompactSubtreeMassEstimate mass_le_length_of_compactSubtree
  tripod_contradiction interval_price_rigidity)
open RealTree (segment)
open scoped ENNReal Interval Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]

/-- The interval alternative has the full arc-length measure and the linear price. -/
def IntervalConclusion (σ : Measure X) (M : ℝ → ℝ) : Prop :=
  (∃ u v : X, (univ : Set X) = segment u v) ∧
  σ = RealTree.lengthMeasure X ∧ (∀ r ∈ Ioo (0 : ℝ) 1, M r = 2 * r)

/-- Accumulating square contacts force the interval, arc-length measure, and linear price. -/
theorem zero_firstContact_interval (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) (hmono : MonotoneOn M (Icc 0 1))
    (hint : IntervalIntegrable M volume 0 1) (hFone : primitive M 1 ≤ 1)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    (htotal : σ univ = RealTree.lengthMeasure X univ) (hzero : firstContact M = 0) :
    IntervalConclusion σ M := by
  have hLreal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hL
  obtain ⟨hlower, hone⟩ := square_lower_and_contact_of_finiteAtomic h σ hprice hint hFone
    (finiteAtomicEstimate h) hfin (by linarith) htotal
  have hseq (n : ℕ) : ∃ a ∈ contactRadii M, a < 1 / ((n : ℝ) + 1) :=
    exists_contact_below_of_firstContact_zero hone hzero (by positivity)
  choose a ha hsmall using hseq
  have hapos (n : ℕ) : 0 < a n := (ha n).1.1
  have haone (n : ℕ) : a n ≤ 1 := (ha n).1.2
  have hac (n : ℕ) : primitive M (a n) = (a n)^2 := (ha n).2
  have halim : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun n => (hapos n).le) (fun n => (hsmall n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hmass : CompactSubtreeMassEstimate σ M := by
    intro S hcompact hconv hSfin hSpos r hr hr1 hn
    have hne : S.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty, ENNReal.toReal_zero] at hSpos
      exact (lt_irrefl _ hSpos)
    let : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
    exact mass_bound_subtree_of_finiteAtomic h hcompact hne hconv σ
      (fun x _ r hr => hprice x r hr)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
      (finiteAtomicEstimate (treeMetric_subtype h hconv)) hSfin hr hr1 hn
  have hle (S : Set X) (hS : CompactSubtree S) : σ S ≤ RealTree.lengthMeasure X S :=
    mass_le_length_of_compactSubtree h σ hprice hmono hint hlower hapos haone halim hac hmass
      hS.compact hS.convex ((measure_mono (subset_univ S)).trans_lt hfin.lt_top).ne
  have htight (u v : X) : σ (segment u v) = RealTree.lengthMeasure X (segment u v) :=
    tight_compactSubtree_of_mass_le h σ hfin htotal hle
      ⟨compact_metricSegment h u v, fun _ ha _ hb => segment_closed_under_segments h.1 ha hb⟩
  obtain ⟨u, v, huv⟩ | ⟨p, x, y, z, r, hr, hr1, hx, hy, hz, hxy, hyz, hxz⟩ :=
    interval_or_equal_tripod h
  · exact ⟨⟨u, v, huv⟩, measure_eq_of_tight_segments h σ _ huv htight,
      interval_price_rigidity h σ hprice hmono hint hone htight huv hL⟩
  · exact (tripod_contradiction h σ hprice htight hint hapos haone halim hac
      hr hr1 hx hy hz hxy hyz hxz (measure_point_zero_of_firstContact_zero σ hprice hmono hint hone hzero p)).elim

/-- Rigidity at total mass equal to finite skeletal length at least eight. The
unit integral is attained, and precisely one of the interval and unit-star
alternatives holds. -/
theorem compact_tree_rigidity (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) (hmono : MonotoneOn M (Icc 0 1))
    (hint : IntervalIntegrable M volume 0 1) (hFone : primitive M 1 ≤ 1)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    (htotal : σ univ = RealTree.lengthMeasure X univ) :
    primitive M 1 = 1 ∧ (IntervalConclusion σ M ∨ UnitStarConclusion σ M) ∧
      ¬ (IntervalConclusion σ M ∧ UnitStarConclusion σ M) := by
  have hLreal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hL
  have hone := (square_lower_and_contact_of_finiteAtomic h σ hprice hint hFone
    (finiteAtomicEstimate h) hfin (by linarith) htotal).2
  refine ⟨hone, ?_, ?_⟩
  · rcases (firstContact_nonneg_le_one hone).1.eq_or_lt with hz | hp
    · exact Or.inl (zero_firstContact_interval h σ hprice hmono hint hFone hfin hL htotal hz.symm)
    · exact Or.inr (positive_firstContact_unit_star h σ hprice hmono hint hFone hfin hL htotal hp).2
  · rintro ⟨⟨_, _, hi⟩, ⟨_, _, _, _, _, _, _, _, _, _, hs⟩⟩
    have hr : (1 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    linarith [hi _ hr, hs _ hr]

end Burning

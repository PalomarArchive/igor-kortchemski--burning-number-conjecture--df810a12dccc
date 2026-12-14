module

public import Burning.Geometry.ManyAugmentedSetup
public import Burning.Geometry.TerminalChargeBudget
public import Burning.Geometry.PendantFourPoint
public import Burning.Geometry.PendantGeodesics
public import Burning.Geometry.ThresholdMarkBudget
public import Burning.InitialGroupAllocation

public section

namespace Burning.ManyAugmentation.Setup

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open InitialGroupAllocation ThresholdMarkExchange
open scoped Classical

attribute [local instance] PendantExtension.metricSpace

variable {X : Type*} [MetricSpace X] {s : SeparationThresholds.Input} {W : Finset X}
variable {append : Finset ↥W} {T : Set X}
variable [Nonempty ↥W] [CompactSpace (Space s W append)]
variable [MeasurableSpace (Space s W append)] [BorelSpace (Space s W append)]
variable (A : Setup s W append T)

/-- The non-stem charge in each raised private tree. -/
@[expose] noncomputable def charge (i : ↥W) : ℝ :=
  A.sites.charge A.tree (enlarged s W append T) i

theorem charge_nonneg (i : ↥W) : 0 ≤ A.charge i :=
  A.sites.charge_nonneg A.tree A.mark_subset A.length_ne_top i

theorem length_off_stem_le_charge (i : ↥W) :
    RealTree.lengthMeasure _ (A.sites.privateTree A.tree (enlarged s W append T) i \ A.sites.stem i) ≤
      ENNReal.ofReal (A.charge i) := by
  let privatePart := A.sites.privateTree A.tree (enlarged s W append T) i
  have he : privatePart \ A.sites.stem i = privatePart \ indexedTreeSpan (marks s W append) := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun hF => hx.2 ((A.sites.privateTree_inter_hull A.tree A.mark_subset i).subset ⟨hx.1, hF⟩)⟩
    · exact fun hx => ⟨hx.1, fun hs => hx.2 (A.sites.stem_subset A.tree i hs)⟩
  have hlen := A.sites.privateTree_off_length A.tree A.mark_subset A.length_ne_top i
  have hfin : RealTree.lengthMeasure _ (privatePart \ indexedTreeSpan (marks s W append)) ≠ ⊤ :=
    ne_top_of_le_ne_top A.length_ne_top (measure_mono (fun _ hx => hx.1.1))
  change RealTree.lengthMeasure _ (privatePart \ A.sites.stem i) ≤ ENNReal.ofReal (A.charge i)
  unfold charge CappedTerminalSites.charge
  rw [he, ← hlen, ENNReal.ofReal_toReal hfin]

/-- The distances in the auxiliary charge-extension tree. -/
@[expose] noncomputable def chargedDist (i j : ↥W) : ℝ :=
  if i = j then 0 else dist (marks s W append i) (marks s W append j) + A.charge i + A.charge j

theorem chargedDist_of_ne {i j : ↥W} (hij : i ≠ j) :
    A.chargedDist i j = dist (marks s W append i) (marks s W append j) + A.charge i + A.charge j := by
  exact ite_eq_right hij

theorem original_dist_le_chargedDist {i j : ↥W} (hij : i ≠ j) :
    dist (i : X) (j : X) ≤ A.chargedDist i j := by
  rw [A.chargedDist_of_ne hij, dist_marks_of_ne s W append hij]
  linarith [A.charge_nonneg i, A.charge_nonneg j, extensionHeight_nonneg s W append i,
    extensionHeight_nonneg s W append j]

theorem chargedDist_separated {i j : ↥W} (hij : i ≠ j) : 2 * s.RStar < A.chargedDist i j := by
  rw [A.chargedDist_of_ne hij]
  linarith [A.mark_separated i j hij, A.charge_nonneg i, A.charge_nonneg j]

/-- The traversal bound is strict for the raised tips and hence gives
positive defect at the exact augmented length budget. -/
theorem packing_length_strict [Nontrivial ↥W] (setup : Setup s W append T)
    (hCard : Fintype.card ↥W = s.q (6000 * s.H)) :
    s.r * s.RStar < (RealTree.lengthMeasure _ (enlarged s W append T)).toReal := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ↥W
  have hlength := ThresholdMarkBudget.card_mul_lt_hullLength setup.tree (marks s W append)
    s.RStar_pos setup.mark_separated hij
  have hmono := ENNReal.toReal_mono setup.length_ne_top (measure_mono setup.mark_subset)
  change _ < (RealTree.lengthMeasure _ (indexedTreeSpan (marks s W append))).toReal at hlength
  simpa only [SeparationThresholds.Input.r, hCard] using hlength.trans_le hmono

/-- The charge-extension tree realizes the exact distances used to select
triples. Its length stays within the augmented length budget. -/
theorem exists_charged_triple_supply [Nontrivial ↥W]
    (hCard : Fintype.card ↥W = s.q (6000 * s.H)) (except : Finset ↥W) :
    ∃ ℓ : ℝ, ℓ ≤ (s.k : ℝ)^2 + s.slack ∧ TripleSupply s A.chargedDist ℓ except := by
  let tip := marks s W append
  let auxCharge := A.sites.charge A.tree (enlarged s W append T)
  let Y := PendantExtension.Carrier tip auxCharge
  let : MetricSpace Y := PendantExtension.metricSpace tip auxCharge
  let : CompactSpace Y := PendantExtension.compactSpace tip auxCharge
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let endMark := PendantExtension.endpoint tip A.charge
  have tree : TreeMetric Y := ⟨PendantExtension.fourPoint A.tree.1 tip A.charge,
    PendantExtension.hasMidpoints tip A.charge (fun x y => (((treeMetric_iff _).mp A.tree) x y).1)⟩
  have he (i j : ↥W) : dist (endMark i) (endMark j) = A.chargedDist i j := by
    by_cases hij : i = j
    · subst j
      simp [chargedDist]
    · exact (PendantExtension.dist_endpoints_ne tip A.charge hij (A.charge_nonneg i)
        (A.charge_nonneg j)).trans (A.chargedDist_of_ne hij).symm
  have hLength := A.sites.charged_tip_hull_length_le A.tree A.enlarged_compact A.mark_subset
    A.length_ne_top A.mark_separated tree
  have hcost := (ENNReal.toReal_mono A.length_ne_top hLength).trans A.length_bound
  have hsup := tripleSupply_of_metric_selection s tree endMark hCard
    (fun i j hne => (A.chargedDist_separated hne).trans_eq (he i j).symm) except
  exact ⟨_, hcost, (funext fun i => funext (he i)) ▸ hsup⟩

end Burning.ManyAugmentation.Setup

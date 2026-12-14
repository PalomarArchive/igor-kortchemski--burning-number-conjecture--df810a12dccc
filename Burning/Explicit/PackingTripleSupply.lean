module

public import Burning.Explicit.PackingThresholds
public import Burning.InitialGroupAllocation
public import Burning.Geometry.TerminalChargeBudget
import Burning.Geometry.PendantFourPoint
import Burning.Geometry.PendantGeodesics

public section

namespace Burning.PackingTripleSupply

open Finset Set MeasureTheory BGW.ContinuumTrees
open TripleSelectionGeometry
open InitialGroupAllocation (tripleSites mem_tripleSites)

variable {I : Type*}

/-- The distance bounds on an indexed compact triple or pair group. -/
@[expose] def TripleFits (RStar : ℝ) (d : I → I → ℝ)
    (P beta : ℝ) (compact : Bool) (g : Fin 3 ↪ I) : Prop :=
  if compact then
    ∀ i j, i ≠ j → d (g i) (g j) ≤ 2 * RStar + beta + (2 / 5 : ℝ) * P
  else
    d (g 0) (g 1) ≤ 2 * RStar + beta ∧
    d (g 0) (g 2) ≤ 2 * RStar + 100 * P ∧ d (g 1) (g 2) ≤ 2 * RStar + 100 * P

variable [DecidableEq I]

/-- The stock of triples used for initial groups and retained triples.
Reserved pairs are included among the excluded indices. -/
@[expose] def TripleSupply (s : PackingThresholds.Input) (d : I → I → ℝ)
    (ell : ℝ) (except : Finset I) : Prop :=
  ∀ (P beta : ℝ) (blocked : Finset I), 1 ≤ P → P ≤ 2 * (s.H : ℝ) →
    0 ≤ beta → beta ≤ 3 * P → blocked.card ≤ 2 * s.H →
    (except ∪ blocked).card ≤ 102 * s.H →
    ell - s.r * (s.RStar + beta / 2) ≤ P * (s.k : ℝ) / 100 →
    ∃ (compact : Bool) (triple : Fin (1000 * s.H + s.H) → Fin 3 ↪ I),
      (∀ i j, i ≠ j → Disjoint (tripleSites (triple i)) (tripleSites (triple j))) ∧
      (∀ i, Disjoint (tripleSites (triple i)) (except ∪ blocked)) ∧
      ∀ i, TripleFits s.RStar d P beta compact (triple i)

variable {X : Type*} [MetricSpace X]

omit [DecidableEq I] in
private theorem index_selected_triple (mark : I → X) {RStar P beta : ℝ}
    (compact : Bool) (g : Finset I) (hCard : g.card = 3)
    (hFit : if compact then CompactGroup mark (RStar + beta / 2) P g
      else PairGroup mark RStar (RStar + beta / 2) P g) :
    ∃ e : Fin 3 ↪ I, tripleSites e = g ∧
      TripleFits RStar (fun i j => dist (mark i) (mark j)) P beta compact e := by
  cases compact
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hClose, hzx, hzy⟩ := hFit
    let f : Fin 3 → I := ![x, y, z]
    have hInjective : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
    let e : Fin 3 ↪ I := ⟨f, hInjective⟩
    have heq : tripleSites e = g := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨i, rfl⟩ := mem_tripleSites.mp hw
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
      · simp [tripleSites, hCard]
    refine ⟨e, heq, ?_⟩
    change dist (mark x) (mark y) ≤ 2 * RStar + beta ∧
      dist (mark x) (mark z) ≤ 2 * RStar + 100 * P ∧
      dist (mark y) (mark z) ≤ 2 * RStar + 100 * P
    exact ⟨by linarith only [hClose], (dist_comm _ _).trans_le hzx, (dist_comm _ _).trans_le hzy⟩
  · let e₀ : Fin 3 ≃ g := (finCongr hCard.symm).trans g.equivFin.symm
    let e : Fin 3 ↪ I := e₀.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have heq : tripleSites e = g := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, rfl⟩ := mem_tripleSites.mp hx
        exact (e₀ i).property
      · simp [tripleSites, hCard]
    refine ⟨e, heq, fun i j hne => ?_⟩
    have h := hFit (e₀ i).property (e₀ j).property (fun h => hne (e.injective h))
    change dist (mark (e i)) (mark (e j)) ≤ 2 * (RStar + beta / 2) + 2 * (P / 5) at h
    change dist (mark (e i)) (mark (e j)) ≤ 2 * RStar + beta + (2 / 5 : ℝ) * P
    linarith only [h]

variable [Fintype I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The actual metric selection supplies the V3 groups with their prescribed
size, disjointness and distance bounds. -/
theorem tripleSupply_of_metric_selection (s : PackingThresholds.Input)
    (tree : TreeMetric X) (mark : I → X)
    (hCard : Fintype.card I = s.q (6000 * s.H))
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < dist (mark i) (mark j))
    (except : Finset I) :
    TripleSupply s (fun i j => dist (mark i) (mark j))
      (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal except := by
  intro P beta blocked hP₀ hPHi hβ₀ hβHi _ hExcluded hLength
  let ρ := s.RStar + beta / 2
  have hP : 0 < P := by linarith only [hP₀]
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; linarith only [s.RStar_pos, hβ₀]
  have hρR : ρ ≤ s.RStar + 3 * P / 2 := by dsimp only [ρ]; linarith only [hβHi]
  have hScale : (10 ^ 12 : ℝ) * s.H ≤ s.k := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)).mp s.H_le_k_real
    simpa only [mul_comm] using h
  have hH₁ : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hk : (100 : ℝ) ≤ s.k := by linarith only [hScale, hH₁]
  have hRρ : ρ < 2 * s.RStar := by
    linarith only [hρR, hPHi, hScale, hH₁, s.half_k_le_RStar]
  have h7P : 7 * P ≤ s.RStar := by
    linarith only [hPHi, hScale, hH₁, s.half_k_le_RStar]
  have hcardR : s.r = (Fintype.card I : ℝ) := by
    simp only [PackingThresholds.Input.r, hCard]
  have hCardLow : (s.k : ℝ) - s.H ≤ (Fintype.card I : ℝ) :=
    s.q_H_spec_real.trans_eq hcardR
  have hLength' : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal -
      (Fintype.card I : ℝ) * ρ ≤ P * s.k / 100 := by rwa [← hcardR]
  obtain ⟨selected, hSelected, hDistinct, hSelectedCard, hType⟩ :=
    ManyTripleSelection.exists_disjoint_homogeneous_triples_of_rank_bound tree mark rfl
      hP hρ hρR hRρ h7P hk s.H_le_k_real hCardLow (fun {i j} h => hSep i j h)
      hLength' (except ∪ blocked) hExcluded
  let index : Fin (1000 * s.H + s.H) ≃ selected :=
    (finCongr hSelectedCard.symm).trans selected.equivFin.symm
  have hEach (compact : Bool)
      (h : ∀ g ∈ selected, if compact then CompactGroup mark ρ P g
        else PairGroup mark s.RStar ρ P g) :
      ∃ (triple : Fin (1000 * s.H + s.H) → Fin 3 ↪ I),
        (∀ i j, i ≠ j → Disjoint (tripleSites (triple i)) (tripleSites (triple j))) ∧
        (∀ i, Disjoint (tripleSites (triple i)) (except ∪ blocked)) ∧
        ∀ i, TripleFits s.RStar (fun i j => dist (mark i) (mark j)) P beta compact (triple i) := by
    have indexed (i : Fin (1000 * s.H + s.H)) :
        ∃ e : Fin 3 ↪ I, tripleSites e = (index i).val ∧
          TripleFits s.RStar (fun i j => dist (mark i) (mark j)) P beta compact e :=
      index_selected_triple mark (RStar := s.RStar) (beta := beta) compact (index i).val
        (mem_powersetCard.mp (hSelected (index i).property)).2 (h _ (index i).property)
    choose triple hEq hFit using indexed
    refine ⟨triple, fun i j hij => ?_, fun i => ?_, hFit⟩
    · rw [hEq, hEq]
      exact hDistinct (index i).property (index j).property
        (fun h => hij (index.injective (Subtype.ext h)))
    · rw [hEq]
      refine Finset.disjoint_left.mpr fun x hx hxe => ?_
      have h := (mem_powersetCard.mp (hSelected (index i).property)).1 hx
      exact (mem_sdiff.mp h).2 hxe
  rcases hType with h | h
  · exact ⟨false, hEach false (fun _ hg => h _ hg)⟩
  · exact ⟨true, hEach true (fun _ hg => h _ hg)⟩

/-- Distance in the auxiliary tree, after extending each tip by its charge. -/
@[expose] noncomputable def chargedDist (tip : I → X) (charge : I → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else dist (tip i) (tip j) + charge i + charge j

/-- Realize the charged distances by pendant segments and select triples in
their actual metric hull. -/
theorem exists_charged_triple_supply [Nontrivial I]
    (s : PackingThresholds.Input) (tree : TreeMetric X) (tip : I → X)
    (d : CappedTerminalSites tip s.RStar) {U : Set X} (hUc : IsCompact U)
    (hF : indexedTreeSpan tip ⊆ U) (hfin : RealTree.lengthMeasure X U ≠ ⊤)
    (hSep : ∀ i j, i ≠ j → 2 * s.RStar < dist (tip i) (tip j))
    (hBudget : (RealTree.lengthMeasure X U).toReal ≤ (s.k : ℝ)^2 + s.slack)
    (hCard : Fintype.card I = s.q (6000 * s.H)) (except : Finset I) :
    ∃ ℓ : ℝ, ℓ ≤ (s.k : ℝ)^2 + s.slack ∧
      TripleSupply s (chargedDist tip (d.charge tree U)) ℓ except := by
  let charge := d.charge tree U
  let Y := PendantExtension.Carrier tip charge
  let : MetricSpace Y := PendantExtension.metricSpace tip charge
  let : CompactSpace Y := PendantExtension.compactSpace tip charge
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let endMark := PendantExtension.endpoint tip charge
  have treeY : TreeMetric Y := ⟨PendantExtension.fourPoint tree.1 tip charge,
    PendantExtension.hasMidpoints tip charge (fun x y => (((treeMetric_iff _).mp tree) x y).1)⟩
  have hnonneg (i : I) : 0 ≤ charge i := d.charge_nonneg tree hF hfin i
  have he (i j : I) : dist (endMark i) (endMark j) = chargedDist tip charge i j := by
    by_cases hij : i = j
    · subst j
      simp [chargedDist]
    · simpa only [chargedDist, ite_eq_right hij] using
        PendantExtension.dist_endpoints_ne tip charge hij (hnonneg i) (hnonneg j)
  have hSepY (i j : I) (hij : i ≠ j) : 2 * s.RStar < dist (endMark i) (endMark j) := by
    rw [he, chargedDist, ite_eq_right hij]
    linarith only [hSep i j hij, hnonneg i, hnonneg j]
  have hLength := d.charged_tip_hull_length_le tree hUc hF hfin hSep treeY
  have hcost := (ENNReal.toReal_mono hfin hLength).trans hBudget
  have hsup := tripleSupply_of_metric_selection s treeY endMark hCard hSepY except
  exact ⟨_, hcost, (funext fun i => funext (he i)) ▸ hsup⟩

end Burning.PackingTripleSupply

module

public import Burning.ManyLabels
public import Burning.ManyTripleCover

@[expose] public section

namespace Burning.ManyFinish

open Set Metric MeasureTheory BGW.ContinuumTrees ManyLabels
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] [Nonempty I]

/-- The selected indices in the order in which the separate stages use them.
The central assignment only leaves private trees at nonexceptional indices. -/
structure Plan (b : Schedule) (I : Type*) where
  initial : Fin b.initial → Finset I
  retained : Fin b.triples → Fin 3 ↪ I
  exceptional : Fin b.exceptional → I
  leader : Fin b.leaders → I
  other : Fin b.remaining → I
  leaderOf : Fin b.remaining → Fin b.leaders
  leader_nonexceptional : ∀ j, leader j ∉ range exceptional
  site_cases : ∀ i ∉ range exceptional,
    (∃ j, i ∈ initial j) ∨ (∃ j a, retained j a = i) ∨ i ∈ range leader ∨ i ∈ range other

variable {b : Schedule}

/-- A small ball's usable width, including its extra width if it has a spare. -/
noncomputable def effectiveWidth (compact : Bool) (j : Fin b.triples) (a : Fin 2) : ℝ :=
  2 * ((b.label (.small (smallOrCompact compact j a))).val : ℝ) + 1 +
    match reserveFor compact (smallOrCompact compact j a) with
    | none => 0
    | some _ => (b.spare : ℝ) / 2

/-- The first arm has only the large ball. The other arms use the two small
labels indicated by the type of the retained triples. -/
noncomputable def armWidths (compact : Bool) (j : Fin b.triples) (i : Fin 3) : Option ℝ :=
  i.cases none (fun a => some (effectiveWidth compact j a))

@[simp] theorem armWidths_zero (compact : Bool) (j : Fin b.triples) : armWidths compact j 0 = none := rfl

@[simp] theorem armWidths_succ (compact : Bool) (j : Fin b.triples) (a : Fin 2) :
    armWidths compact j a.succ = some (effectiveWidth compact j a) := rfl

/-- Realise the effective width with the exact small label, and with its
indicated additional label when the compact allocation uses a spare. -/
theorem allocated_small_arm (h : TreeMetric X) (compact : Bool) (j : Fin b.triples) (a : Fin 2)
    {D : Set X} (hD : LengthLE D (effectiveWidth compact j a)) :
    Nonempty (AllocatedCover univ D ((Unit.tripleSmall j a).labels compact)) := by
  let u := Unit.tripleSmall j a
  let i := smallOrCompact compact j a
  let l := b.label (.small i)
  change LengthLE D (2*(l.val : ℝ)+1 + match reserveFor compact i with
    | none => 0 | some _ => (b.spare : ℝ)/2) at hD
  cases he : reserveFor compact i with
  | none =>
    have hl : LengthLE D (2 * (l.val : ℝ) + 1) := by
      simpa only [he, add_zero] using hD
    obtain ⟨c, hc⟩ := exists_ball_of_pairwise_dist h (r := (l.val : ℝ)+1/2)
      (fun x hx y hy => (pairwise_dist_le_of_lengthLE h hl hx hy).trans_eq (by ring))
    have hn : u.reserve compact = none := he
    rw [Unit.labels_eq_singleton hn]
    exact ⟨AllocatedCover.singletonBall l c hc⟩
  | some reserve =>
    let l' := b.label (.spare reserve)
    have hpos : 0 < (b.spare : ℝ)/2 := by
      have hh := reserve.isLt
      have hb : (0 : ℝ) < b.spare := by exact_mod_cast (show 0 < b.spare by omega)
      linarith
    have hl : 2 * ((b.spare : ℝ)/2) ≤ 2 * (l.val : ℝ) + 1 := by
      have hcast : ((b.spare : ℕ) : ℝ) ≤ l.val := by
        exact_mod_cast (show b.spare ≤ l.val by simp [l, index])
      linarith
    have hwidth : LengthLE D (2 * (l.val : ℝ) + 1 + (b.spare : ℝ)/2) := by
      simpa only [he] using hD
    obtain ⟨c, e, hc⟩ := exists_two_balls_of_lengthLE h hpos hl hwidth
    have hlreserve : (b.spare : ℝ) ≤ 2*(l'.val : ℝ)+1 := spare_width_of_reserve he
    have hh : D ⊆ closedBall c ((l.val : ℝ)+1/2) ∪ closedBall e ((l'.val : ℝ)+1/2) :=
      hc.trans (union_subset_union (closedBall_subset_closedBall (by ring_nf; rfl))
        (closedBall_subset_closedBall (by linarith)))
    have hn : u.reserve compact = some reserve := he
    rw [Unit.labels_eq_pair hn]
    exact ⟨AllocatedCover.pairBalls l l' c e (fun he' => Unit.primary_ne_spare compact u reserve
      (b.label.injective he')) hh⟩

/-- The exact shifts around the two large-block transitions. -/
def tripleOffset (t : ℕ) (j : Fin b.triples) : ℝ := (t : ℝ) + j.val

def exceptionalOffset (t : ℕ) (j : Fin b.exceptional) : ℝ := (t : ℝ) + b.triples + j.val

def leaderOffset (t : ℕ) (j : Fin b.leaders) : ℝ := (t : ℝ) + b.triples + b.exceptional + j.val

/-- The scaled bound on each ordered cost gives the prescribed nonleader width. -/
theorem nonleader_width_from_cost_order {H N t : ℕ} (hH : 0 < H)
    (hn : b.triples = 1000*H) (ht : t ≤ H) (hD : b.exceptional ≤ 100*H)
    (hg : b.leaders ≤ 21*H) (hN : (99/100 : ℝ) * b.k ≤ N) (hN0 : 0 < N)
    (j : Fin b.remaining) (i : Fin b.leaders) {cost : ℝ}
    (hcost : cost ≤ (b.k : ℝ) * ((j.val : ℝ) + b.leaders) / N) :
    cost + 2 * leaderOffset t i ≤ 2 * ((b.label (.remaining j)).val : ℝ) + 1 := by
  have hN0' : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hc : (b.k : ℝ) / N ≤ 2 := (div_le_iff₀ hN0').mpr (by linarith [Nat.cast_nonneg (α := ℝ) b.k])
  have hj : 0 ≤ (j.val : ℝ) + b.leaders := by positivity
  have hcost' : cost ≤ 2 * ((j.val : ℝ) + b.leaders) := by
    exact hcost.trans (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hc hj)
  have hi : (i.val : ℝ) ≤ b.leaders := by exact_mod_cast i.isLt.le
  have hT : (t : ℝ) ≤ H := by exact_mod_cast ht
  have hDR : (b.exceptional : ℝ) ≤ 100 * H := by exact_mod_cast hD
  have hG : (b.leaders : ℝ) ≤ 21 * H := by exact_mod_cast hg
  have hTR : (b.triples : ℝ) = 1000 * H := by exact_mod_cast hn
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  simp only [label_val, index, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, leaderOffset]
  linarith [Nat.cast_nonneg (α := ℝ) b.spare]

/-- Assemble the separate initial, exceptional, triple and final-group balls.
All centre choices are made in the augmented ambient tree, then projected
onto the compact original tree. -/
theorem covers_of_allocated_stages {tip : I → X} {R : ℝ} (d : CappedTerminalSites tip R)
    (h : TreeMetric X) {T U : Set X} (hT : IsCompact T) (hTne : T.Nonempty)
    (hTconv : ∀ x ∈ T, ∀ y ∈ T, segment x y ⊆ T)
    (hTU : T ⊆ U) (hU : ∀ x ∈ U, ∀ y ∈ U, segment x y ⊆ U)
    (hF : indexedTreeSpan tip ⊆ U)
    (hsep : ∀ i j, i ≠ j → 2*R < dist (tip i) (tip j))
    (charge : I → ℝ) (hcharge : ∀ i, 0 ≤ charge i)
    (hOff : ∀ i, RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal (charge i))
    (height : ∀ i z, z ∈ d.privateTree h U i → dist (d.site i) z ≤ d.stemLength i)
    (plan : Plan b I) (compact : Bool) (t : ℕ) {slack : ℝ}
    (hR : R + b.initial = (b.k : ℝ) - 1/2 + t)
    (hOffsets : (t : ℝ) + b.triples + b.exceptional + b.leaders ≤ slack)
    (initialDemand : Fin b.initial → Set X) (exceptionalDemand : Fin b.exceptional → Set X)
    (hInitial : ∀ j i, i ∈ plan.initial j → d.privateTree h T i ⊆ initialDemand j)
    (hInitialDiam : ∀ j x, x ∈ initialDemand j → ∀ y ∈ initialDemand j,
      dist x y ≤ 2 * (((b.label (.initial j)).val : ℝ)+1/2))
    (hExceptionalDiam : ∀ i x, x ∈ exceptionalDemand i → ∀ y ∈ exceptionalDemand i,
      dist x y ≤ 2 * (R-slack))
    (hSmall : ∀ i ∉ range plan.exceptional, ∀ x ∈ d.privateTree h T i, ∀ y ∈ d.privateTree h T i,
      dist x y ≤ 2 * (R-slack))
    (hCentral : T ⊆ (⋃ i, initialDemand i) ∪ (⋃ i, exceptionalDemand i) ∪
      ⋃ i : {i // i ∉ range plan.exceptional}, d.privateTree h T i.val)
    (hFinalWidth : ∀ j, dist (d.site (plan.leader (plan.leaderOf j))) (d.site (plan.other j)) +
        2 * charge (plan.other j) + 2 * leaderOffset t (plan.leaderOf j) ≤
        2 * ((b.label (.remaining j)).val : ℝ) + 1)
    (hRetained : ∀ j : Fin b.triples, ∃ c : X,
      d.privateTree h U (plan.retained j 0) ⊆ closedBall c (R-tripleOffset t j) ∧
      ∀ a : Fin 2, LengthLE {z ∈ d.privateTree h U (plan.retained j a.succ) |
        R-tripleOffset t j < dist c z} (effectiveWidth compact j a)) : Covers T b.k := by
  classical
  have hmono (i : I) : d.privateTree h T i ⊆ d.privateTree h U i :=
    fun _ hx => ⟨hTU hx.1, hx.2⟩
  choose centre hLarge hResidual using hRetained
  let leaderDepth (j : Fin b.leaders) := R - 2*leaderOffset t j
  let demand (u : Unit b) : Set X := match u with
    | .initial j => initialDemand j
    | .tripleLarge j => closedBall (centre j) (R-tripleOffset t j)
    | .tripleSmall j a => {z ∈ d.privateTree h U (plan.retained j a.succ) | R-tripleOffset t j < dist (centre j) z}
    | .exceptional j => exceptionalDemand j
    | .leader j => d.privateTree h T (plan.leader j) ∪ closedBall (d.site (plan.leader j)) (leaderDepth j)
    | .remaining j => {z ∈ d.privateTree h T (plan.other j) |
        leaderDepth (plan.leaderOf j) < dist (d.site (plan.leader (plan.leaderOf j))) z}
  have hparts (u : Unit b) : Nonempty (AllocatedCover univ (demand u) (u.labels compact)) := by
    cases u with
    | initial j =>
      obtain ⟨c, hc⟩ := exists_ball_of_pairwise_dist h (hInitialDiam j)
      rw [Unit.labels_eq_singleton (by rfl)]
      exact ⟨AllocatedCover.singletonBall _ c hc⟩
    | tripleLarge j =>
      have he : (((b.label (.tripleLarge j)).val : ℝ)+1/2) = R-tripleOffset t j := by
        rw [tripleLarge_radius, tripleOffset]; linarith
      rw [Unit.labels_eq_singleton (by rfl)]
      exact ⟨AllocatedCover.singletonBall _ (centre j) (he ▸ Subset.rfl)⟩
    | tripleSmall j a => exact allocated_small_arm h compact j a (hResidual j a)
    | exceptional j =>
      have hs : exceptionalOffset t j ≤ slack := by
        have hj : (j.val : ℝ) ≤ b.exceptional := by exact_mod_cast j.isLt.le
        dsimp only [exceptionalOffset]
        linarith [Nat.cast_nonneg (α := ℝ) b.leaders]
      have he : (((b.label (.exceptional j)).val : ℝ)+1/2) = R-exceptionalOffset t j := by
        rw [exceptional_radius, exceptionalOffset]; linarith
      obtain ⟨c, hc⟩ := exists_ball_of_pairwise_dist h
        (r := ((b.label (.exceptional j)).val : ℝ)+1/2) fun x hx y hy =>
        (hExceptionalDiam j x hx y hy).trans (by rw [he]; linarith)
      rw [Unit.labels_eq_singleton (by rfl)]
      exact ⟨AllocatedCover.singletonBall _ c hc⟩
    | leader j =>
      have hs : leaderOffset t j ≤ slack := by
        have hj : (j.val : ℝ) ≤ b.leaders := by exact_mod_cast j.isLt.le
        dsimp only [leaderOffset]
        linarith
      have hs0 : 0 ≤ leaderOffset t j := by unfold leaderOffset; positivity
      have he : (((b.label (.leader j)).val : ℝ)+1/2) = R-leaderOffset t j := by
        rw [leader_radius, leaderOffset]; linarith
      have hdiam (x : X) (hx : x ∈ demand (.leader j)) (y : X) (hy : y ∈ demand (.leader j)) :
          dist x y ≤ 2 * (((b.label (.leader j)).val : ℝ)+1/2) := by
        rw [he]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hSmall _ (plan.leader_nonexceptional j) _ hx _ hy).trans (by linarith)
        · have hb := mem_closedBall.mp hy
          have hh := (height _ _ (hmono _ hx)).trans (d.stemLength_le (plan.leader j))
          have htri := dist_triangle x (d.site (plan.leader j)) y
          dsimp only [leaderDepth] at hb
          linarith [dist_comm x (d.site (plan.leader j)), dist_comm y (d.site (plan.leader j))]
        · have hb := mem_closedBall.mp hx
          have hh := (height _ _ (hmono _ hy)).trans (d.stemLength_le (plan.leader j))
          have htri := dist_triangle x (d.site (plan.leader j)) y
          dsimp only [leaderDepth] at hb
          linarith
        · have hx' := mem_closedBall.mp hx
          have hy' := mem_closedBall.mp hy
          have htri := dist_triangle_right x y (d.site (plan.leader j))
          dsimp only [leaderDepth] at hx' hy'
          linarith
      obtain ⟨c, hc⟩ := exists_ball_of_pairwise_dist h hdiam
      rw [Unit.labels_eq_singleton (by rfl)]
      exact ⟨AllocatedCover.singletonBall _ c hc⟩
    | remaining j =>
      let i := plan.other j
      let a := d.site (plan.leader (plan.leaderOf j))
      let s := leaderOffset t (plan.leaderOf j)
      have haK : a ∈ d.connector := indexedTreeSpan_mark_mem d.site _
      have ha : a ∈ indexedTreeSpan tip := d.connector_subset h haK
      have hgate := d.connector_gate h hsep i a haK
      change dist (tip i) a = d.stemLength i + dist (d.site i) a at hgate
      have hbet : d.site i ∈ segment (tip i) a := mem_segment_iff.mpr hgate.symm
      have hforward (z : X) (hz : z ∈ d.privateTree h U i) (_ : R-2*s < dist a z) :
          markedTreeProjection h tip z ∈ segment a (tip i) := by
        rw [segment_comm]
        exact segment_subset_of_endpoints_in_segment h (RealTree.left_mem_segment _ _) hbet hz.2.1
      have hlength := d.arm_residual_lengthLE_of_forward_projection h hF hU ha i
        (hcharge i) (hOff i) hforward
      have hwidth : LengthLE (demand (.remaining j)) (2*((b.label (.remaining j)).val : ℝ)+1) := by
        intro n sample hn
        have hh := hlength n sample fun q => ⟨hmono i (hn q).1, (hn q).2⟩
        have hw := hFinalWidth j
        change dist a (d.site i) + 2*charge i + 2*s ≤ _ at hw
        linarith [d.stemLength_le i, dist_comm a (tip i), dist_comm a (d.site i)]
      obtain ⟨c, hc⟩ := exists_ball_of_pairwise_dist h
        (r := ((b.label (.remaining j)).val : ℝ)+1/2)
        (fun x hx y hy => (pairwise_dist_le_of_lengthLE h hwidth hx hy).trans_eq (by ring))
      rw [Unit.labels_eq_singleton (by rfl)]
      exact ⟨AllocatedCover.singletonBall _ c hc⟩
  have hcover : T ⊆ ⋃ u, demand u := by
    intro x hx
    rcases hCentral hx with (hi | he) | hp
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨.initial j, hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨.exceptional j, hj⟩
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hp
      rcases plan.site_cases i hi with ⟨j, hji⟩ | ⟨j, a, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact mem_iUnion.mpr ⟨.initial j, hInitial j i hji hxi⟩
      · by_cases hb : x ∈ closedBall (centre j) (R-tripleOffset t j)
        · exact mem_iUnion.mpr ⟨.tripleLarge j, hb⟩
        · cases a using Fin.cases with
          | zero => exact (hb (hLarge j (hmono _ hxi))).elim
          | succ a =>
            exact mem_iUnion.mpr ⟨.tripleSmall j a, hmono _ hxi, by
              rw [mem_closedBall, dist_comm] at hb; exact lt_of_not_ge hb⟩
      · exact mem_iUnion.mpr ⟨.leader j, Or.inl hxi⟩
      · by_cases hb : x ∈ closedBall (d.site (plan.leader (plan.leaderOf j))) (leaderDepth (plan.leaderOf j))
        · exact mem_iUnion.mpr ⟨.leader (plan.leaderOf j), Or.inr hb⟩
        · exact mem_iUnion.mpr ⟨.remaining j, hxi, by
            rw [mem_closedBall, dist_comm] at hb; exact lt_of_not_ge hb⟩
  exact (AllocatedCover.iUnion (Unit.labels_disjoint compact) (fun u => Classical.choice (hparts u))).project_and_complete
    h hT hTne hTconv hcover

end Burning.ManyFinish

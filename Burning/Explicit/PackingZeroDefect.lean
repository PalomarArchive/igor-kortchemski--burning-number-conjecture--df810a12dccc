module

public import Burning.Explicit.PackingCoverFinish
public import Burning.Geometry.ZeroDefectAllocation

public section

namespace Burning.PackingZeroDefect

open Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking PackingRaised
open LargeLabelGroups PackingAllocation PackingTripleSupply ManyFinish
open scoped Classical

attribute [local instance] PendantExtension.metricSpace space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : PackingExtremal.Input T k} (P : I.ExtremalPackings)
variable [Nonempty ↥P.recent] [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
variable [BorelSpace (Space I.thresholds P.recent P.appendSet)]

/-- In the zero-defect branch the concrete enlarged setup either covers the
original piece already, or supplies the close pair and its exceptional
representatives for the enlarged-tree allocation. -/
theorem zero_defect_of_setup (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) (hM : I.thresholds.M = 0) (hA : I.thresholds.A = 0)
    (hHsmall : I.thresholds.H ≤ 1000) :
    let T₀ := original I.thresholds P.recent P.appendSet T
    let R := I.thresholds.RStar
    Covers T k ∨ ∃ i j : ↥P.recent, i ≠ j ∧ dist (i : X) (j : X) ≤ 2 * R ∧
      ∃ (D : Finset ↥P.recent), D ⊆ ({i, j} : Finset ↥P.recent)ᶜ ∧ D.card < 10 ∧
        ∃ c ∈ T₀, ∃ rep : D → T₀,
          (T₀ ⊆ (closedBall c R ∪ ⋃ l : D, closedBall (rep l).val (R - exceptionalSlack I.thresholds)) ∪
            ⋃ l : {l : ↥P.recent // l ∉ ({i, j} : Finset ↥P.recent) ∪ D}, A.sites.privateTree A.tree T₀ l) ∧
          (∀ l ∈ ({i, j} : Finset ↥P.recent), A.sites.privateTree A.tree T₀ l ⊆ closedBall c R) ∧
          (∀ l x, x ∈ A.sites.privateTree A.tree T₀ l → ∀ y, y ∈ A.sites.privateTree A.tree T₀ l →
            dist x y ≤ 2 * (R - exceptionalSlack I.thresholds)) := by
  classical
  obtain ⟨n, x, rfl⟩ := exists_piece_span_succ hT
  let s := I.thresholds
  let ell := extensionHeight s P.recent P.appendSet
  let base : ↥P.recent → X := Subtype.val
  have hr : s.r = (k : ℝ) := by
    change (s.k : ℝ) + s.M - s.r = 0 at hA
    rw [hM, Nat.cast_zero, I.rank_eq] at hA
    linarith
  have hCard : Fintype.card ↥P.recent = k := by
    have hc : (Fintype.card ↥P.recent : ℝ) = k := by
      rw [Fintype.card_coe, P.recent_card]
      exact hr
    exact_mod_cast hc
  have hk : 3 ≤ k := by
    rw [← hCard, Fintype.card_coe]
    exact recent_card_at_least_three P
  have hntr : 1 < Fintype.card ↥P.recent := by omega
  let : Nontrivial ↥P.recent := ⟨Fintype.one_lt_card_iff.mp hntr⟩
  have hHBig : 10^12 * s.H ≤ k := by
    rw [← I.rank_eq]
    exact (Nat.mul_le_mul_left _ s.H_le_d).trans s.hkd
  have hR : s.RStar = (k : ℝ) - 1 / 2 := by
    rw [PackingThresholds.Input.RStar, PackingThresholds.Input.R, I.rank_eq, hM, Nat.cast_zero, sub_zero]
  have hOldR : 0 < s.RPrime := s.RPrime_pos
  have hδeq : s.delta = (k : ℝ) / 2 + s.slack := by
    rw [PackingThresholds.Input.delta, I.rank_eq, hr, hR]
    ring
  have hδ : s.delta ≤ (505 / 1000 : ℝ) * (k : ℝ) := by
    have hh : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hHsmall
    have hm := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)
    rw [hδeq, PackingThresholds.Input.slack, I.rank_eq]
    linarith
  have hBudget : (RealTree.lengthMeasure (Space s P.recent P.appendSet) (enlarged s P.recent P.appendSet (span x))).toReal ≤
      (Fintype.card ↥P.recent : ℝ) * s.RStar + s.delta := by
    rw [hCard, PackingThresholds.Input.delta, hr]
    linarith [A.length_bound]
  have hLength : spanLength x ≤ (k : ℝ)^2 := hT.2.2 n x (RealTree.sample_mem_span x)
  have hbase (i : ↥P.recent) : base i ∈ span x := I.net_subset (P.recent_packing.1 i.property)
  have hEll (i : ↥P.recent) : 0 ≤ ell i := extensionHeight_nonneg s P.recent P.appendSet i
  have hTip (i : ↥P.recent) : ell i ≤ 12000 * (s.H : ℝ) := by
    unfold ell extensionHeight
    split
    · exact le_rfl
    · positivity
  have hRadius := relaxedRadius_eq_RPrime (I := I)
  have hOldSep (i j : ↥P.recent) (hne : i ≠ j) : 2 * s.RPrime < dist (base i) (base j) := by
    have h := P.recent_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
    simpa only [hRadius] using h
  have hmax (i : ↥P.recent) (y : X) (hy : y ∈ I.net)
      (hsep : ∀ j l, j ≠ l → 2 * s.RPrime < dist (Function.update base i y j) (Function.update base i y l)) :
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal := by
    exact P.recent_hull_update_le (hRadius.symm ▸ hOldR.le) i hy (by simpa only [hRadius] using hsep)
  have hImage : PendantExtension.old base ell '' span x ⊆ enlarged s P.recent P.appendSet (span x) :=
    fun _ hz ↦ Or.inl hz
  exact PendantExtension.zero_defect_cover_or_close_pair_at_packing_scale base ell tree A.tree hEll hk hCard
    s.one_le_H hHBig hR hOldR A.sites x hLength hbase I.net_contains_leaves hOldSep hmax
    A.mark_subset A.enlarged_convex A.length_ne_top hImage A.mark_separated hBudget hTip hδ

section PairAllocation

variable {ι : Type*} [DecidableEq ι]

/-- In the zero-defect close-pair branch, the pair uses the top label and is
excluded, together with the exceptional indices, before selecting the
retained triples. -/
theorem exists_close_pair_allocation (s : PackingThresholds.Input)
    (d d' : ι → ι → ℝ) (hSym : ∀ i j, d i j = d j i)
    (hM : s.M = 0) (hA : s.A = 0) (hH : s.H ≤ 1000)
    {ell : ℝ} (hLength : ell ≤ (s.k : ℝ)^2 + s.slack)
    (except : Finset ι) (hExcept : except.card < 10)
    (supply : TripleSupply s d' ell except)
    {i j : ι} (hij : i ≠ j) (hAvoid : Disjoint ({i, j} : Finset ι) except)
    (hClose : d i j ≤ 2 * s.RStar) :
    ∃ a : Allocation s d d' except,
      a.t = 1 ∧ a.C = 1 ∧ ∀ l, a.initial l = {i, j} := by
  let pair : Finset ι := {i, j}
  have hPairCard : pair.card = 2 := Finset.card_pair hij
  have hHOneN := s.one_le_H
  have hPairBound : pair.card ≤ 2 * s.H := by omega
  have hUnionBound : (except ∪ pair).card ≤ 102 * s.H := by
    have h := Finset.card_union_le except pair
    omega
  have hHOne : (1 : ℝ) ≤ s.H := by exact_mod_cast hHOneN
  have hHUpper : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hH
  have hR : s.RStar = s.R := by
    simp only [PackingThresholds.Input.RStar, hM, Nat.cast_zero, sub_zero]
  have hR' : s.RStar + 1 / 2 = (s.k : ℝ) := by
    rw [hR, PackingThresholds.Input.R]
    ring
  have hr : s.r = (s.k : ℝ) := by
    unfold PackingThresholds.Input.A at hA
    simp only [hM, Nat.cast_zero, add_zero, sub_eq_zero] at hA
    exact hA.symm
  have hLen : ell - s.r * (s.RStar + 1 / 2) ≤ (s.k : ℝ) / 100 := by
    rw [hr, hR']
    unfold PackingThresholds.Input.slack at hLength
    have hprod := mul_le_mul_of_nonneg_right hHUpper (Nat.cast_nonneg (α := ℝ) s.k)
    nlinarith only [hLength, hprod, Nat.cast_nonneg (α := ℝ) s.k]
  obtain ⟨compact, stock, hStock, hStockAvoid, hStockFit⟩ :=
    supply 1 1 pair le_rfl (by linarith only [hHOne]) zero_le_one (by norm_num)
      hPairBound hUnionBound (by simpa only [one_mul] using hLen)
  let index (l : Fin (1000 * s.H)) : Fin (1000 * s.H + s.H) := Fin.castAdd s.H l
  have hWidth (l : Fin (s.M + 1)) (x : ι) (hx : x ∈ pair) (y : ι) (hy : y ∈ pair)
      (hne : x ≠ y) : d x y ≤ 2 * largestRadius s.R l.val := by
    have hl : l.val = 0 := by have := l.isLt; omega
    have hx' : x = i ∨ x = j := by simpa [pair] using hx
    have hy' : y = i ∨ y = j := by simpa [pair] using hy
    simp only [largestRadius, hl, Nat.cast_zero, sub_zero, ← hR]
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hne rfl).elim
    · exact hClose
    · rw [hSym]; exact hClose
    · exact (hne rfl).elim
  let a : Allocation s d d' except :=
    { P := 1
      beta := 1
      compact := compact
      t := 1
      C := 1
      spentTriples := 0
      P_pos := le_rfl
      P_le := by linarith only [hHOne]
      beta_nonneg := zero_le_one
      beta_le := by norm_num
      t_le := s.one_le_H
      C_le := by omega
      spent_le := Nat.zero_le _
      spare_eq := by simp [hA]
      type_slack := by cases compact <;> norm_num [TripleRadii.gamma, TripleRadii.compactL]
      initial := fun _ => pair
      initial_card := by simp [hPairCard]
      initial_disjoint := fun l m h => (h (Fin.ext (by have := l.isLt; have := m.isLt; omega))).elim
      initial_avoid := fun _ => hAvoid
      initial_dist := hWidth
      retained := fun l => stock (index l)
      retained_disjoint := fun l m h => hStock _ _ (fun he =>
        h (Fin.ext (congrArg (fun z : Fin (1000 * s.H + s.H) => z.val) he)))
      retained_avoid := fun l => (hStockAvoid (index l)).mono_right Finset.subset_union_left
      retained_initial := fun _ l => ((hStockAvoid (index l)).mono_right Finset.subset_union_right).symm
      retained_fit := fun l => hStockFit (index l) }
  exact ⟨a, rfl, rfl, fun _ => rfl⟩

end PairAllocation

/-- A zero-defect piece either has its cover already or gives the shared
finishing construction its allocated initial and exceptional demands. -/
theorem exists_demands_or_cover (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) (hM : I.thresholds.M = 0) (hA : I.thresholds.A = 0)
    (hHsmall : I.thresholds.H ≤ 1000) :
    let s := I.thresholds
    let T₀ := original s P.recent P.appendSet T
    let U := enlarged s P.recent P.appendSet T
    Covers T k ∨ ∃ (E : Finset ↥P.recent), E.card ≤ 100 * s.H ∧
      ∃ (p : Allocation s (fun i j : ↥P.recent => dist (i : X) (j : X))
        (chargedDist (marks s P.recent P.appendSet) (A.sites.charge A.tree U)) E),
      ∃ (initialDemand : Fin (s.M + p.t) → Set (Space s P.recent P.appendSet))
        (exceptionalDemand : Fin E.card → Set (Space s P.recent P.appendSet)),
      (∀ j i, i ∈ p.initial j → A.sites.privateTree A.tree T₀ i ⊆ initialDemand j) ∧
      (∀ j x, x ∈ initialDemand j → ∀ y, y ∈ initialDemand j →
        dist x y ≤ 2 * ((s.k : ℝ) - 1 / 2 - j.val)) ∧
      (∀ j x, x ∈ exceptionalDemand j → ∀ y, y ∈ exceptionalDemand j →
        dist x y ≤ 2 * (s.RStar - exceptionalSlack s)) ∧
      (∀ i ∉ range (fun j : Fin E.card => (EarlySites.exceptionalEquiv E j : ↥P.recent)),
        ∀ x ∈ A.sites.privateTree A.tree T₀ i, ∀ y ∈ A.sites.privateTree A.tree T₀ i,
          dist x y ≤ 2 * (s.RStar - exceptionalSlack s)) ∧
      T₀ ⊆ (⋃ j, initialDemand j) ∪ (⋃ j, exceptionalDemand j) ∪
        ⋃ i : {i : ↥P.recent // i ∉ range (fun j : Fin E.card => (EarlySites.exceptionalEquiv E j : ↥P.recent))},
          A.sites.privateTree A.tree T₀ i.val := by
  let s := I.thresholds
  let : Nontrivial ↥P.recent := recent_nontrivial P
  have hCard : Fintype.card ↥P.recent = s.q (6000 * s.H) :=
    (Fintype.card_coe P.recent).trans P.recent_card
  rcases zero_defect_of_setup P A tree hT hM hA hHsmall with hCover | hinter
  · exact Or.inl hCover
  obtain ⟨i, j, hij, hClose, E, hE, hEC, c, _hc, rep, hCover, hPairCover, hSmall⟩ := hinter
  have hM : s.M = 0 := hM
  have hA : s.A = 0 := hA
  have hRadius : s.RStar = (s.k : ℝ) - 1 / 2 := by
    simp only [PackingThresholds.Input.RStar, PackingThresholds.Input.R, hM, Nat.cast_zero, sub_zero]
  have hAvoid : Disjoint ({i, j} : Finset ↥P.recent) E := by
    refine Finset.disjoint_left.mpr fun l hl hle => ?_
    exact (Finset.mem_compl.mp (hE hle)) hl
  obtain ⟨ell, hLength, hSupply⟩ := exists_charged_triple_supply s A.tree
    (marks s P.recent P.appendSet) A.sites A.enlarged_compact A.mark_subset A.length_ne_top
    A.mark_separated A.length_bound hCard E
  obtain ⟨p, ht, _, hP⟩ := exists_close_pair_allocation s
    (fun i j : ↥P.recent => dist (i : X) (j : X)) _ (fun _ _ => dist_comm _ _)
    hM hA hHsmall hLength E hEC hSupply hij hAvoid hClose
  have hEC' : E.card ≤ 100 * s.H := by have := s.one_le_H; omega
  let enumerate := EarlySites.exceptionalEquiv E
  let initialDemand (_ : Fin (s.M + p.t)) := closedBall c s.RStar
  let exceptionalDemand (l : Fin E.card) :=
    closedBall (rep (enumerate l)).val (s.RStar - exceptionalSlack s)
  have exceptionalRange : range (fun j : Fin E.card => (enumerate j : ↥P.recent)) =
      (E : Set ↥P.recent) := EarlySites.exceptional_range (E := E)
  have hMCount : s.M + p.t = 1 := by rw [hM, ht, zero_add]
  refine Or.inr ⟨E, hEC', p, initialDemand, exceptionalDemand, ?_, ?_, ?_, ?_, ?_⟩
  · intro l v hv
    exact hPairCover v (hP l ▸ hv)
  · intro l x hx y hy
    have hl : l.val = 0 := by have := l.isLt; omega
    have hx' : dist x c ≤ s.RStar := mem_closedBall.mp hx
    have hy' : dist y c ≤ s.RStar := mem_closedBall.mp hy
    linarith only [dist_triangle_right x y c, hx', hy', hRadius, show (l.val : ℝ) = 0 by exact_mod_cast hl]
  · intro l x hx y hy
    exact (dist_triangle_right x y (rep (enumerate l)).val).trans
      (by linarith only [mem_closedBall.mp hx, mem_closedBall.mp hy])
  · intro l _ x hx y hy
    exact hSmall l x hx y hy
  · intro x hx
    rcases hCover hx with (hinit | hrep) | hrest
    · exact Or.inl (Or.inl (mem_iUnion_of_mem ⟨0, by omega⟩ hinit))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hrep
      have hh : x ∈ exceptionalDemand (enumerate.symm l) := by
        simpa [exceptionalDemand] using hl
      exact Or.inl (Or.inr (mem_iUnion_of_mem _ hh))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hrest
      have hn : l.val ∉ range (fun j : Fin E.card => (enumerate j : ↥P.recent)) := by
        rw [exceptionalRange]
        exact fun h => l.property (Finset.mem_union_right _ h)
      exact Or.inr (mem_iUnion_of_mem ⟨l.val, hn⟩ hl)

/-- The zero-defect piece is covered by its direct cover or by the common
schedule applied to the close-pair and exceptional demands. -/
theorem covers_zero_defect (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) (hM : I.thresholds.M = 0) (hA : I.thresholds.A = 0)
    (hHsmall : I.thresholds.H ≤ 1000) : Covers T k := by
  have hCard : Fintype.card ↥P.recent = I.thresholds.q (6000 * I.thresholds.H) :=
    (Fintype.card_coe P.recent).trans P.recent_card
  let : Nontrivial ↥P.recent := recent_nontrivial P
  rcases exists_demands_or_cover P A tree hT hM hA hHsmall with h | h
  · exact h
  · obtain ⟨E, hE, p, initialDemand, exceptionalDemand, hInit, hDiam, hExDiam, hSmall, hCentral⟩ := h
    simpa only [I.rank_eq] using
      A.covers_of_allocation hT.1 hCard hE p initialDemand exceptionalDemand
        hInit hDiam hExDiam hSmall hCentral

end Burning.PackingZeroDefect

module

public import Mathlib

@[expose] public section

namespace Burning.TraceIntegrality

open scoped BigOperators Pointwise

variable {D B : Type*}

/-- A list of demands is a nested-column elimination ordering when the columns containing the
next demand have nested traces on every remaining tail, hereditarily. -/
def NestedEliminationOrder [DecidableEq D] (trace : B → Finset D) : List D → Prop
  | [] => True
  | x :: xs =>
      (∀ b c, x ∈ trace b → x ∈ trace c →
        (∀ y ∈ xs, y ∈ trace b → y ∈ trace c) ∨
        (∀ y ∈ xs, y ∈ trace c → y ∈ trace b)) ∧
      NestedEliminationOrder trace xs

/-- Nonnegative real weights fractionally cover a finite list of demands when every demand has
weight at least one on the columns containing it. -/
def IsFractionalCover [Fintype B] [DecidableEq D]
    (trace : B → Finset D) (u : B → ℝ) (demands : List D) : Prop :=
  ∀ x ∈ demands, 1 ≤ ∑ b, if x ∈ trace b then u b else 0

/-- A finite set of columns covers every demand in the supplied list. -/
def IsIntegralCover [DecidableEq B] [DecidableEq D]
    (trace : B → Finset D) (columns : Finset B) (demands : List D) : Prop :=
  ∀ x ∈ demands, ∃ b ∈ columns, x ∈ trace b

/-- The cost of a finite integral cover. -/
def integralCost [DecidableEq B] (columns : Finset B) (cost : B → ℝ) : ℝ :=
  ∑ b ∈ columns, cost b

/-- The cost of a real weight vector on the columns. -/
def fractionalCost [Fintype B] (u cost : B → ℝ) : ℝ :=
  ∑ b, u b * cost b

private def reducedCost [DecidableEq D] (trace : B → Finset D) (x : D) (b₀ : B)
    (cost : B → ℝ) (b : B) : ℝ :=
  if x ∈ trace b then cost b - cost b₀ else cost b

private theorem reducedCost_nonneg [DecidableEq D] {trace : B → Finset D} {x : D} {b₀ : B}
    {cost : B → ℝ} (hcost : ∀ b, 0 ≤ cost b)
    (hmin : ∀ b, x ∈ trace b → cost b₀ ≤ cost b) (b : B) :
    0 ≤ reducedCost trace x b₀ cost b := by
  by_cases hb : x ∈ trace b
  · simp only [reducedCost, hb, ↓reduceIte]
    exact sub_nonneg.mpr (hmin b hb)
  · simp only [reducedCost, hb, ↓reduceIte]
    exact hcost b

private theorem fractionalCost_reduced_add_le [Fintype B] [DecidableEq D]
    {trace : B → Finset D} {x : D} {b₀ : B} {u cost : B → ℝ}
    (hcost₀ : 0 ≤ cost b₀)
    (hcover : 1 ≤ ∑ b, if x ∈ trace b then u b else 0) :
    fractionalCost u (reducedCost trace x b₀ cost) + cost b₀ ≤ fractionalCost u cost := by
  have hδ : cost b₀ ≤ (∑ b, if x ∈ trace b then u b else 0) * cost b₀ := by
    nlinarith
  have hsum : fractionalCost u cost =
      fractionalCost u (reducedCost trace x b₀ cost) +
        (∑ b, if x ∈ trace b then u b else 0) * cost b₀ := by
    rw [fractionalCost, fractionalCost, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : x ∈ trace b
    · simp only [reducedCost, hb, ↓reduceIte]
      ring
    · simp [reducedCost, hb]
  rw [hsum]
  exact add_le_add_right hδ _

private theorem integralCost_eq_reduced_add_singleton [DecidableEq B] [DecidableEq D]
    {trace : B → Finset D} {x : D} {minColumn selected : B} {cost : B → ℝ}
    {columns : Finset B} (hselected : selected ∈ columns) (hx : x ∈ trace selected)
    (hunique : ∀ b ∈ columns, x ∈ trace b → b = selected) :
    integralCost columns cost =
      integralCost columns (reducedCost trace x minColumn cost) + cost minColumn := by
  unfold integralCost
  calc
    ∑ b ∈ columns, cost b =
        ∑ b ∈ columns, (reducedCost trace x minColumn cost b +
          if x ∈ trace b then cost minColumn else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : x ∈ trace b <;> simp [reducedCost, hb]
    _ = (∑ b ∈ columns, reducedCost trace x minColumn cost b) +
        ∑ b ∈ columns, if x ∈ trace b then cost minColumn else 0 := by
      rw [Finset.sum_add_distrib]
    _ = (∑ b ∈ columns, reducedCost trace x minColumn cost b) + cost minColumn := by
      congr 1
      rw [Finset.sum_eq_single selected]
      · simp [hx]
      · intro b hb hbselected
        by_cases hxb : x ∈ trace b
        · exact False.elim (hbselected (hunique b hb hxb))
        · simp [hxb]
      · intro h
        exact False.elim (h hselected)

/-- Minimum nonnegative cost dominance for a hereditary nested-column elimination ordering.
The real-tree deepest-demand argument is represented solely by `NestedEliminationOrder`. -/
theorem exists_integralCover_cost_le [Fintype B] [DecidableEq B] [DecidableEq D]
    (trace : B → Finset D) (demands : List D) (hnested : NestedEliminationOrder trace demands)
    (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) (hfractional : IsFractionalCover trace u demands)
    (cost : B → ℝ) (hcost : ∀ b, 0 ≤ cost b) :
    ∃ columns : Finset B, IsIntegralCover trace columns demands ∧
      integralCost columns cost ≤ fractionalCost u cost := by
  classical
  induction demands generalizing u cost with
  | nil =>
      refine ⟨∅, by simp [IsIntegralCover], ?_⟩
      simp only [integralCost, Finset.sum_empty]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hu b) (hcost b)
  | cons x xs ih =>
      have hxcover : 1 ≤ ∑ b, if x ∈ trace b then u b else 0 :=
        hfractional x (by simp)
      have hnonempty : (Finset.univ.filter fun b => x ∈ trace b).Nonempty := by
        by_contra h
        have hzero : (∑ b, if x ∈ trace b then u b else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b _
          by_cases hb : x ∈ trace b
          · exact False.elim (h ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
          · simp [hb]
        rw [hzero] at hxcover
        linarith
      obtain ⟨b₀, hb₀, hmin⟩ :=
        (Finset.univ.filter fun b => x ∈ trace b).exists_min_image cost hnonempty
      have hb₀x : x ∈ trace b₀ := (Finset.mem_filter.mp hb₀).2
      have hmin' : ∀ b, x ∈ trace b → cost b₀ ≤ cost b := by
        intro b hb
        exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have htail : IsFractionalCover trace u xs := by
        intro y hy
        exact hfractional y (by simp [hy])
      obtain ⟨columns, hcover, hcostle⟩ := ih hnested.2 u hu htail
        (reducedCost trace x b₀ cost) (reducedCost_nonneg hcost hmin')
      have hfractionalle :
          fractionalCost u (reducedCost trace x b₀ cost) + cost b₀ ≤
            fractionalCost u cost :=
        fractionalCost_reduced_add_le (hcost b₀) hxcover
      by_cases hselected : (columns.filter fun b => x ∈ trace b).Nonempty
      · let restricted (b : B) := (trace b).filter fun y => y ∈ xs
        obtain ⟨bmax, hbmax, hlargest⟩ :=
          (columns.filter fun b => x ∈ trace b).exists_max_image
            (fun b => (restricted b).card) hselected
        have hbmaxmem : bmax ∈ columns := (Finset.mem_filter.mp hbmax).1
        have hbmaxx : x ∈ trace bmax := (Finset.mem_filter.mp hbmax).2
        have hsub (c : B) (hc : c ∈ columns.filter fun b => x ∈ trace b) :
            restricted c ⊆ restricted bmax := by
          have hcx : x ∈ trace c := (Finset.mem_filter.mp hc).2
          rcases hnested.1 bmax c hbmaxx hcx with hbc | hcb
          · have hbc' : restricted bmax ⊆ restricted c := by
              intro y hy
              obtain ⟨hytrace, hyxs⟩ := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨hbc y hyxs hytrace, hyxs⟩
            have heq : restricted bmax = restricted c :=
              Finset.eq_of_subset_of_card_le hbc' (hlargest c hc)
            rw [← heq]
          · intro y hy
            obtain ⟨hytrace, hyxs⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hcb y hyxs hytrace, hyxs⟩
        let result := insert bmax (columns.filter fun b => x ∉ trace b)
        have hunique : ∀ b ∈ result, x ∈ trace b → b = bmax := by
          intro b hb hxb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · rfl
          · exact False.elim ((Finset.mem_filter.mp hb).2 hxb)
        have hresultcover : IsIntegralCover trace result (x :: xs) := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨bmax, Finset.mem_insert_self _ _, hbmaxx⟩
          obtain ⟨c, hc, hyc⟩ := hcover y hy
          by_cases hxc : x ∈ trace c
          · refine ⟨bmax, Finset.mem_insert_self _ _, ?_⟩
            have hc' : c ∈ columns.filter fun b => x ∈ trace b :=
              Finset.mem_filter.mpr ⟨hc, hxc⟩
            have hyrestricted : y ∈ restricted c := Finset.mem_filter.mpr ⟨hyc, hy⟩
            exact (Finset.mem_filter.mp (hsub c hc' hyrestricted)).1
          · exact ⟨c, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hxc⟩), hyc⟩
        have hreducedle : integralCost result (reducedCost trace x b₀ cost) ≤
            integralCost columns (reducedCost trace x b₀ cost) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact hbmaxmem
            · exact (Finset.mem_filter.mp hb).1
          · intro b _ _
            exact reducedCost_nonneg hcost hmin' b
        have hrestore := integralCost_eq_reduced_add_singleton
          (trace := trace) (x := x) (minColumn := b₀) (selected := bmax) (cost := cost)
          (Finset.mem_insert_self bmax (columns.filter fun b => x ∉ trace b)) hbmaxx hunique
        refine ⟨result, hresultcover, ?_⟩
        rw [hrestore]
        linarith
      · have hnone : ∀ b ∈ columns, x ∉ trace b := by
          intro b hb hxb
          exact hselected ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩⟩
        let result := insert b₀ columns
        have hrestore := integralCost_eq_reduced_add_singleton
          (trace := trace) (x := x) (minColumn := b₀) (selected := b₀) (cost := cost)
          (Finset.mem_insert_self b₀ columns) hb₀x
          (fun b hb hxb => by
            rcases Finset.mem_insert.mp hb with rfl | hb
            · rfl
            · exact False.elim (hnone b hb hxb))
        have hb₀not : b₀ ∉ columns := fun hb => hnone b₀ hb hb₀x
        have hreduced : integralCost result (reducedCost trace x b₀ cost) =
            integralCost columns (reducedCost trace x b₀ cost) := by
          simp [integralCost, result, hb₀not, reducedCost, hb₀x]
        refine ⟨result, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨b₀, Finset.mem_insert_self _ _, hb₀x⟩
          obtain ⟨c, hc, hyc⟩ := hcover y hy
          exact ⟨c, Finset.mem_insert_of_mem hc, hyc⟩
        · rw [hrestore, hreduced]
          linarith


/-- The incidence vector of a set of columns. -/
def coverIncidence [DecidableEq B] (columns : Finset B) : B → ℝ :=
  fun b => if b ∈ columns then 1 else 0

/-- Incidence vectors of all admissible integral covers of the supplied demands. -/
def coverVectors [DecidableEq B] [DecidableEq D] (trace : B → Finset D)
    (demands : List D) : Set (B → ℝ) :=
  coverIncidence '' {columns | IsIntegralCover trace columns demands}

/-- The nonnegative orthant on the finitely many columns. -/
def nonnegativeOrthant (B : Type*) : Set (B → ℝ) := {z | ∀ b, 0 ≤ z b}

private theorem sum_coverIncidence_mul [Fintype B] [DecidableEq B]
    (columns : Finset B) (cost : B → ℝ) :
    (∑ b, coverIncidence columns b * cost b) = integralCost columns cost := by
  unfold integralCost
  rw [← Finset.sum_subset (Finset.subset_univ columns)]
  · apply Finset.sum_congr rfl
    intro b hb
    simp [coverIncidence, hb]
  · intro b _ hb
    simp [coverIncidence, hb]

private theorem integralCost_nonnegative [DecidableEq B]
    {columns : Finset B} {cost : B → ℝ} (hcost : ∀ b, 0 ≤ cost b) :
    0 ≤ integralCost columns cost :=
  Finset.sum_nonneg fun b _ => hcost b

private theorem dual_apply_eq_sum [Fintype B] [DecidableEq B]
    (f : StrongDual ℝ (B → ℝ)) (z : B → ℝ) :
    f z = ∑ b, z b * f (Pi.single b 1) := by
  classical
  conv_lhs => rw [← (Pi.basisFun ℝ B).sum_repr z]
  simp

/-- The closed convex set of fractional vectors dominating a convex combination of integral
covers. -/
def convexDominatingSet [DecidableEq B] [DecidableEq D] (trace : B → Finset D)
    (demands : List D) : Set (B → ℝ) :=
  convexHull ℝ (coverVectors trace demands) + nonnegativeOrthant B

/-- Finite-dimensional separation upgrades minimum nonnegative cost dominance to membership in
the convex hull of integral-cover incidence vectors plus the nonnegative orthant. -/
theorem fractional_mem_convexDominatingSet [Fintype B] [DecidableEq B] [DecidableEq D]
    (trace : B → Finset D) (demands : List D) (hnested : NestedEliminationOrder trace demands)
    (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) (hfractional : IsFractionalCover trace u demands) :
    u ∈ convexDominatingSet trace demands := by
  classical
  have hfinite : (coverVectors trace demands).Finite := by
    refine Set.Finite.subset (Set.finite_range (coverIncidence (B := B))) ?_
    rintro z ⟨columns, _, rfl⟩
    exact ⟨columns, rfl⟩
  have hclosedOrthant : IsClosed (nonnegativeOrthant B) := by
    unfold nonnegativeOrthant
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_Ici.preimage (continuous_apply b)
  have hconvexOrthant : Convex ℝ (nonnegativeOrthant B) := by
    intro z hz w hw a b ha hb _ c
    exact add_nonneg (mul_nonneg ha (hz c)) (mul_nonneg hb (hw c))
  have hconvex : Convex ℝ (convexDominatingSet trace demands) := by
    unfold convexDominatingSet
    exact (convex_convexHull ℝ _).add hconvexOrthant
  have hclosed : IsClosed (convexDominatingSet trace demands) := by
    unfold convexDominatingSet
    exact hclosedOrthant.add_left_of_isCompact (hfinite.isCompact_convexHull ℝ)
  by_contra huC
  obtain ⟨f, a, hfa, haC⟩ := geometric_hahn_banach_point_closed hconvex hclosed huC
  obtain ⟨base, hbase, _⟩ := exists_integralCover_cost_le trace demands hnested u hu hfractional
    (fun _ => 0) (fun _ => le_rfl)
  have hbaseVector : coverIncidence base ∈ convexHull ℝ (coverVectors trace demands) :=
    subset_convexHull ℝ _ ⟨base, hbase, rfl⟩
  have hbaseC : coverIncidence base ∈ convexDominatingSet trace demands := by
    change coverIncidence base ∈ convexHull ℝ (coverVectors trace demands) +
      nonnegativeOrthant B
    simpa only [add_zero] using Set.add_mem_add hbaseVector
      (show (0 : B → ℝ) ∈ nonnegativeOrthant B from fun _ => le_rfl)
  have hbaseBound := haC _ hbaseC
  let cost : B → ℝ := fun b => f (Pi.single b 1)
  have hcost : ∀ b, 0 ≤ cost b := by
    intro b
    by_contra hb
    have hbneg : cost b < 0 := lt_of_not_ge hb
    let t : ℝ := (a - f (coverIncidence base) - 1) / cost b
    have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hbneg
    have htmem : t • Pi.single b (1 : ℝ) ∈ nonnegativeOrthant B := by
      intro c
      by_cases hc : c = b
      · subst c
        simpa using ht.le
      · simp [Pi.single_eq_of_ne hc]
    have hmem : coverIncidence base + t • Pi.single b (1 : ℝ) ∈
        convexDominatingSet trace demands :=
      Set.add_mem_add hbaseVector htmem
    have hbound := haC _ hmem
    have htvalue : t * cost b = a - f (coverIncidence base) - 1 := by
      dsimp only [t]
      exact div_mul_cancel₀ _ (ne_of_lt hbneg)
    simp only [map_add, map_smul, smul_eq_mul] at hbound
    change a < f (coverIncidence base) + t * cost b at hbound
    rw [htvalue] at hbound
    linarith
  obtain ⟨columns, hcover, hcostle⟩ :=
    exists_integralCover_cost_le trace demands hnested u hu hfractional cost hcost
  have hcoverVector : coverIncidence columns ∈ coverVectors trace demands :=
    ⟨columns, hcover, rfl⟩
  have hvector : coverIncidence columns ∈ convexDominatingSet trace demands := by
    change coverIncidence columns ∈ convexHull ℝ (coverVectors trace demands) +
      nonnegativeOrthant B
    simpa only [add_zero] using Set.add_mem_add
      (subset_convexHull ℝ _ hcoverVector)
      (show (0 : B → ℝ) ∈ nonnegativeOrthant B from fun _ => le_rfl)
  have hbound := haC _ hvector
  have hfu : f u = fractionalCost u cost := dual_apply_eq_sum f u
  have hfcolumns : f (coverIncidence columns) = integralCost columns cost := by
    rw [dual_apply_eq_sum, sum_coverIncidence_mul]
  have : fractionalCost u cost < integralCost columns cost := by
    rw [← hfu, ← hfcolumns]
    linarith
  exact (not_lt_of_ge hcostle this).elim


/-- Convex domination in coordinate form: a fractional cover assigns probability weights to a
finite family of integral-cover incidence vectors, and its coordinates dominate their mean. -/
theorem exists_convexCombination_dominates [Fintype B] [DecidableEq B] [DecidableEq D]
    (trace : B → Finset D) (demands : List D) (hnested : NestedEliminationOrder trace demands)
    (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) (hfractional : IsFractionalCover trace u demands) :
    ∃ (support : Finset (B → ℝ)) (weights : (B → ℝ) → ℝ),
      (∀ v ∈ support, v ∈ coverVectors trace demands) ∧
      (∀ v ∈ support, 0 ≤ weights v) ∧
      (∑ v ∈ support, weights v) = 1 ∧
      ∀ b, (∑ v ∈ support, weights v * v b) ≤ u b := by
  classical
  have huC := fractional_mem_convexDominatingSet trace demands hnested u hu hfractional
  change u ∈ convexHull ℝ (coverVectors trace demands) + nonnegativeOrthant B at huC
  rcases huC with ⟨v, hv, z, hz, rfl⟩
  have hfinite : (coverVectors trace demands).Finite := by
    refine Set.Finite.subset (Set.finite_range (coverIncidence (B := B))) ?_
    rintro w ⟨columns, _, rfl⟩
    exact ⟨columns, rfl⟩
  rw [hfinite.convexHull_eq] at hv
  rcases hv with ⟨weights, hweights, hsum, hcenter⟩
  have hcenter' : hfinite.toFinset.centerMass weights id =
      ∑ w ∈ hfinite.toFinset, weights w • w :=
    Finset.centerMass_eq_of_sum_1 _ _ hsum
  have hcomb : (∑ w ∈ hfinite.toFinset, weights w • w) = v :=
    hcenter'.symm.trans hcenter
  refine ⟨hfinite.toFinset, weights, ?_, ?_, hsum, ?_⟩
  · exact fun _ hw => hfinite.mem_toFinset.mp hw
  · exact fun v hv => hweights v (hfinite.mem_toFinset.mp hv)
  · intro b
    have hcoord := congrFun hcomb b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [hcoord]
    exact le_add_of_nonneg_right (hz b)

end Burning.TraceIntegrality

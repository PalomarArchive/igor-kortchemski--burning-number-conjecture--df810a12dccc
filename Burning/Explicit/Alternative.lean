module

public import Burning.Explicit.Finish
public import Burning.Explicit.RoundingInduction
public import Burning.Explicit.RefinementBudget
public import Burning.Explicit.BalancedRefinement
public import Burning.Explicit.ShortCoreDeepSets
public import Burning.Explicit.PriceBootstrap
public import Burning.Explicit.DeepMarks
public import Burning.Explicit.TrimmedLeaves
public import Burning.Explicit.ShellGrowth
import Burning.Geometry.RestoredPartition
import all Burning.Explicit.MeshMass
import all Burning.Explicit.DeficitNormalization

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open FixedMesh PriceCalculus BinnedBallCertificate
open scoped ENNReal Interval

universe u

namespace ExplicitAlternative

/-- A nonempty finitely generated subtree, in the ambient metric. -/
def FiniteSpan {X : Type*} [MetricSpace X] (P : Set X) : Prop :=
  ∃ (n : ℕ) (x : Fin (n + 1) → X), P = span x

noncomputable def length {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Set X) : ℝ := (RealTree.lengthMeasure X P).toReal

/-- The properties of the common price on the unit interval. -/
def UnitPrice (M : ℝ → ℝ) : Prop :=
  Monotone M ∧ (∀ s ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt M (Ici s) s) ∧ primitive M 1 ≤ 1

/-- A finite measure on a piece, with the specified ball price. -/
def HasPrice {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Set X) (σ : Measure X) (M : ℝ → ℝ) : Prop :=
  IsFiniteMeasure σ ∧ σ Pᶜ = 0 ∧
    ∀ x ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, σ.real (closedBall x s) ≤ M s

noncomputable def badIndices {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (parts : List (Set X)) (σ : Fin parts.length → Measure X) :
    Finset (Fin parts.length) := by
  classical
  exact Finset.univ.filter fun i => typicalDeficit < BalancedRefinement.deficit (σ i) (parts.get i)

/-- The hypotheses on an individual measured tree in Appendix B. -/
def AppendixPiece {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Set X) (σ : Measure X) (M : ℝ → ℝ) : Prop :=
  FiniteSpan P ∧ HasPrice P σ M ∧ 8 < length P ∧ length P ≤ 4 * pieceLength ∧
    BalancedRefinement.deficit σ P ≤ typicalDeficit

/-- The first scale considered in the short-core price lemma. -/
noncomputable def longCoreScale : ℝ := 1 / 10^7

/-- The deep points, expressed by distance from the length core. For an
exterior point this equals its distance from the component's attachment. -/
def deepRegion {X : Type*} [MetricSpace X] (P C : Set X) (τ : ℝ) : Set X :=
  {x ∈ P \ C | 1 - τ ≤ infDist x C}

end ExplicitAlternative

open ExplicitAlternative

/-- Section 8.2, in the metric divided by both the rank and the reserve radius.
In the bad-length estimate the reserve radius restores the previous scale. -/
def RefinementInput : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (k : ℕ) (parts : List (Set X)) (σ : Fin parts.length → Measure X)
    (M : ℝ → ℝ), TreeMetric X → 0 < k → UnitPrice M → PointAssembly parts S →
    (∀ i, FiniteSpan (parts.get i) ∧ HasPrice (parts.get i) (σ i) M ∧
      pieceLength ≤ length (parts.get i) ∧ length (parts.get i) ≤ 4 * pieceLength ∧
      0 ≤ BalancedRefinement.deficit (σ i) (parts.get i)) →
    (parts.length : ℝ) ≤ k / pieceLength →
    (1 - 13 * mesh) * k ≤ ∑ i, outerRadius * length (parts.get i) →
    (∑ i, BalancedRefinement.deficit (σ i) (parts.get i)) ≤ 14 * mesh * k →
    ∃ (refined : List (Set X)) (ν : Fin refined.length → Measure X),
      PointAssembly refined S ∧
      (∀ i, FiniteSpan (refined.get i) ∧ HasPrice (refined.get i) (ν i) M ∧
        8 < length (refined.get i) ∧ length (refined.get i) ≤ 4 * pieceLength ∧
        0 ≤ BalancedRefinement.deficit (ν i) (refined.get i)) ∧
      (∀ i, ∃ j, refined.get i ⊆ parts.get j ∧ ν i = (σ j).restrict (refined.get i)) ∧
      (∑ i, length (refined.get i)) = ∑ i, length (parts.get i) ∧
      (∑ i, BalancedRefinement.deficit (ν i) (refined.get i)) ≤ 14 * mesh * k ∧
      (∀ i ∈ badIndices refined ν, length (refined.get i) ≤ 24) ∧
      (∑ i ∈ badIndices refined ν, outerRadius * length (refined.get i)) <
        2 * shortCoreScale * k ∧
      (refined.length : ℝ) ≤ k / pieceLength + 87 * cutRate * k ∧
      ∃ i j, refined.get i = parts.get j ∧ ν i = σ j ∧
        pieceLength ≤ length (refined.get i) ∧
        BalancedRefinement.deficit (ν i) (refined.get i) ≤ typicalDeficit

/-- Appendix B, Lemma price-long, at both stated core diameters. -/
def PriceLongInput : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Set X) (σ : Measure X) (M : ℝ → ℝ), TreeMetric X → UnitPrice M →
    AppendixPiece P σ M →
    (longCoreScale ≤ diam (lengthCore P (length P)) →
      ∀ s ∈ Ioc (0 : ℝ) (1 / 2), M s ≤ 2 * s + 1 / 10^6) ∧
    (shortCoreScale ≤ diam (lengthCore P (length P)) → M (1 / 10) < 9 / 10)

/-- Appendix B, Lemma price-short, including the mass bound valid
without the extra lower bound on the length. -/
def PriceShortInput : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Set X) (σ : Measure X) (M : ℝ → ℝ) (h : ℝ), TreeMetric X → UnitPrice M →
    AppendixPiece P σ M → (h = longCoreScale ∨ h = shortCoreScale) →
    diam (lengthCore P (length P)) < h →
    σ.real (P \ deepRegion P (lengthCore P (length P)) (4 * h)) ≤ 2 ∧
    (pieceLength ≤ length P → (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * (4 * h))

namespace ExplicitAlternative

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem span_geometry (tree : TreeMetric X) {P : Set X} (hP : FiniteSpan P) :
    IsCompact P ∧ P.Nonempty ∧
      (∀ a ∈ P, ∀ b ∈ P, RealTree.segment a b ⊆ P) ∧
      RealTree.lengthMeasure X P ≠ ∞ := by
  obtain ⟨n, x, rfl⟩ := hP
  have hg (a b : X) := ((treeMetric_iff X).mp tree a b).1
  refine ⟨RealTree.isCompact_span tree.1 hg x, ⟨x 0, RealTree.sample_mem_span x 0⟩,
    fun _ ha _ hb => RealTree.segment_subset_span tree.1 hg x ha hb, ?_⟩
  rw [length_span tree]
  exact ENNReal.ofReal_ne_top

open RealTree (segment mem_segment_iff)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem component_eq_direction (tree : TreeMetric X) {P C : Set X}
    (hP : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    {x o : X} (hx : x ∈ P \ C) (ho : o ∈ C)
    (hgate : ∀ c ∈ C, dist x c = dist x o + dist o c) :
    connectedComponentIn (P \ C) x = P ∩ openTreeDirection o x := by
  have hn : x ≠ o := fun he => hx.2 (he ▸ ho)
  have hc : ∀ c ∈ C, c ∉ openTreeDirection o x := by
    intro c hc hdir
    have hh := hgate c hc
    change 0 < gromovProduct o x c at hdir
    rw [gromovProduct_eq, dist_comm o x, hh] at hdir
    linarith
  have hsub : P ∩ openTreeDirection o x ⊆ P \ C :=
    fun z hz => ⟨hz.1, fun h => hc z h hz.2⟩
  apply Subset.antisymm
  · intro y hy
    refine ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩
    rw [treeDirection_eq_connectedComponentIn tree hn]
    have hd : connectedComponentIn (P \ C) x ⊆ ({o} : Set X)ᶜ := by
      intro z hz hzo
      have hzo' : z = o := hzo
      exact (connectedComponentIn_subset _ _ hz).2 (hzo'.symm ▸ ho)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) hd hy
  · have hpre : IsPreconnected (P ∩ openTreeDirection o x) := by
      apply isPreconnected_of_forall_pair
      intro y hy z hz
      exact ⟨segment y z, subset_inter (hP y hy.1 z hz.1)
        (segment_subset_treeDirection tree.1 hy.2 hz.2), RealTree.left_mem_segment _ _,
        RealTree.right_mem_segment _ _, isPreconnected_segment tree _ _⟩
    exact hpre.subset_connectedComponentIn ⟨hx.1, mem_own_treeDirection hn⟩ hsub

private theorem component_geometry (tree : TreeMetric X) {P C : Set X}
    (hP : IsCompact P) (hPconv : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P) (hCP : C ⊆ P)
    (hC : IsCompact C) (hne : C.Nonempty) (hCconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C)
    {x : X} (hx : x ∈ P \ C) :
    let U := connectedComponentIn (P \ C) x
    let o := treeProjection tree hC hne hCconv x
    let K := insert o U
    U = treeDirection P o x ∧ o ∈ C ∧ IsCompact K ∧ K ⊆ P ∧
      (∀ a ∈ K, ∀ b ∈ K, segment a b ⊆ K) ∧
      MeasurableSet U ∧ (∀ y ∈ U, infDist y C = dist o y) := by
  dsimp only
  let U := connectedComponentIn (P \ C) x
  let o := treeProjection tree hC hne hCconv x
  let K := insert o U
  have ho : o ∈ C := treeProjection_mem tree hC hne hCconv x
  have hxo : x ≠ o := fun he => hx.2 (he ▸ ho)
  have hgate (c : X) (hc : c ∈ C) : dist x c = dist x o + dist o c :=
    dist_eq_dist_treeProjection_add_dist tree hC hne hCconv hc
  have he : U = P ∩ openTreeDirection o x := component_eq_direction tree hPconv hx ho hgate
  have hKe : K = P ∩ insert o (openTreeDirection o x) := by
    ext z
    constructor
    · rintro (rfl | hz)
      · exact ⟨hCP ho, mem_insert _ _⟩
      · rw [he] at hz
        exact ⟨hz.1, Or.inr hz.2⟩
    · rintro ⟨hz, rfl | hz'⟩
      · exact mem_insert _ _
      · right
        rw [he]
        exact ⟨hz, hz'⟩
  change U = treeDirection P o x ∧ o ∈ C ∧ IsCompact K ∧ K ⊆ P ∧
    (∀ a ∈ K, ∀ b ∈ K, segment a b ⊆ K) ∧
    MeasurableSet U ∧ (∀ y ∈ U, infDist y C = dist o y)
  refine ⟨he, ho, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKe, ← closure_treeDirection tree hxo]
    exact hP.inter_right isClosed_closure
  · rw [hKe]
    exact inter_subset_left
  · rw [hKe]
    exact fun a ha b hb => subset_inter (hPconv a ha.1 b hb.1)
      (segment_subset_closedTreeDirection tree.1 ha.2 hb.2)
  · rw [he]
    exact hP.isClosed.measurableSet.inter (isOpen_treeDirection _ _).measurableSet
  · intro y hy
    have hydir : y ∈ openTreeDirection o x := (he ▸ hy).2
    rw [dist_comm o y]
    apply le_antisymm (infDist_le_dist_of_mem ho)
    apply (le_infDist hne).mpr
    intro c hc
    have hzero : gromovProduct o y c = 0 := by
      by_contra hn
      have hyc : c ∈ openTreeDirection o y :=
        lt_of_le_of_ne (gromovProduct_nonneg o y c) (Ne.symm hn)
      have hxc : c ∈ openTreeDirection o x := mem_treeDirection_trans tree.1 hydir hyc
      change 0 < gromovProduct o x c at hxc
      rw [gromovProduct_eq, dist_comm o x, hgate c hc] at hxc
      linarith
    rw [gromovProduct_eq, dist_comm o y] at hzero
    linarith [dist_nonneg (x := o) (y := c)]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exterior_components_finite (tree : TreeMetric X) {P C : Set X}
    (hP : FiniteSpan P) (hPconv : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    (hC : IsCompact C) (hne : C.Nonempty) (hCconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C) :
    (connectedComponentIn (P \ C) '' (P \ C)).Finite := by
  obtain ⟨n, w, hw⟩ := hP
  apply (Set.finite_range (fun i => connectedComponentIn (P \ C) (w i))).subset
  rintro U ⟨x, hx, rfl⟩
  let o := treeProjection tree hC hne hCconv x
  have ho : o ∈ C := treeProjection_mem tree hC hne hCconv x
  have hxo : x ≠ o := fun he => hx.2 (he ▸ ho)
  have he := component_eq_direction tree hPconv hx ho
    (fun _ hc => dist_eq_dist_treeProjection_add_dist tree hC hne hCconv hc)
  have hmem : x ∈ span w := hw ▸ hx.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  obtain ⟨j, hij⟩ := mem_iUnion.mp hi
  have to_component (i : Fin (n + 1)) (hseg : x ∈ segment o (w i)) :
      w i ∈ connectedComponentIn (P \ C) x := by
    rw [he]
    refine ⟨hw.symm ▸ RealTree.sample_mem_span w i, ?_⟩
    apply mem_treeDirection_symm
    change 0 < gromovProduct o (w i) x
    rw [gromovProduct_eq, dist_comm (w i) x]
    have h := mem_segment_iff.mp hseg
    linarith [dist_pos.mpr hxo.symm]
  rcases segment_subset_union_segments tree.1 (w i) (w j) o hij with h | h
  · rw [RealTree.segment_comm] at h
    exact ⟨i, (connectedComponentIn_eq (to_component i h)).symm⟩
  · exact ⟨j, (connectedComponentIn_eq (to_component j h)).symm⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem dist_ge_depths_of_components_ne (tree : TreeMetric X) {P C : Set X}
    (hP : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    {x y : X} (hx : x ∈ P \ C) (hy : y ∈ P \ C)
    (hne : connectedComponentIn (P \ C) x ≠ connectedComponentIn (P \ C) y) :
    infDist x C + infDist y C ≤ dist x y := by
  by_contra! h
  have hs : segment x y ⊆ P \ C := by
    intro z hz
    refine ⟨hP x hx.1 y hy.1 hz, ?_⟩
    intro hzC
    have he := mem_segment_iff.mp hz
    linarith [infDist_le_dist_of_mem (x := x) hzC, infDist_le_dist_of_mem (x := y) hzC,
      dist_comm y z]
  exact hne (connectedComponentIn_eq ((isPreconnected_segment tree x y).subset_connectedComponentIn
    (RealTree.left_mem_segment _ _) hs (RealTree.right_mem_segment _ _)))

private theorem component_length_insert {U : Set X} (tree : TreeMetric X) (o : X) :
    RealTree.lengthMeasure X (insert o U) = RealTree.lengthMeasure X U := by
  apply le_antisymm _ (measure_mono (subset_insert _ _))
  rw [← singleton_union]
  exact (measure_union_le _ _).trans (by rw [skeletal_length_singleton tree, zero_add])

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem mark_count_of_component_estimates
    {ι : Type*} [Fintype ι] (σ : Measure X) [IsFiniteMeasure σ]
    {P : Set X} (U Y : ι → Set X) (n : ι → ℕ) {τ L : ℝ}
    (hU : ∀ i, MeasurableSet (U i)) (hY : ∀ i, MeasurableSet (Y i))
    (hYU : ∀ i, Y i ⊆ U i) (hUP : ∀ i, U i ⊆ P)
    (hdis : Pairwise (Function.onFun Disjoint U))
    (hout : σ.real (P \ ⋃ i, Y i) ≤ 2) (hL : 0 ≤ L)
    (htyp : L - typicalDeficit ≤ σ.real P) (hτ : 0 ≤ τ)
    (hlocal : ∀ i, σ.real (Y i) ≤ (1 + 50 * τ) * n i + σ.real (U i \ Y i)) :
    (1 - 50 * τ) * L - 5 ≤ ∑ i, (n i : ℝ) := by
  have hYdis : Pairwise (Function.onFun Disjoint Y) :=
    fun i j hij => (hdis hij).mono (hYU i) (hYU j)
  have hRdis : Pairwise (Function.onFun Disjoint (fun i => U i \ Y i)) :=
    fun i j hij => (hdis hij).mono sdiff_subset sdiff_subset
  have hRsub : (⋃ i, U i \ Y i) ⊆ P \ ⋃ i, Y i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨hUP i hi.1, ?_⟩
    intro hxY
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxY
    by_cases hij : i = j
    · exact hi.2 (hij.symm ▸ hj)
    · exact Set.disjoint_left.mp (hdis hij) hi.1 (hYU j hj)
  have hYsum := measureReal_iUnion_fintype (μ := σ) hYdis hY
  have hRsum := measureReal_iUnion_fintype (μ := σ) hRdis (fun i => (hU i).diff (hY i))
  have hsum : σ.real P = σ.real (⋃ i, Y i) + σ.real (P \ ⋃ i, Y i) := by
    have he := measureReal_add_sdiff (μ := σ) (t := P) (MeasurableSet.iUnion hY)
    rw [union_eq_self_of_subset_left (iUnion_subset fun i => (hYU i).trans (hUP i))] at he
    exact he.symm
  have hadd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hYsum, ← hRsum] at hadd
  have hRbound := measureReal_mono (μ := σ) hRsub
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 1 + 50 * τ)).mp
  have hsq := mul_nonneg (sq_nonneg τ) hL
  norm_num [typicalDeficit] at htyp
  nlinarith only [htyp, hsum, hadd, hRbound, hout, hτ, hsq]

/-- Count one or two marks in each nonempty deep set, charging the shallow mass twice. -/
private theorem short_core_marks :
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Set X) (σ : Measure X) (M : ℝ → ℝ), TreeMetric X → UnitPrice M →
    AppendixPiece P σ M → diam (lengthCore P (length P)) < shortCoreScale →
    σ.real (P \ deepRegion P (lengthCore P (length P)) (4 * shortCoreScale)) ≤ 2 →
    (∀ s ∈ Ioo (0 : ℝ) 1, M s ≤ 1 + 24 * (4 * shortCoreScale) / (1 - s)) →
    ∃ t : Finset X, (t : Set X) ⊆ P ∧
      (t : Set X).Pairwise (fun x y => 2 - 200 * (4 * shortCoreScale) ≤ dist x y) ∧
      (1 - 50 * (4 * shortCoreScale)) * length P - 5 ≤ (t.card : ℝ) := by
  classical
  intro X _ _ _ _ P σ M tree hM hP _ hout hupper
  obtain ⟨hspan, hprice, h8, _, hdef⟩ := hP
  obtain ⟨hPc, hPne, hPconv, hPfin⟩ := span_geometry tree hspan
  let : IsFiniteMeasure σ := hprice.1
  let L := length P
  let τ := 4 * shortCoreScale
  let C := lengthCore P L
  have hτ : 0 < τ := by norm_num [τ, shortCoreScale]
  have hτ₁ : τ ≤ 1 / 100 := by norm_num [τ, shortCoreScale]
  have hδ₀ : 0 ≤ typicalDeficit := by norm_num [typicalDeficit]
  have hδτ : typicalDeficit ≤ τ := by norm_num [τ, shortCoreScale, typicalDeficit]
  have h2 : 2 ≤ L := by linarith
  have hL : RealTree.lengthMeasure X P = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hPfin).symm
  have htyp : L - typicalDeficit ≤ σ.real P := by
    change L - σ.real P ≤ typicalDeficit at hdef
    linarith
  obtain ⟨r, hr⟩ := exists_mem_lengthCore tree hPc hPconv hPne hL
    (skeletal_length_singleton tree) (by linarith : 4 ≤ L)
  have hC : IsCompact C := (isClosed_lengthCore tree hPc hL h2 hr).isCompact
  have hCP : C ⊆ P := fun _ hz => hz.1
  have hCn : C.Nonempty := ⟨r, hr⟩
  have hCconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C :=
    fun _ ha _ hb => segment_subset_lengthCore tree hPc hPconv hL h2 hr ha hb
  have hbound := compactSubtreeMassBound_of_price tree hPfin σ hprice.2.2
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hM.1.intervalIntegrable)
    hM.2.2
  let D := deepRegion P C τ
  let E := connectedComponentIn (P \ C) '' D
  have hE : E.Finite := (exterior_components_finite tree hspan hPconv hC hCn hCconv).subset
    (image_mono (fun _ hz => hz.1))
  let : Fintype E := hE.fintype
  let U (i : E) : Set X := i
  let Y (i : E) := U i ∩ D
  have hrep (i : E) : ∃ x ∈ D, connectedComponentIn (P \ C) x = U i := i.property
  choose x hx he using hrep
  let o i := treeProjection tree hC hCn hCconv (x i)
  let K i := insert (o i) (U i)
  have hgeom (i : E) : U i = treeDirection P (o i) (x i) ∧ o i ∈ C ∧
      IsCompact (K i) ∧ K i ⊆ P ∧ (∀ a ∈ K i, ∀ b ∈ K i, segment a b ⊆ K i) ∧
      MeasurableSet (U i) ∧ (∀ y ∈ U i, infDist y C = dist (o i) y) := by
    simpa only [o, K, he i] using
      component_geometry tree hPc hPconv hCP hC hCn hCconv (hx i).1
  have hUP (i : E) : U i ⊆ P := (subset_insert _ _).trans (hgeom i).2.2.2.1
  have hUN (i : E) : x i ∈ U i := he i ▸ mem_connectedComponentIn (hx i).1
  have hYc (i : E) : IsCompact (Y i) := by
    have hYeq : Y i = K i ∩ {y | 1 - τ ≤ infDist y C} := by
      ext z
      constructor
      · exact fun hz => ⟨Or.inr hz.1, hz.2.2⟩
      · rintro ⟨hz | hz, hdist⟩
        · change 1 - τ ≤ infDist z C at hdist
          rw [hz, infDist_zero_of_mem (hgeom i).2.1] at hdist
          linarith
        · have hz' : z ∈ P \ C := connectedComponentIn_subset _ _ ((he i).symm ▸ hz)
          exact ⟨hz, hz', hdist⟩
    rw [hYeq]
    exact (hgeom i).2.2.1.inter_right (isClosed_le continuous_const (continuous_infDist_pt C))
  have hYne (i : E) : (Y i).Nonempty := ⟨x i, hUN i, hx i⟩
  have hUnion : (⋃ i, Y i) = D := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_right)
    intro z hz
    let i : E := ⟨connectedComponentIn (P \ C) z, z, hz, rfl⟩
    exact mem_iUnion.mpr ⟨i, mem_connectedComponentIn hz.1, hz⟩
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    apply hij
    apply Subtype.ext
    have hi := connectedComponentIn_eq ((he i).symm ▸ hzi)
    have hj := connectedComponentIn_eq ((he j).symm ▸ hzj)
    exact (he i).symm.trans (hi.trans (hj.symm.trans (he j)))
  have hlen (i : E) : length (U i) ≤ 2 := by
    have h := measure_connectedComponentIn_lengthCore_compl_le tree hPc hPconv hL h2
      hr (hx i).1
    rw [he i] at h
    simpa only [length, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hmass (i : E) :
      length (U i) - typicalDeficit ≤ σ.real (U i) ∧
      σ.real (U i) ≤ length (U i) + typicalDeficit := by
    rw [(hgeom i).1]
    exact CoreDirectionMass.lengthCore_direction_mass_bounds tree σ hPc hPconv hL h8
      hδ₀ htyp hbound (skeletal_length_singleton tree) (hgeom i).2.1 (hx i).1.1
  choose p hp q hq hdiam using fun i => exists_diameter_pair (hYc i) (hYne i)
  let J i := dist (p i) (q i) / 2
  have hJ (i : E) : 0 ≤ J i := by dsimp [J]; positivity
  have hJlen (i : E) : 1 + J i - τ ≤ length (U i) ∧ J i ≤ 1 := by
    obtain ⟨n, w, hw⟩ := hspan
    obtain ⟨v, hv⟩ := exists_span_eq_of_compact_convex_subset_span tree (hgeom i).2.2.1
      ⟨o i, mem_insert _ _⟩ (hgeom i).2.2.2.2.1 w (hw ▸ (hgeom i).2.2.2.1)
    have hsame : spanLength v = length (U i) := by
      have heq : RealTree.lengthMeasure X (span v) = RealTree.lengthMeasure X (U i) := by
        rw [← hv]
        exact component_length_insert tree _
      rw [length_span tree] at heq
      exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => infDist_nonneg)).symm.trans
        (congrArg ENNReal.toReal heq)
    have hYK : Y i ⊆ K i := fun _ hz => Or.inr hz.1
    have hdepth (z : X) (hz : z ∈ Y i) : 1 - τ ≤ dist (o i) z :=
      ((hgeom i).2.2.2.2.2.2 z hz.1) ▸ hz.2.2
    have hlow := deepSet_one_add_radius_sub_le_spanLength tree v
      (hv ▸ (mem_insert (o i) (U i))) (hv ▸ hYK) (hp i) (hq i)
      (show dist (p i) (q i) = 2 * J i by dsimp [J]; ring) hdepth
    have hseg : segment (p i) (q i) ⊆ K i :=
      (hgeom i).2.2.2.2.1 _ (hYK (hp i)) _ (hYK (hq i))
    have hdist : dist (p i) (q i) ≤ length (U i) := by
      have hm := measure_mono (μ := RealTree.lengthMeasure X) hseg
      rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff X).mp tree) _ _).1] at hm
      change ENNReal.ofReal (dist (p i) (q i)) ≤ RealTree.lengthMeasure X (K i) at hm
      have hk : RealTree.lengthMeasure X (K i) ≠ ∞ :=
        ne_top_of_le_ne_top hPfin (measure_mono (hgeom i).2.2.2.1)
      have hd := (ENNReal.ofReal_le_iff_le_toReal hk).mp hm
      rwa [component_length_insert tree] at hd
    exact ⟨hsame ▸ hlow, by dsimp [J]; linarith [hlen i]⟩
  have hball (i : E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hJs : J i ≤ s) :
      σ.real (Y i) ≤ M s := by
    have hdiam' : diam (Y i) ≤ 2 * s :=
      diam_le_of_forall_dist_le (mul_nonneg (by norm_num) hs.1.le) (fun a ha b hb => by
        have h := hdiam i a ha b hb
        dsimp [J] at hJs
        linarith)
    obtain ⟨z, hz, hball⟩ := (exists_subtree_closedBall_iff_diam tree hPc hPne hPconv
      (inter_subset_left.trans (hUP i)) hs.1.le).mpr hdiam'
    exact (measureReal_mono hball).trans (hprice.2.2 z hz s hs)
  let n i := DeepMarks.markCount (J i) τ
  have hloc (i : E) : σ.real (Y i) ≤ (1 + 50 * τ) * n i + σ.real (U i \ Y i) := by
    let Q (s : ℝ) := if s < 1 then M s else 2 + typicalDeficit
    have hzero (hz : J i = 0) : σ.real (Y i) ≤ 1 := by
      calc
        σ.real (Y i) = ∫ _s in (0 : ℝ)..1, σ.real (Y i) := by simp
        _ ≤ primitive M 1 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          intervalIntegrable_const hM.1.intervalIntegrable (fun s hs => hball i hs (hz.symm ▸ hs.1.le))
        _ ≤ 1 := hM.2.2
    have hpos (hj : 0 < J i) : σ.real (Y i) ≤ Q (J i) := by
      by_cases hj₁ : J i < 1
      · simpa only [Q, hj₁, ite_true] using hball i ⟨hj, hj₁⟩ le_rfl
      · simp only [Q, hj₁, ite_false]
        exact (measureReal_mono inter_subset_left).trans
          ((hmass i).2.trans (add_le_add_left (hlen i) _))
    exact DeepMarks.measureReal_deepSet_le σ (hYc i).isClosed.measurableSet inter_subset_left
      hτ hδ₀ hδτ (hJ i) (hJlen i).2
      (fun s hs => by simpa only [Q, hs.2, ite_true] using hupper s hs)
      hzero hpos (hJlen i).1 (hlen i) (hmass i).1 (hmass i).2
  let marks (i : E) : Finset X := if J i ≤ 1 - 100 * τ then {p i} else {p i, q i}
  have hsep (i j : E) (hij : i ≠ j) (y : X) (hy : y ∈ Y i) (z : X) (hz : z ∈ Y j) :
      2 - 2 * τ ≤ dist y z := by
    have hyU := connectedComponentIn_eq ((he i).symm ▸ hy.1)
    have hzU := connectedComponentIn_eq ((he j).symm ▸ hz.1)
    have hn : connectedComponentIn (P \ C) y ≠ connectedComponentIn (P \ C) z := by
      intro heq
      exact hij (Subtype.ext ((he i).symm.trans (hyU.trans (heq.trans (hzU.symm.trans (he j))))))
    linarith [dist_ge_depths_of_components_ne tree hPconv hy.2.1 hz.2.1 hn, hy.2.2, hz.2.2]
  have hmarks (i : E) : (marks i : Set X) ⊆ Y i := by
    by_cases h : J i ≤ 1 - 100 * τ
    · simpa [marks, h] using hp i
    · simp [marks, h, insert_subset_iff, hp i, hq i]
  obtain ⟨hcard, hsub, hsep⟩ := DeepMarks.deepFamily_separation Y J marks hτ.le hτ₁
    (fun i => by
      by_cases h : J i ≤ 1 - 100 * τ
      · simp [marks, DeepMarks.markCount, h]
      · have hne : p i ≠ q i := by
          intro heq
          have hz : J i = 0 := by simp [J, heq]
          linarith
        simp [marks, DeepMarks.markCount, h, hne])
    hmarks
    (fun i => by
      by_cases h : J i ≤ 1 - 100 * τ
      · simp [marks, h]
      · intro y hy z hz hyz
        simp only [marks, h, ite_false, Finset.coe_insert, Finset.coe_singleton,
          mem_insert_iff, mem_singleton_iff] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact (hyz rfl).elim
        · dsimp [J] at h; linarith
        · rw [dist_comm]; dsimp [J] at h; linarith
        · exact (hyz rfl).elim)
    (fun i j hij y hy z hz => hsep i j hij y (hmarks i hy) z (hmarks j hz))
  refine ⟨Finset.univ.biUnion marks, hsub.trans ?_, hsep, ?_⟩
  · rw [hUnion]
    exact fun _ hz => hz.1.1
  · rw [hcard, Nat.cast_sum]
    exact mark_count_of_component_estimates σ U Y n (fun i => (hgeom i).2.2.2.2.2.1)
      (fun i => (hYc i).isClosed.measurableSet) (fun _ => inter_subset_left) hUP hdis
      (hUnion.symm ▸ hout) ENNReal.toReal_nonneg htyp hτ.le hloc

private theorem dist_le_subtree_length (tree : TreeMetric X) {P : Set X}
    (hfin : RealTree.lengthMeasure X P ≠ ∞)
    (hconv : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P) {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ≤ length P := by
  have hm := measure_mono (μ := RealTree.lengthMeasure X) (hconv x hx y hy)
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff X).mp tree) x y).1] at hm
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hm

private theorem mass_le_length_add_of_linear_price (tree : TreeMetric X)
    {P K : Set X} (hKP : K ⊆ P) (hK : IsCompact K) (hKn : K.Nonempty)
    (hconv : ∀ x ∈ K, ∀ y ∈ K, segment x y ⊆ K) (hfin : RealTree.lengthMeasure X K ≠ ∞)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hM : UnitPrice M)
    (hprice : HasPrice P σ M) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hlinear : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), M s ≤ 2 * s + a) :
    σ.real K ≤ length K + 4 * a := by
  let l := length K
  have hln : 0 ≤ l := ENNReal.toReal_nonneg
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hM.1.intervalIntegrable
  have hMass {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htl : 2 * t ≤ l) :
      σ.real K * t^2 ≤ l * primitive M t := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let : Nonempty K := hKn.to_subtype
    exact mass_bound_subtree_of_finiteAtomic tree hK hKn hconv σ
      (fun x hx => hprice.2.2 x (hKP hx)) hInt
      (finiteAtomicEstimate (treeMetric_subtype tree hconv)) hfin ht ht1 htl
  by_cases hl : l < 1
  · let t := max (l / 2) a
    have ht : 0 < t := ha.trans_le (le_max_right _ _)
    have ht' : t ≤ 1 / 2 := max_le (by linarith) ha'
    have hdiam : diam K ≤ 2 * t := by
      refine diam_le_of_forall_dist_le (by positivity) (fun x hx y hy => ?_)
      have ht₀ : l / 2 ≤ t := le_max_left _ _
      exact (dist_le_subtree_length tree hfin hconv hx hy).trans (by linarith)
    obtain ⟨z, hz, hzball⟩ :=
      (exists_subtree_closedBall_iff_diam tree hK hKn hconv (Subset.rfl) ht.le).mpr hdiam
    have hm := (measureReal_mono (μ := σ) hzball).trans
      ((hprice.2.2 z (hKP hz) t ⟨ht, ht'.trans_lt (by norm_num)⟩).trans (hlinear t ⟨ht, ht'⟩))
    have ht₀ : t ≤ l / 2 + a :=
      max_le (le_add_of_nonneg_right ha.le) (le_add_of_nonneg_left (by positivity))
    linarith
  · by_cases hl' : l < 2
    · have htwo : Continuous (fun s : ℝ => 2 * s) := continuous_const.mul continuous_id
      have haffine : Continuous (fun s : ℝ => 2 * s + a) := htwo.add continuous_const
      have hIntUpper : primitive M (1 / 2) ≤ 1 / 4 + a / 2 := by
        calc
          _ ≤ ∫ s in (0 : ℝ)..(1 / 2), 2 * s + a :=
            intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hM.1.intervalIntegrable
              (haffine.intervalIntegrable _ _) (fun s hs => hlinear s ⟨hs.1, hs.2.le⟩)
          _ = _ := by
            rw [intervalIntegral.integral_add (htwo.intervalIntegrable _ _) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, integral_id]
            norm_num
            ring
      have hmid := hMass (t := 1 / 2) (by norm_num) (by norm_num) (by linarith)
      have h := hmid.trans (mul_le_mul_of_nonneg_left hIntUpper hln)
      change σ.real K ≤ l + 4 * a
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hl'.le) ha.le]
    · have h := mass_le_length_of_unit_price hln hM.2.2
        (hMass zero_lt_one le_rfl (by linarith))
      linarith

/-- Only components that reach beyond the enlarged ball need separate mass charges.
Each such component contributes an arc of length four times the price error. -/
private theorem shell_step_of_linear_price (tree : TreeMetric X)
    {P : Set X} (hspan : FiniteSpan P) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hM : UnitPrice M) (hprice : HasPrice P σ M)
    {a : ℝ} (ha : 0 < a) (hlinear : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), M s ≤ 2 * s + a)
    (htyp : length P - typicalDeficit ≤ σ.real P)
    {o : X} (ho : o ∈ P) {u : ℝ} (hu : 0 ≤ u) (hu' : u + 4 * a ≤ 1 / 2) :
    let V (t : ℝ) := length (P ∩ closedBall o t)
    2 * (V u - 2 * u) - (typicalDeficit + 17 * a) ≤ V (u + 4 * a) - 2 * (u + 4 * a) := by
  classical
  dsimp only
  obtain ⟨hP, _, hPconv, hPfin⟩ := span_geometry tree hspan
  let C := P ∩ closedBall o u
  let D := P \ closedBall o (u + 4 * a)
  have heq : P \ C = P \ closedBall o u := by ext; simp [C]
  have hDC : D ⊆ P \ C := by
    rw [heq]
    exact sdiff_subset_sdiff_right (closedBall_subset_closedBall (by linarith))
  have hC : IsCompact C := hP.inter_right isClosed_closedBall
  have hCn : C.Nonempty := ⟨o, ho, mem_closedBall_self hu⟩
  have hCconv : ∀ x ∈ C, ∀ y ∈ C, segment x y ⊆ C :=
    fun x hx y hy => subset_inter (hPconv x hx.1 y hy.1) (segment_subset_closedBall tree.1 hx.2 hy.2)
  let E := connectedComponentIn (P \ C) '' D
  have hE : E.Finite := (exterior_components_finite tree hspan hPconv hC hCn hCconv).subset
    (image_mono hDC)
  let : Fintype E := hE.fintype
  let U (i : E) : Set X := i
  have hrep (i : E) : ∃ y ∈ D, connectedComponentIn (P \ C) y = U i := i.property
  choose y hy he using hrep
  let p i := treeProjection tree hC hCn hCconv (y i)
  let K i := insert (p i) (U i)
  have hgeom (i : E) : U i = treeDirection P (p i) (y i) ∧ p i ∈ C ∧
      IsCompact (K i) ∧ K i ⊆ P ∧ (∀ x ∈ K i, ∀ z ∈ K i, segment x z ⊆ K i) ∧
      MeasurableSet (U i) ∧ (∀ z ∈ U i, infDist z C = dist (p i) z) := by
    simpa only [p, K, he i] using
      component_geometry tree (C := C) hP hPconv inter_subset_left hC hCn hCconv (hDC (hy i))
  have hUC (i : E) : U i ⊆ P \ C := (he i) ▸ connectedComponentIn_subset _ _
  have hdiff (i j : E) (hij : i ≠ j) : U i ≠ U j :=
    fun h => hij (Subtype.ext h)
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hi := connectedComponentIn_eq ((he i).symm ▸ hzi)
    have hj := connectedComponentIn_eq ((he j).symm ▸ hzj)
    exact hdiff i j hij ((he i).symm.trans (hi.trans (hj.symm.trans (he j))))
  have hUlen : (∑ i, length (U i)) ≤ length P - length C := by
    let μ := RealTree.lengthMeasure X
    have hUC' : (⋃ i, U i) ⊆ P \ C := iUnion_subset hUC
    have hs := measure_iUnion (μ := μ) hdis (fun i => (hgeom i).2.2.2.2.2.1)
    have hfin : μ (P \ C) ≠ ∞ := ne_top_of_le_ne_top hPfin (measure_mono sdiff_subset)
    have hm := ENNReal.toReal_mono hfin (measure_mono (μ := μ) hUC')
    rw [hs, tsum_fintype, ENNReal.toReal_sum (fun i _ =>
      ne_top_of_le_ne_top hfin (measure_mono (hUC i)))] at hm
    change (∑ i, length (U i)) ≤ μ.real (P \ C) at hm
    rwa [measureReal_sdiff inter_subset_left hC.isClosed.measurableSet hPfin] at hm
  have hmass (i : E) : σ.real (U i) ≤ length (U i) + 4 * a := by
    have hKC := (hgeom i).2.2.2.1
    have hm := mass_le_length_add_of_linear_price tree hKC (hgeom i).2.2.1
      ⟨p i, mem_insert _ _⟩ (hgeom i).2.2.2.2.1
      (ne_top_of_le_ne_top hPfin (measure_mono hKC)) σ hM hprice ha (by linarith) hlinear
    have hlen : length (K i) = length (U i) :=
      congrArg ENNReal.toReal (component_length_insert tree _)
    exact (measureReal_mono (subset_insert _ _)).trans (hlen ▸ hm)
  have hcover : P ⊆ closedBall o (u + 4 * a) ∪ ⋃ i, U i := by
    intro z hz
    by_cases hz' : z ∈ closedBall o (u + 4 * a)
    · exact Or.inl hz'
    · let i : E := ⟨connectedComponentIn (P \ C) z, z, ⟨hz, hz'⟩, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, mem_connectedComponentIn (hDC ⟨hz, hz'⟩)⟩)
  have hcentral : σ.real (closedBall o (u + 4 * a)) ≤ 2 * (u + 4 * a) + a := by
    have hp : 0 < u + 4 * a := by linarith
    exact (hprice.2.2 o ho _ ⟨hp, hu'.trans_lt (by norm_num)⟩).trans (hlinear _ ⟨hp, hu'⟩)
  have hmassTot : σ.real P ≤
      2 * (u + 4 * a) + a + (length P - length C) + 4 * a * Fintype.card E := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmass i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
    have hmass' := (measureReal_mono (μ := σ) hcover).trans (measureReal_union_le _ _)
    have hμ := measureReal_iUnion_fintype_le (μ := σ) U
    linarith only [hmass', hμ, hsum, hUlen, hcentral,
      mul_comm (Fintype.card E : ℝ) (4 * a)]
  have hshell : 4 * a * Fintype.card E ≤ length (P ∩ closedBall o (u + 4 * a)) - length C := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ := exists_shellArcs_and_growth tree hP.isClosed hPfin
      hPconv ho y hu ha (fun i => (hy i).1) (fun i => by
        have hi := (hy i).2
        rw [Metric.mem_closedBall, dist_comm] at hi
        exact lt_of_not_ge hi)
      (fun i j hij => by
        unfold exteriorComponent
        rw [← heq, he i, he j]
        exact hdiff i j hij)
    exact hs
  have hcount := shell_count_bound_of_mass htyp hmassTot
  convert shellGrowth_recurrence rfl hcount hshell using 1
  ring

private theorem three_arms_length (tree : TreeMetric X) {P : Set X}
    (hfin : RealTree.lengthMeasure X P ≠ ∞)
    (hconv : ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P) {o : X} (ho : o ∈ P)
    (y : Fin 3 → X) (hy : ∀ i, y i ∈ P)
    (hsep : ∀ i j, i ≠ j → o ∈ segment (y i) (y j))
    {u : ℝ} (hu : 0 ≤ u) (hfar : ∀ i, u ≤ dist o (y i)) :
    3 * u ≤ length (P ∩ closedBall o u) := by
  choose p hp hdist _ using fun i => exists_point_on_segment_at_dist tree hu (hfar i)
  let A (i : Fin 3) := segment o (p i)
  have hsub (i : Fin 3) : A i ⊆ P ∩ closedBall o u := by
    have hpi := hconv o ho (y i) (hy i) (hp i)
    exact subset_inter (hconv o ho (p i) hpi) (segment_subset_closedBall tree.1
      (mem_closedBall_self hu) (by rw [Metric.mem_closedBall, dist_comm, hdist]))
  have hpair (i j : Fin 3) (hij : i ≠ j) : (A i ∩ A j).Finite := by
    apply (Set.finite_singleton o).subset
    intro z hz
    have hzi := segment_closed_under_segments tree.1 (RealTree.left_mem_segment o (y i)) (hp i) hz.1
    have hzj := segment_closed_under_segments tree.1 (RealTree.left_mem_segment o (y j)) (hp j) hz.2
    have hh := mem_segment_iff.mp (mem_segment_of_opposite_arms (hsep i j hij) hzi hzj)
    rw [dist_self, dist_comm z o] at hh
    exact mem_singleton_iff.mpr (dist_eq_zero.mp (by linarith)).symm
  have hA (i : Fin 3) : RealTree.lengthMeasure X (A i) = ENNReal.ofReal u := by
    change RealTree.lengthMeasure X (segment o (p i)) = _
    rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff X).mp tree) _ _).1, hdist]
  have hsum := lengthMeasure_iUnion_sum_of_finite_inter A
    (fun i => RealTree.measurableSet_segment o (p i)) hpair
  have hμ : RealTree.lengthMeasure X (P ∩ closedBall o u) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hm := ENNReal.toReal_mono hμ (measure_mono (μ := RealTree.lengthMeasure X) (iUnion_subset hsub))
  rw [hsum, ENNReal.toReal_sum (fun i _ => by rw [hA]; exact ENNReal.ofReal_ne_top)] at hm
  simp only [hA, ENNReal.toReal_ofReal hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hm
  exact hm

/-- One hundred radial steps contradict the piece length bound in the presence
of three long directions. -/
private theorem no_three_tall_arms (tree : TreeMetric X) {P : Set X} {σ : Measure X}
    {M : ℝ → ℝ} (hM : UnitPrice M) (hP : AppendixPiece P σ M)
    (hlinear : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), M s ≤ 2 * s + 1 / 10^6)
    {o : X} (ho : o ∈ P) (y : Fin 3 → X) (hy : ∀ i, y i ∈ P)
    (hsep : ∀ i j, i ≠ j → o ∈ segment (y i) (y j))
    (hfar : ∀ i, 9 / 10000 ≤ dist o (y i)) : False := by
  obtain ⟨hspan, hprice, _, hlen, hdef⟩ := hP
  obtain ⟨_, _, hconv, hfin⟩ := span_geometry tree hspan
  let : IsFiniteMeasure σ := hprice.1
  let a : ℝ := 1 / 10^6
  let u (i : ℕ) := (100 + 4 * (i : ℝ)) * a
  let g (i : ℕ) := length (P ∩ closedBall o (u i)) - 2 * u i
  have ha : 0 < a := by norm_num [a]
  have htyp : length P - typicalDeficit ≤ σ.real P := by
    change length P - σ.real P ≤ typicalDeficit at hdef
    linarith
  have h0 : 100 * a ≤ g 0 := by
    have h := three_arms_length tree hfin hconv ho y hy hsep
      (show 0 ≤ u 0 by norm_num [u, a]) (fun i =>
        (show u 0 ≤ 9 / 10000 by norm_num [u, a]).trans (hfar i))
    change _ ≤ length (P ∩ closedBall o (u 0)) - 2 * u 0
    simp only [u, Nat.cast_zero, mul_zero, add_zero] at h ⊢
    linarith
  have hstep (i : ℕ) (hi : i < 100) : 2 * g i - (typicalDeficit + 17 * a) ≤ g (i + 1) := by
    have hiR : (i : ℝ) < 100 := by exact_mod_cast hi
    have hnext : u (i + 1) = u i + 4 * a := by simp [u, Nat.cast_add]; ring
    have h := shell_step_of_linear_price tree hspan σ hM hprice ha hlinear htyp ho
      (show 0 ≤ u i by dsimp [u]; positivity) (show u i + 4 * a ≤ 1 / 2 by
        norm_num [u, a]
        linarith)
    simpa only [g, hnext] using h
  let d := typicalDeficit + 17 * a
  let G (i : ℕ) := if i ≤ 100 then g i else (2 : ℝ)^(i - 100) * (g 100 - d) + d
  have hGstep (i : ℕ) : 2 * G i - d ≤ G (i + 1) := by
    rcases lt_trichotomy i 100 with hi | rfl | hi
    · simpa only [G, ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)] using hstep i hi
    · norm_num [G]
      ring_nf
      exact le_rfl
    · have hf : ¬ i ≤ 100 := Nat.not_le_of_lt hi
      have hf' : ¬ i + 1 ≤ 100 := by omega
      have he : i + 1 - 100 = i - 100 + 1 := by omega
      simp only [G, ite_eq_right hf, ite_eq_right hf', he, pow_succ]
      ring_nf
      exact le_rfl
  have hg := hundred_step_shellGrowth hGstep (show 100 * a ≤ G 0 by simpa [G] using h0)
  have h100 : length (P ∩ closedBall o (u 100)) ≤ length P :=
    ENNReal.toReal_mono hfin (measure_mono inter_subset_left)
  change _ ≤ g 100 at hg
  change _ ≤ 4 * pieceLength at hlen
  dsimp only [g] at hg
  norm_num [a, u, typicalDeficit, pieceLength] at hg hlen h100
  linarith

private theorem long_price_proximity :
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Set X) (σ : Measure X) (M : ℝ → ℝ), TreeMetric X → UnitPrice M →
    AppendixPiece P σ M →
    (∀ s ∈ Ioc (0 : ℝ) (1 / 2), M s ≤ 2 * s + 1 / 10^6) →
    ∀ p ∈ P, ∀ q ∈ P, (∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist p q) →
    ∀ x ∈ P, ∃ w ∈ RealTree.segment p q, dist x w ≤ 9 / 10000 := by
  classical
  intro X _ _ _ _ P σ M tree hM hP hlinear p hp q hq hdiam x hx
  obtain ⟨_, _, hconv, _⟩ := span_geometry tree hP.1
  have hK : IsCompact (segment p q) := (RealTree.isClosed_segment _ _).isCompact
  have hKn : (segment p q).Nonempty := ⟨p, RealTree.left_mem_segment _ _⟩
  have hKconv : ∀ y ∈ segment p q, ∀ z ∈ segment p q, segment y z ⊆ segment p q :=
    fun _ hy _ hz => segment_closed_under_segments tree.1 hy hz
  obtain ⟨o, ⟨ho, hgate⟩, _⟩ := exists_unique_gate tree hK hKn hKconv x
  refine ⟨o, ho, ?_⟩
  by_contra! h
  have hp' := hgate p (RealTree.left_mem_segment _ _)
  have hq' := hgate q (RealTree.right_mem_segment _ _)
  have hpq := mem_segment_iff.mp ho
  have hloP : 9 / 10000 ≤ dist o p := by
    linarith [hdiam x hx q hq, dist_comm p o]
  have hloQ : 9 / 10000 ≤ dist o q := by
    linarith [hdiam x hx p hp, dist_comm p o]
  have hloX : 9 / 10000 ≤ dist o x := by rw [dist_comm]; exact h.le
  have hpx : o ∈ segment p x := by
    apply mem_segment_iff.mpr
    linarith [dist_comm p o, dist_comm o x, dist_comm p x]
  have hqx : o ∈ segment q x := by
    apply mem_segment_iff.mpr
    linarith [dist_comm q o, dist_comm o x, dist_comm q x]
  apply no_three_tall_arms tree hM hP hlinear (hconv p hp q hq ho) ![p, q, x]
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    have hqp : o ∈ segment q p := RealTree.segment_comm p q ▸ ho
    have hxp : o ∈ segment x p := RealTree.segment_comm p x ▸ hpx
    have hxq : o ∈ segment x q := RealTree.segment_comm q x ▸ hqx
    fin_cases i <;> fin_cases j <;> (first | exact (hij rfl).elim | assumption)
  · intro i
    fin_cases i <;> assumption

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem finiteSpan_scaled {P : Set X} (hP : FiniteSpan P) {a : ℝ} (ha : 0 < a) :
    @FiniteSpan X (scaledMetric a ha) P := by
  obtain ⟨n, x, hx⟩ := hP
  exact ⟨n, x, hx.trans (span_scaled a ha x).symm⟩

private theorem length_scaled (tree : TreeMetric X) {P : Set X} (hP : FiniteSpan P)
    {a : ℝ} (ha : 0 < a) :
    @length X (scaledMetric a ha) _ ‹BorelSpace X› P = a * length P := by
  obtain ⟨n, x, rfl⟩ := hP
  have ht := (treeMetric_scaled_iff a ha).mpr tree
  have hL : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ => infDist_nonneg
  have hscaled :
      @RealTree.lengthMeasure X (scaledMetric a ha) _ ‹BorelSpace X› (span x) =
        ENNReal.ofReal (a * spanLength x) := by
    rw [← span_scaled a ha x,
      @length_span X (scaledMetric a ha) (compactSpace_scaled a ha) _ _ ht n x,
      spanLength_scaled]
  unfold length
  rw [hscaled, length_span tree, ENNReal.toReal_ofReal (mul_nonneg ha.le hL),
    ENNReal.toReal_ofReal hL]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
@[instance_reducible]
private noncomputable def reserveMetric {k : ℕ} (hk : 0 < (k : ℝ)) : MetricSpace X :=
  scaledMetric (1 / ((k : ℝ) * outerRadius)) (one_div_pos.mpr (mul_pos hk outerRadius_pos))

private theorem mesh_rescaled (tree : TreeMetric X) {S : Set X} {k : ℕ} (hk : 0 < k)
    (D : MeshDecomposition S k) (c : D.PriceCertificate)
    (hkR : 0 < (k : ℝ)) :
    let parts := D.parts
    let σ i := ENNReal.ofReal outerRadius • pieceMeasure D.demand c.weight i
    let M s := outerRadius * commonContourPrice c.weight k (outerRadius * s)
    UnitPrice M ∧
      (∀ i, @FiniteSpan X (reserveMetric hkR) (parts.get i) ∧
        @HasPrice X (reserveMetric hkR) _ (parts.get i) (σ i) M ∧
        pieceLength ≤ @length X (reserveMetric hkR) _ ‹BorelSpace X› (parts.get i) ∧
        @length X (reserveMetric hkR) _ ‹BorelSpace X› (parts.get i) ≤ 4 * pieceLength ∧
        0 ≤ @BalancedRefinement.deficit X (reserveMetric hkR) _ _ (σ i) (parts.get i)) ∧
      (parts.length : ℝ) ≤ k / pieceLength ∧
      (1 - 13 * mesh) * k ≤
        ∑ i, outerRadius * @length X (reserveMetric hkR) _ ‹BorelSpace X› (parts.get i) ∧
      (∑ i, @BalancedRefinement.deficit X (reserveMetric hkR) _ _ (σ i) (parts.get i)) ≤
        14 * mesh * k := by
  dsimp only
  let : MeasurableSingletonClass X := ⟨fun x => isClosed_singleton.measurableSet⟩
  let a := (k : ℝ) * outerRadius
  have ha : 0 < a := mul_pos hkR outerRadius_pos
  let σ i := ENNReal.ofReal outerRadius • pieceMeasure D.demand c.weight i
  let M₀ := commonContourPrice c.weight k
  let M s := outerRadius * M₀ (outerRadius * s)
  let e := D.massDeficits tree hk c.weight c.nonneg c.total_mass c.budget
  have hspan (i : Fin D.parts.length) : FiniteSpan (D.parts.get i) :=
    exists_piece_span_succ (D.partPiece i)
  have hL (i : Fin D.parts.length) :
      @length X (reserveMetric hkR) _ ‹BorelSpace X› (D.parts.get i) = e.ell i / outerRadius := by
    calc
      _ = (1 / a) * length (D.parts.get i) := length_scaled tree (hspan i) (one_div_pos.mpr ha)
      _ = normalizedLength (D.parts.get i) k / outerRadius := by
        unfold normalizedLength length a
        field_simp
      _ = _ := rfl
  have hσ (i : Fin D.parts.length) :
      (σ i (D.parts.get i)).toReal = outerRadius * e.sigma i := by
    simp only [σ, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal outerRadius_pos.le]
    rfl
  have hdef (i : Fin D.parts.length) :
      @BalancedRefinement.deficit X (reserveMetric hkR) _ _ (σ i) (D.parts.get i) =
        rescaledDeficit e i := by
    change @length X (reserveMetric hkR) _ ‹BorelSpace X› (D.parts.get i) - (σ i (D.parts.get i)).toReal = _
    rw [hL, hσ]
    rfl
  have hM : UnitPrice M := by
    refine ⟨fun s t hst => mul_le_mul_of_nonneg_left
      (commonContourPrice_mono c.weight k (mul_le_mul_of_nonneg_left hst outerRadius_pos.le))
      outerRadius_pos.le, ?_, ?_⟩
    · intro s _
      have hscale : MapsTo (fun t : ℝ => outerRadius * t) (Ici s) (Ici (outerRadius * s)) :=
        fun _ ht => mul_le_mul_of_nonneg_left ht outerRadius_pos.le
      exact ((commonContourPrice_rightContinuous c.weight k (outerRadius * s)).comp
        (continuous_const.mul continuous_id).continuousWithinAt hscale).const_mul outerRadius
    · change primitive (fun t => outerRadius * M₀ (outerRadius * t)) 1 ≤ 1
      rw [primitive_divideDist_mulMass M₀ outerRadius_pos, mul_one]
      exact c.budget
  have hprice (i : Fin D.parts.length) : @HasPrice X (reserveMetric hkR) _ (D.parts.get i) (σ i) M := by
    refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, ?_, ?_⟩
    · change (ENNReal.ofReal outerRadius • pieceMeasure D.demand c.weight i) _ = 0
      rw [Measure.smul_apply, pieceMeasure_support D.demand_subset c.weight i, smul_zero]
    · intro x _ s hs
      change ((σ i) (@closedBall X (reserveMetric hkR).toPseudoMetricSpace x s)).toReal ≤ M s
      rw [reserveMetric, closedBall_dividedMetric a ha]
      have harg : a * s = (k : ℝ) * (outerRadius * s) := mul_assoc ..
      rw [harg]
      simp only [σ, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal outerRadius_pos.le]
      exact mul_le_mul_of_nonneg_left
        (pieceMeasure_closedBall_le_contourPrice c.nonneg k
          (mul_nonneg outerRadius_pos.le hs.1.le) i x) outerRadius_pos.le
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨finiteSpan_scaled (hspan i) (one_div_pos.mpr ha), hprice i, ?_, ?_, ?_⟩
    · rw [hL, le_div_iff₀ outerRadius_pos]
      exact (mul_le_of_le_one_right (by norm_num [pieceLength] : 0 ≤ pieceLength)
        outerRadius_lt_one.le).trans (D.length_lower i)
    · rw [hL, div_le_iff₀ outerRadius_pos]
      exact (D.length_upper i).trans (by norm_num [pieceLength, outerRadius, mesh])
    · rw [hdef]
      exact rescaledDeficit_nonneg e i
  · exact (le_div_iff₀ (by norm_num [pieceLength])).2 (D.count_bound.trans D.total_bound)
  · simp_rw [hL, mul_div_cancel₀ _ outerRadius_pos.ne']
    exact e.totalLength_lower.le
  · change (∑ i, @BalancedRefinement.deficit X (reserveMetric hkR) _ _ (σ i) (D.parts.get i)) ≤ _
    simp_rw [hdef]
    exact (sum_rescaledDeficit_lt e rfl).le

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem assembly_inter_finite {parts : List (Set X)} {S : Set X}
    (h : PointAssembly parts S) {P Q : Set X} (hP : P ∈ parts) (hQ : Q ∈ parts)
    (hne : P ≠ Q) : (P ∩ Q).Finite := by
  induction h with
  | singleton _ =>
    exact (hne ((List.mem_singleton.mp hP).trans (List.mem_singleton.mp hQ).symm)).elim
  | @adjoin parts R T x ht he ih =>
    rcases List.mem_cons.mp hP with rfl | hp
    · rcases List.mem_cons.mp hQ with rfl | hq
      · exact (hne rfl).elim
      · exact (Set.finite_singleton x).subset
          (he ▸ inter_subset_inter_right _ (ht.subset_of_mem _ hq))
    · rcases List.mem_cons.mp hQ with rfl | hq
      · rw [inter_comm]
        exact (Set.finite_singleton x).subset
          (he ▸ inter_subset_inter_right _ (ht.subset_of_mem _ hp))
      · exact ih hp hq

private theorem trimmed_leaf_budget (tree : TreeMetric X) {S : Set X} {k : ℕ}
    (hk : 10^87 ≤ k) {parts : List (Set X)} (hA : PointAssembly parts S)
    (hspan : ∀ i, FiniteSpan (parts.get i))
    (hL : ∀ i, 8 < length (parts.get i))
    (hm : (parts.length : ℝ) < 7 * shortCoreScale * k)
    (bad : Finset (Fin parts.length))
    (hbad : (∑ i ∈ bad, outerRadius * length (parts.get i)) < 2 * shortCoreScale * k)
    (hclose : ∀ i ∉ bad, ∀ p ∈ parts.get i, ∀ q ∈ parts.get i,
      (∀ x ∈ parts.get i, ∀ y ∈ parts.get i, dist x y ≤ dist p q) →
      ∀ x ∈ parts.get i, ∃ w ∈ RealTree.segment p q, dist x w ≤ 9 / 10000) :
    ∃ t : Finset X, leaves (core S (1 / (1024 * outerRadius))) ⊆ (t : Set X) ∧
      10^8 * max 1 t.card ≤ k := by
  classical
  have geom (i : Fin parts.length) := span_geometry tree (hspan i)
  have hpgeom P (hP : P ∈ parts) :
      IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, RealTree.segment x y ⊆ P := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    exact ⟨(geom i).1, (geom i).2.2.1⟩
  have hpos P (hP : P ∈ parts) : RealTree.lengthMeasure X P ≠ 0 := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    intro he
    have := hL i
    change 8 < (RealTree.lengthMeasure X (parts.get i)).toReal at this
    rw [he, ENNReal.toReal_zero] at this
    norm_num at this
  have hinj := (hA.nodup_of_pos_skeletal_length tree hpos).injective_get
  obtain ⟨hc, hconv⟩ := hA.compact_segment_closed tree.1 hpgeom
  choose p hp q hq hdiam using fun i => exists_diameter_pair (geom i).1 (geom i).2.1
  let Lbad := 2 * shortCoreScale * k / outerRadius
  have hLbad : 0 ≤ Lbad := by
    exact div_nonneg (mul_nonneg (by norm_num [shortCoreScale]) (Nat.cast_nonneg k))
      outerRadius_pos.le
  have hB : ∑ i ∈ bad, RealTree.lengthMeasure X (parts.get i) ≤ ENNReal.ofReal Lbad := by
    calc
      _ = ∑ i ∈ bad, ENNReal.ofReal (length (parts.get i)) :=
        Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (geom i).2.2.2).symm
      _ = ENNReal.ofReal (∑ i ∈ bad, length (parts.get i)) := by
        exact (ENNReal.ofReal_sum_of_nonneg (fun i (_ : i ∈ bad) =>
          (show 0 ≤ length (parts.get i) from ENNReal.toReal_nonneg))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        unfold Lbad
        rw [le_div_iff₀ outerRadius_pos, mul_comm, Finset.mul_sum]
        exact hbad.le)
  obtain ⟨t, ht, hcard⟩ := finite_leaves_trimmed_core_of_diameter_proximity tree hc hconv
    (a := 1 / (1024 * outerRadius))
    (one_div_pos.mpr (mul_pos (by norm_num) outerRadius_pos)) hLbad bad parts.get p q
    (fun i => (geom i).1) hp hq (fun i => (geom i).2.2.1)
    hA.eq_iUnion_get.subset (fun i hi x hx => by
      obtain ⟨w, hw, hd⟩ := hclose i hi _ (hp i) _ (hq i) (hdiam i) x hx
      exact ⟨w, hw, hd.trans_lt (by norm_num [outerRadius, mesh])⟩)
    (fun i j hij => finiteSet_lengthMeasure_zero
      (assembly_inter_finite hA (List.get_mem _ _) (List.get_mem _ _) (fun he => hij (hinj he)))) hB
  have hkR : (10^87 : ℝ) ≤ k := by exact_mod_cast hk
  have hcard' : (t.card : ℝ) ≤ k / 10^8 := by
    apply hcard.trans
    rw [Fintype.card_fin]
    apply max_le
    · linarith
    · have hratio : Lbad / (1 / (1024 * outerRadius)) = 1024 * (2 * shortCoreScale * k) := by
        dsimp [Lbad]
        field_simp [outerRadius_pos.ne']
      rw [hratio]
      norm_num [shortCoreScale] at hm ⊢
      linarith
  refine ⟨t, ht.ge, ?_⟩
  have hmax : max 1 (t.card : ℝ) ≤ k / 10^8 := max_le (by linarith) hcard'
  have hcount : (10^8 : ℝ) * max 1 (t.card : ℝ) ≤ k := by linarith
  exact_mod_cast hcount

private theorem marks_along_assembly (tree : TreeMetric X) {S : Set X} {k : ℕ}
    {parts : List (Set X)} (hA : PointAssembly parts S)
    (hspan : ∀ i, FiniteSpan (parts.get i))
    (hL : ∀ i, 8 < length (parts.get i))
    (bad : Finset (Fin parts.length))
    (hbad : (∑ i ∈ bad, outerRadius * length (parts.get i)) < 2 * shortCoreScale * k)
    (htotal : (1 - 13 * mesh) * k ≤ ∑ i, outerRadius * length (parts.get i))
    (hlocal : ∀ i ∉ bad, ∃ t : Finset X, (t : Set X) ⊆ parts.get i ∧
      (t : Set X).Pairwise (fun x y => 2 - 200 * (4 * shortCoreScale) ≤ dist x y) ∧
      (1 - 50 * (4 * shortCoreScale)) * length (parts.get i) - 5 ≤ (t.card : ℝ)) :
    ∃ (N : ℕ) (t : Finset X), (t : Set X) ⊆ S ∧
      (t : Set X).Pairwise (fun x y => 2 - 200 * (4 * shortCoreScale) ≤ dist x y) ∧
      (1 - 50 * (4 * shortCoreScale)) * (1 - 13 * mesh - 2 * shortCoreScale) * k -
        5 * parts.length ≤ (N : ℝ) ∧
      N ≤ t.card + (parts.length - 1) := by
  classical
  let good := badᶜ
  let c := 1 - 50 * (4 * shortCoreScale)
  have hc : 0 ≤ c := by norm_num [c, shortCoreScale]
  let s := 2 - 200 * (4 * shortCoreScale)
  have hs : 0 < s := by norm_num [s, shortCoreScale]
  have hmk (i : Fin parts.length) : ∃ t : Finset X, (t : Set X) ⊆ parts.get i ∧
      (t : Set X).Pairwise (fun x y => s ≤ dist x y) ∧
      (if i ∈ good then c * length (parts.get i) else 0) - 5 ≤ (t.card : ℝ) := by
    by_cases hi : i ∈ bad
    · exact ⟨∅, by simp, by simp, by simp [good, hi]⟩
    · simpa only [good, Finset.mem_compl, hi, not_false_eq_true, ite_true] using hlocal i hi
  choose marks hsub hsep hcount using hmk
  have hpgeom P (hP : P ∈ parts) :
      IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, RealTree.segment x y ⊆ P := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    have hg := span_geometry tree (hspan i)
    exact ⟨hg.1, hg.2.2.1⟩
  have hpos P (hP : P ∈ parts) : RealTree.lengthMeasure X P ≠ 0 := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    intro he
    have h := hL i
    change 8 < (RealTree.lengthMeasure X (parts.get i)).toReal at h
    rw [he, ENNReal.toReal_zero] at h
    norm_num at h
  obtain ⟨t, htS, htsep, htloss⟩ := exists_separated_along_assembly_indexed
    tree hA hpgeom hpos marks hs (fun i => ⟨hsub i, hsep i⟩)
  refine ⟨∑ i, (marks i).card, t, htS, htsep, ?_, htloss⟩
  have hgood : (1 - 13 * mesh - 2 * shortCoreScale) * k ≤
      ∑ i ∈ good, length (parts.get i) := by
    have hsum : (∑ i ∈ bad, outerRadius * length (parts.get i)) +
        (∑ i ∈ good, outerRadius * length (parts.get i)) =
          ∑ i, outerRadius * length (parts.get i) :=
      Finset.sum_add_sum_compl bad _
    have hnormalize : (∑ i ∈ good, outerRadius * length (parts.get i)) ≤
        ∑ i ∈ good, length (parts.get i) :=
      Finset.sum_le_sum fun _ _ => mul_le_of_le_one_left ENNReal.toReal_nonneg outerRadius_lt_one.le
    linarith
  have hcountsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcount i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum] at hcountsum
  rw [Nat.cast_sum]
  have hscaled := mul_le_mul_of_nonneg_left hgood hc
  change c * (1 - 13 * mesh - 2 * shortCoreScale) * k - 5 * parts.length ≤ _
  linarith only [hcountsum, hscaled, mul_assoc c (1 - 13 * mesh - 2 * shortCoreScale) (k : ℝ)]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem few_of_scaled_leaf_budget {S : Set X} {k : ℕ} (hk : 0 < (k : ℝ))
    (h : ∃ t : Finset X,
      @leaves X (reserveMetric hk) (@core X (reserveMetric hk) S (1 / (1024 * outerRadius))) ⊆
        (t : Set X) ∧ 10^8 * max 1 t.card ≤ k) :
    Few S k := by
  have ha : 0 < (k : ℝ) * outerRadius := mul_pos hk outerRadius_pos
  have hcore : @core X (reserveMetric hk) S (1 / (1024 * outerRadius)) = core S ((k : ℝ) / 1024) := by
    have htrim :
        1 / (1024 * outerRadius) = (1 / ((k : ℝ) * outerRadius)) * ((k : ℝ) / 1024) := by
      field_simp [hk.ne', outerRadius_pos.ne']
    ext z
    simp only [core, htrim, dist_scaled, ← mul_add, mul_right_inj' (one_div_pos.mpr ha).ne',
      mul_le_mul_iff_right₀ (one_div_pos.mpr ha)]
  obtain ⟨t, ht, hc⟩ := h
  change @leaves X (reserveMetric hk) (@core X (reserveMetric hk) S (1 / (1024 * outerRadius))) ⊆ (t : Set X) at ht
  rw [hcore] at ht
  refine ⟨t, ?_, hc⟩
  simpa only [leaves, dist_scaled, ← mul_add, mul_right_inj' (one_div_pos.mpr ha).ne'] using ht

end ExplicitAlternative

/-- The fixed-mesh argument of Section 8, given the refinement and the two
Appendix B price estimates. -/
theorem explicitGeometricAlternative_of
    (hRefine : RefinementInput.{u}) (hLong : PriceLongInput.{u}) (hShort : PriceShortInput.{u}) :
    ExplicitGeometricAlternative.{u} := by
  classical
  intro k hk X baseMetric baseCompact S tree hS hno
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hkN : 0 < k := (by norm_num : 0 < 10^87).trans_le hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkN
  obtain ⟨D⟩ := exists_meshDecomposition tree hk hS hno
  have hfrac : ¬ D.FractionalCover :=
    fun h => hno (D.covers_of_fractionalCover tree hk hS.1 h)
  obtain ⟨cert⟩ := D.exists_priceCertificate tree hS.1 hkN hfrac
  have hnormalize := mesh_rescaled tree hkN D cert hkR
  let parts := D.parts
  have hassm : PointAssembly parts S := D.assembly
  let σ i := ENNReal.ofReal outerRadius • pieceMeasure D.demand cert.weight i
  let M s := outerRadius * commonContourPrice cert.weight k (outerRadius * s)
  let a := (k : ℝ) * outerRadius
  have ha : 0 < a := mul_pos hkR outerRadius_pos
  let metric : MetricSpace X := @reserveMetric X baseMetric k hkR
  let : CompactSpace X := @compactSpace_scaled X baseMetric (1 / a) (one_div_pos.mpr ha) baseCompact
  have tree' : TreeMetric X :=
    (@treeMetric_scaled_iff X baseMetric (1 / a) (one_div_pos.mpr ha)).mpr tree
  have hnormalize' : UnitPrice M ∧
      (∀ i, FiniteSpan (parts.get i) ∧ HasPrice (parts.get i) (σ i) M ∧
        pieceLength ≤ length (parts.get i) ∧ length (parts.get i) ≤ 4 * pieceLength ∧
        0 ≤ BalancedRefinement.deficit (σ i) (parts.get i)) ∧
      (parts.length : ℝ) ≤ k / pieceLength ∧
      (1 - 13 * mesh) * k ≤ ∑ i, outerRadius * length (parts.get i) ∧
      (∑ i, BalancedRefinement.deficit (σ i) (parts.get i)) ≤ 14 * mesh * k := hnormalize
  obtain ⟨hM, hparts, hcount, htotal, hdef⟩ := hnormalize'
  obtain ⟨refined, ν, href, hR, _, hlen, _, _, hbad, hm, i₀, _, _, _, hlarge, htypical⟩ :=
    hRefine k parts σ M tree' hkN hM hassm hparts hcount htotal hdef
  let bad := badIndices refined ν
  have hgood (i : Fin refined.length) :
      i ∉ bad ↔ BalancedRefinement.deficit (ν i) (refined.get i) ≤ typicalDeficit := by
    simp [bad, badIndices]
  have hApp (i : Fin refined.length) (hi : i ∉ bad) :
      AppendixPiece (refined.get i) (ν i) M :=
    ⟨(hR i).1, (hR i).2.1, (hR i).2.2.1, (hR i).2.2.2.1, (hgood i).mp hi⟩
  have hi₀ := (hgood i₀).mpr htypical
  have hm' := refined_count_lt hkR hm
  let C i := lengthCore (refined.get i) (length (refined.get i))
  by_cases hWide : ∃ i ∉ bad, longCoreScale ≤ diam (C i)
  · obtain ⟨i, hi, hd⟩ := hWide
    have hlinear := (hLong _ _ _ tree' hM (hApp i hi)).1 hd
    refine Or.inl (@few_of_scaled_leaf_budget X baseMetric S k hkR ?_)
    exact trimmed_leaf_budget tree' hk href (fun j => (hR j).1) (fun j => (hR j).2.2.1)
      hm' bad hbad (fun j hj => long_price_proximity _ _ _ tree' hM (hApp j hj) hlinear)
  · have hsmall₀ : diam (C i₀) < longCoreScale :=
      lt_of_not_ge (fun hd => hWide ⟨i₀, hi₀, hd⟩)
    have hneg := (hShort _ _ _ longCoreScale tree' hM (hApp i₀ hi₀) (Or.inl rfl) hsmall₀).2 hlarge
    have hhigh := PriceBootstrap.nineTenths_lt_of_small_negativePart hM.1
      (hneg.trans_lt (by norm_num [longCoreScale]))
    have hsmall (i : Fin refined.length) (hi : i ∉ bad) : diam (C i) < shortCoreScale := by
      by_contra! hd
      exact hhigh.not_ge ((hLong _ _ _ tree' hM (hApp i hi)).2 hd).le
    have hshort (i : Fin refined.length) (hi : i ∉ bad) :=
      hShort _ _ _ shortCoreScale tree' hM (hApp i hi) (Or.inr rfl) (hsmall i hi)
    have hpospart := (PriceBootstrap.positivePart_integral_le_negativePart hM.1 hM.2.2).trans
      ((hshort i₀ hi₀).2 hlarge)
    have hprice s (hs : s ∈ Ioo (0 : ℝ) 1) :=
      PriceBootstrap.price_le_one_add_of_positivePart hM.1 hs hpospart
    have hRtotal : (1 - 13 * mesh) * k ≤ ∑ i, outerRadius * length (refined.get i) := by
      rw [← Finset.mul_sum, hlen, Finset.mul_sum]
      exact htotal
    obtain ⟨N, t, htS, hsep, hN, hloss⟩ := marks_along_assembly tree' href
      (fun i => (hR i).1) (fun i => (hR i).2.2.1) bad hbad hRtotal
      (fun i hi => short_core_marks _ _ _ tree' hM (hApp i hi) (hsmall i hi) (hshort i hi).1 hprice)
    refine Or.inr (@DeepMarks.many12_of_deep_mark_budget X baseMetric S k refined.length N t
      hk (by have := i₀.isLt; omega) hm' hN hloss htS ?_)
    intro x hx y hy hxy
    have hs := hsep hx hy hxy
    change 2 - 200 * (4 * shortCoreScale) ≤ (1 / a) * @dist X baseMetric.toDist x y at hs
    rw [one_div_mul_eq_div] at hs
    have hs' := (le_div_iff₀ ha).mp hs
    change DeepMarks.manyR * (2 - 2 * (100 * (4 * DeepMarks.manyH))) * k ≤
      @dist X baseMetric.toDist x y
    convert hs' using 1
    change outerRadius * (2 - 2 * (100 * (4 * shortCoreScale))) * k =
      (2 - 200 * (4 * shortCoreScale)) * ((k : ℝ) * outerRadius)
    ring

end Burning

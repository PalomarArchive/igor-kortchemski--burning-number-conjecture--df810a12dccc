module

public import Burning.TreeDirections
public import Burning.Geometry.Directions
public import Burning.TreeDecomposition

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

private theorem direction_eq_root_direction (h : TreeMetric X) {S : Set X} {r x y : X}
    (hxy : ¬x ∈ segment r y) : treeDirection S x y = treeDirection S x r := by
  have hrg : 0 < gromovProduct x r y := by
    apply lt_of_le_of_ne (gromovProduct_nonneg ..)
    exact fun he => hxy (RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr he.symm)
  ext p
  constructor
  · exact fun hp => ⟨hp.1, same_direction_trans h.1 hrg hp.2⟩
  · exact fun hp => ⟨hp.1, same_direction_trans h.1 (gromovProduct_comm x r y ▸ hrg) hp.2⟩

private theorem measure_descendants_add_direction [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {S : Set X} (hS : IsClosed S) {r x : X} :
    μ (descendants S r x) + μ (treeDirection S x r) = μ S := by
  have hunion : descendants S r x ∪ treeDirection S x r = S := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · exact hz.1
    · intro hz
      by_cases hseg : x ∈ segment r z
      · exact Or.inl ⟨hz, hseg⟩
      · refine Or.inr ⟨hz, lt_of_le_of_ne (gromovProduct_nonneg ..) ?_⟩
        intro hzero
        exact hseg (RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr hzero.symm)
  have hdisj : Disjoint (descendants S r x) (treeDirection S x r) := by
    apply Set.disjoint_left.mpr
    intro z hzD hzT
    have hzero := RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hzD.2
    have ht : 0 < gromovProduct x r z := hzT.2
    rw [hzero] at ht
    exact (lt_irrefl (0 : ℝ)) ht
  have hmeas : MeasurableSet (treeDirection S x r) :=
    hS.measurableSet.inter (isOpen_treeDirection x r).measurableSet
  calc
    _ = μ (descendants S r x ∪ treeDirection S x r) := (measure_union hdisj hmeas).symm
    _ = μ S := congrArg μ hunion

/-- A positive-mass compact subtree has a point at which every open direction
has at most half the mass. The backward direction is controlled by the mass of
the descendant subtree at the chosen deepest point. -/
theorem exists_measure_centroid [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) (μ : Measure X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hne : S.Nonempty)
    (hfinite : μ S ≠ ∞) (hpos : 0 < (μ S).toReal) :
    ∃ x ∈ S, ∀ y ∈ S, μ (treeDirection S x y) ≤
      ENNReal.ofReal ((μ S).toReal / 2) := by
  let L := (μ S).toReal
  obtain ⟨r, hr⟩ := hne
  have hL : μ S = ENNReal.ofReal L := (ENNReal.ofReal_toReal hfinite).symm
  have hb : ENNReal.ofReal (L / 2) ≤ μ S := by
    rw [hL]
    exact ENNReal.ofReal_le_ofReal (by dsimp [L]; linarith)
  obtain ⟨x, hx, hxb, hmax₀⟩ := exists_deepest_descendants μ hS hfinite hr hb
  have hmax (p : X) (hp : p ∈ S) (hd : dist r x < dist r p) :
      μ (descendants S r p) < ENNReal.ofReal (L / 2) :=
    lt_of_not_ge (fun hh => hd.not_ge (hmax₀ p hp hh))
  refine ⟨x, hx, fun y hy => ?_⟩
  by_cases hxy : x ∈ segment r y
  · by_cases hyx : y = x
    · subst y
      have hempty : treeDirection S x x = ∅ := by
        ext z
        simp [treeDirection, gromovProduct_self_left]
      rw [hempty, measure_empty]
      exact bot_le
    exact measure_treeDirection_le_of_deepest h μ hconv hx hy hyx hxy
      (fun p hp hdeep => hmax p hp hdeep)
  · rw [direction_eq_root_direction h hxy]
    have hD : μ (descendants S r x) ≠ ∞ :=
      ((measure_mono descendants_subset).trans_lt hfinite.lt_top).ne
    have hT : μ (treeDirection S x r) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt hfinite.lt_top).ne
    have hsum := congrArg ENNReal.toReal (measure_descendants_add_direction μ hS.isClosed (r := r)
      (x := x))
    rw [ENNReal.toReal_add hD hT, hL, ENNReal.toReal_ofReal hpos.le] at hsum
    have hb' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hD).mpr hxb
    rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ L / 2)] at hb'
    apply (ENNReal.toReal_le_toReal hT ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ L / 2)]
    dsimp [L] at hsum hb' ⊢
    linarith

/-- Every open direction at a length centroid of a positive finite metric tree
contains at most half of its total length. -/
theorem exists_length_centroid_span [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {n : ℕ} (x : Fin n → X)
    (hpos : 0 < (RealTree.lengthMeasure X (span x)).toReal) :
    ∃ v ∈ span x, ∀ y ∈ span x, (RealTree.lengthMeasure X (treeDirection (span x) v y)).toReal ≤
      (RealTree.lengthMeasure X (span x)).toReal / 2 := by
  let μ := RealTree.lengthMeasure X
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hconv (a : X) (ha : a ∈ span x) (b : X) (hb : b ∈ span x) :
      segment a b ⊆ span x := RealTree.segment_subset_span h.1 hseg x ha hb
  have hcompact : IsCompact (span x) := RealTree.isCompact_span h.1 hseg x
  have hfinite : μ (span x) ≠ ∞ := by
    cases n with
    | zero =>
        obtain ⟨z, hz⟩ := show (span x).Nonempty from by
          by_contra hn
          rw [not_nonempty_iff_eq_empty.mp hn, measure_empty] at hpos
          simp at hpos
        obtain ⟨i, _, _⟩ := mem_iUnion₂.mp hz
        exact Fin.elim0 i
    | succ n =>
        rw [length_span h]
        exact ENNReal.ofReal_ne_top
  have hne : (span x).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, measure_empty] at hpos
    simp at hpos
  obtain ⟨v, hv, hbound⟩ := exists_measure_centroid h μ hcompact hconv hne hfinite hpos
  refine ⟨v, hv, fun y hy => ?_⟩
  have hdir : μ (treeDirection (span x) v y) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hfinite.lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound y hy)
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (μ (span x)).toReal / 2)] at hreal
  exact hreal

/-- A ball of radius at most `r` centred outside a demand's open direction
cannot cover that demand after the central radius-`r` ball has missed it. -/
theorem not_cover_survivor_of_notMem_direction (h4 : RealTree.FourPoint X)
    {v a q c : X} (hq : q ∈ openTreeDirection v a) (hc : c ∉ openTreeDirection v a)
    {r ρ : ℝ} (hρ : ρ ≤ r) (hr : r < dist v q) : ρ < dist c q := by
  have hcq : c ∉ openTreeDirection v q := by
    intro hcq
    apply hc
    rwa [treeDirection_eq_of_mem h4 hq]
  have hg : gromovProduct v q c = 0 := by
    apply le_antisymm _ (gromovProduct_nonneg ..)
    exact not_lt.mp hcq
  have hseg : v ∈ segment q c := RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr hg
  have hdist := mem_segment_iff.mp hseg
  rw [dist_comm q c, dist_comm q v] at hdist
  have hnonneg : 0 ≤ dist v c := dist_nonneg
  linarith

/-- Consequently, every old ball that covers a surviving demand has its centre
in that demand's open direction. -/
theorem mem_direction_of_cover_survivor (h4 : RealTree.FourPoint X)
    {v a q c : X} (hq : q ∈ openTreeDirection v a) {r ρ : ℝ}
    (hρ : ρ ≤ r) (hr : r < dist v q) (hcover : dist c q ≤ ρ) :
    c ∈ openTreeDirection v a := by
  by_contra hc
  exact (not_lt_of_ge hcover) (not_cover_survivor_of_notMem_direction h4 hq hc hρ hr)

/-- A closed child cut from a finite span is again a finite span with the same
number of generators. -/
theorem exists_span_closed_child [CompactSpace X] (h : TreeMetric X) {n : ℕ}
    (x : Fin n → X) {v a : X} (hv : v ∈ span x) (ha : a ≠ v) :
    ∃ z : Fin n → X, span x ∩ insert v (openTreeDirection v a) = span z := by
  let T := span x ∩ insert v (openTreeDirection v a)
  have hseg (p q : X) := ((treeMetric_iff X).mp h p q).1
  have hclosed : IsClosed (insert v (openTreeDirection v a)) := by
    rw [← closure_treeDirection h ha]
    exact isClosed_closure
  have hcompact : IsCompact T := (RealTree.isCompact_span h.1 hseg x).inter_right hclosed
  have hne : T.Nonempty := ⟨v, hv, mem_insert v _⟩
  have hconv : ∀ p ∈ T, ∀ q ∈ T, segment p q ⊆ T := by
    intro p hp q hq z hz
    exact ⟨RealTree.segment_subset_span h.1 hseg x hp.1 hq.1 hz,
      segment_subset_closedTreeDirection h.1 hp.2 hq.2 hz⟩
  exact exists_span_eq_of_compact_convex_subset_span h hcompact hne hconv x inter_subset_left

private theorem lengthMeasure_singleton_lengthSplit [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) (x : X) :
    RealTree.lengthMeasure X {x} = 0 := by
  have he : segment x x = {x} := by
    ext y
    simp only [mem_segment_iff, mem_singleton_iff, dist_self]
    constructor
    · intro hy
      exact dist_eq_zero.mp (by linarith [dist_comm x y])
    · rintro rfl
      simp
  rw [← he, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x x).1,
    dist_self, ENNReal.ofReal_zero]

omit [MetricSpace X] in
private theorem measure_insert_null_point_lengthSplit [MeasurableSpace X] (μ : Measure X) {v : X}
    (hv : μ {v} = 0) (A : Set X) : μ (insert v A) = μ A := by
  apply le_antisymm ?_ (measure_mono (subset_insert _ _))
  rw [← singleton_union]
  exact (measure_union_le _ _).trans_eq (by rw [hv, zero_add])

/-- At a length centroid, every closed child, including the centroid itself,
has at most half the length of the parent finite tree. -/
theorem exists_closed_child_length_centroid_span [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) {n : ℕ} (x : Fin n → X)
    (hpos : 0 < (RealTree.lengthMeasure X (span x)).toReal) :
    ∃ v ∈ span x, ∀ y ∈ span x,
      (RealTree.lengthMeasure X
        (span x ∩ insert v (openTreeDirection v y))).toReal ≤
          (RealTree.lengthMeasure X (span x)).toReal / 2 := by
  let μ := RealTree.lengthMeasure X
  obtain ⟨v, hv, hbound⟩ := exists_length_centroid_span h x hpos
  refine ⟨v, hv, fun y hy => ?_⟩
  have hchild : span x ∩ insert v (openTreeDirection v y) =
      insert v (treeDirection (span x) v y) := by
    ext z
    constructor
    · rintro ⟨hzS, hz | hzD⟩
      · exact Or.inl hz
      · exact Or.inr ⟨hzS, hzD⟩
    · rintro (hz | ⟨hzS, hzD⟩)
      · subst z
        exact ⟨hv, Or.inl rfl⟩
      · exact ⟨hzS, Or.inr hzD⟩
  calc
    (μ (span x ∩ insert v (openTreeDirection v y))).toReal =
        (μ (treeDirection (span x) v y)).toReal := by
      rw [hchild, measure_insert_null_point_lengthSplit μ (lengthMeasure_singleton_lengthSplit h v)]
    _ ≤ (μ (span x)).toReal / 2 := hbound y hy

/-- The finite set of open directions containing demands missed by the central
ball. Duplicated directions are identified by the finite image construction. -/
noncomputable def survivingDirectionLabels {D : Type*} [Fintype D]
    (v : X) (r : ℝ) (q : D → X) : Finset (Set X) :=
  Finset.univ.image fun d : {d : D // r < dist v (q d)} => openTreeDirection v (q d.1)

@[simp] theorem mem_survivingDirectionLabels {D : Type*} [Fintype D]
    {v : X} {r : ℝ} {q : D → X} {E : Set X} :
    E ∈ survivingDirectionLabels v r q ↔
      ∃ d : D, r < dist v (q d) ∧ E = openTreeDirection v (q d) := by
  classical
  simp only [survivingDirectionLabels, Finset.mem_image, Finset.mem_univ, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, rfl⟩

/-- Each old ball can be assigned to at most one surviving direction. A ball is
unused precisely when it covers no demand missed by the central ball. -/
theorem exists_direction_allocation {D B : Type*} [Fintype D] [Fintype B]
    (h4 : RealTree.FourPoint X) (v : X) (q : D → X) (c : B → X) (ρ : B → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hρ : ∀ b, ρ b ≤ r) :
    ∃ alloc : B → Option (Set X),
      (∀ b E, alloc b = some E → E ∈ survivingDirectionLabels v r q) ∧
      (∀ b E, alloc b = some E → c b ∈ E) ∧
      (∀ b, (∃ d, r < dist v (q d) ∧ dist (c b) (q d) ≤ ρ b) ↔
        ∃ E, alloc b = some E) := by
  classical
  let good (b : B) : Prop := ∃ d, r < dist v (q d) ∧ dist (c b) (q d) ≤ ρ b
  let chosen (b : B) (hb : good b) : D := Classical.choose hb
  let alloc (b : B) : Option (Set X) :=
    if hb : good b then some (openTreeDirection v (q (chosen b hb))) else none
  have hspec {b : B} {E : Set X} (hbE : alloc b = some E) :
      ∃ hb : good b, E = openTreeDirection v (q (chosen b hb)) := by
    by_cases hb : good b
    · simp [alloc, hb] at hbE
      exact ⟨hb, hbE.symm⟩
    · simp [alloc, hb] at hbE
  refine ⟨alloc, ?_, ?_, ?_⟩
  · intro b E hbE
    obtain ⟨hb, rfl⟩ := hspec hbE
    have hd := Classical.choose_spec hb
    exact mem_survivingDirectionLabels.mpr ⟨chosen b hb, hd.1, rfl⟩
  · intro b E hbE
    obtain ⟨hb, rfl⟩ := hspec hbE
    have hd := Classical.choose_spec hb
    have hqv : q (chosen b hb) ≠ v := by
      intro heq
      rw [heq, dist_self] at hd
      linarith
    exact mem_direction_of_cover_survivor h4 (mem_own_treeDirection hqv)
      (hρ b) hd.1 hd.2
  · intro b
    constructor
    · intro hb
      have hb' : good b := hb
      exact ⟨openTreeDirection v (q (chosen b hb')), by simp [alloc, hb']⟩
    · rintro ⟨E, hbE⟩
      obtain ⟨hb, _⟩ := hspec hbE
      exact hb

/-- The geometric halving step: choose a length centroid, allocate every useful
old ball to one surviving direction, and retain the half-length bound for all
closed children. -/
theorem exists_geometric_halving_allocation [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {D B : Type*} [Fintype D] [Fintype B]
    (h : TreeMetric X) {n : ℕ} (x : Fin n → X)
    (hpos : 0 < (RealTree.lengthMeasure X (span x)).toReal)
    (q : D → X) (c : B → X) (ρ : B → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ b, ρ b ≤ r) :
    ∃ v, v ∈ span x ∧ ∃ alloc : B → Option (Set X),
      (∀ y ∈ span x, (RealTree.lengthMeasure X
        (span x ∩ insert v (openTreeDirection v y))).toReal ≤
          (RealTree.lengthMeasure X (span x)).toReal / 2) ∧
      (∀ b E, alloc b = some E → E ∈ survivingDirectionLabels v r q) ∧
      (∀ b E, alloc b = some E → c b ∈ E) ∧
      (∀ b, (∃ d, r < dist v (q d) ∧ dist (c b) (q d) ≤ ρ b) ↔
        ∃ E, alloc b = some E) := by
  obtain ⟨v, hv, hlength⟩ := exists_closed_child_length_centroid_span h x hpos
  obtain ⟨alloc, hlabels, hcentres, hused⟩ :=
    exists_direction_allocation h.1 v q c ρ hr hρ
  exact ⟨v, hv, alloc, hlength, hlabels, hcentres, hused⟩

omit [MetricSpace X] in
/-- Allocation to disjoint children does not increase any tail of balls: this
is the counting form for an arbitrary predicate selecting a tail. -/
theorem direction_allocation_tail_le {B : Type*} [Fintype B]
    (alloc : B → Option (Set X)) (P : B → Prop) (E : Set X) [DecidablePred P] :
    (Finset.univ.filter fun b => alloc b = some E ∧ P b).card ≤
      (Finset.univ.filter P).card := by
  classical
  apply Finset.card_le_card
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact hb.2

/-- Every surviving direction gives a closed child which is a finite span with
no more generators than the parent. -/
theorem exists_span_of_mem_survivingDirectionLabels [CompactSpace X]
    (h : TreeMetric X) {n : ℕ} (x : Fin n → X) {D : Type*} [Fintype D]
    {v : X} (hv : v ∈ span x) {r : ℝ} (hr : 0 ≤ r) {q : D → X}
    {E : Set X} (hE : E ∈ survivingDirectionLabels v r q) :
    ∃ z : Fin n → X, span x ∩ insert v E = span z := by
  obtain ⟨d, hd, rfl⟩ := mem_survivingDirectionLabels.mp hE
  have hdv : q d ≠ v := by
    intro heq
    rw [heq, dist_self] at hd
    linarith
  exact exists_span_closed_child h x hv hdv

/-- After placing the central ball, every old ball covering a demand either is
irrelevant because the demand is central, or has both its centre and that demand
in the demand's closed child. -/
theorem central_or_same_direction_cover (h4 : RealTree.FourPoint X)
    {v q c : X} {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ ≤ r)
    (hcover : dist c q ≤ ρ) :
    dist v q ≤ r ∨
      q ∈ insert v (openTreeDirection v q) ∧ c ∈ insert v (openTreeDirection v q) := by
  by_cases hd : r < dist v q
  · have hqv : q ≠ v := by
      intro heq
      subst q
      simp only [dist_self] at hd
      linarith
    exact Or.inr ⟨Or.inr (mem_own_treeDirection hqv),
      Or.inr (mem_direction_of_cover_survivor h4 (mem_own_treeDirection hqv) hρ hd hcover)⟩
  · exact Or.inl (le_of_not_gt hd)

end Burning

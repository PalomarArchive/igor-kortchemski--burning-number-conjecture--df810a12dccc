/-
The finite arc-and-graft geometry used in Appendix B.2.  Endpoint cells are
closed complements of the inward direction.  Their length lower bound is the
length-core inequality, and the unit-price estimate bounds their mass by
length.
-/
module

public import Burning.Explicit.NearArcMass
public import Burning.Explicit.CoreDirectionMass
public import Burning.Geometry.CutCounts
public import Burning.Geometry.ShallowGrafts
public import Burning.RigidityMass

@[expose] public section

namespace Burning.CoreArcGeometry

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X ι : Type*} [MetricSpace X]

private theorem root_mem_segment_of_not_mem_direction [CompactSpace X]
    (h : TreeMetric X) {v w x z : X} (hvw : w ≠ v)
    (hz : z ∈ openTreeDirection v w) (hx : x ∉ openTreeDirection v w) :
    v ∈ segment z x := by
  have hcomp : openTreeDirection v w = connectedComponentIn ({v} : Set X)ᶜ w :=
    treeDirection_eq_connectedComponentIn h hvw
  have hzcomp : z ∈ connectedComponentIn ({v} : Set X)ᶜ w := hcomp ▸ hz
  by_contra hv
  have hsub : segment z x ⊆ ({v} : Set X)ᶜ := by
    intro q hq
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hqv
    exact hv (hqv ▸ hq)
  have hxcomp :=
    (isPreconnected_segment h z x).subset_connectedComponentIn
      (RealTree.left_mem_segment z x) hsub (RealTree.right_mem_segment z x)
  rw [← connectedComponentIn_eq hzcomp] at hxcomp
  exact hx (hcomp.symm ▸ hxcomp)

/-- The closed complement of an open direction in a segment-closed set is again
segment-closed. -/
theorem segment_closed_compl_treeDirection [CompactSpace X]
    (h : TreeMetric X) {S : Set X}
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {v w : X} :
    ∀ x ∈ S \ treeDirection S v w, ∀ y ∈ S \ treeDirection S v w,
      segment x y ⊆ S \ treeDirection S v w := by
  by_cases hvw : w = v
  · subst w
    have hempty : treeDirection S v v = ∅ := by
      ext z
      simp [treeDirection, gromovProduct_self_left]
    rw [hempty, sdiff_empty]
    exact hSconv
  intro x hx y hy z hz
  refine ⟨hSconv x hx.1 y hy.1 hz, ?_⟩
  intro hzdir
  have hzopen : z ∈ openTreeDirection v w := hzdir.2
  have hxopen : x ∉ openTreeDirection v w := fun h ↦ hx.2 ⟨hx.1, h⟩
  have hyopen : y ∉ openTreeDirection v w := fun h ↦ hy.2 ⟨hy.1, h⟩
  have hvx := root_mem_segment_of_not_mem_direction h hvw hzopen hxopen
  have hvy := root_mem_segment_of_not_mem_direction h hvw hzopen hyopen
  have hxyz := mem_segment_iff.mp hz
  have hvx' := mem_segment_iff.mp hvx
  have hvy' := mem_segment_iff.mp hvy
  have hzv : z = v := by
    apply dist_eq_zero.mp
    linarith [dist_nonneg (x := z) (y := v), dist_triangle x v y,
      dist_comm x z, dist_comm y z, dist_comm v x]
  exact root_notMem_treeDirection v w (hzv ▸ hzopen)

/-- Compactness of an endpoint-removal cell. -/
theorem isCompact_compl_treeDirection [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} (hS : IsCompact S) (v w : X) :
    IsCompact (S \ treeDirection S v w) := by
  have heq : S \ treeDirection S v w = S \ openTreeDirection v w := by
    ext x
    simp only [mem_sdiff, treeDirection, openTreeDirection, mem_inter_iff,
      mem_ofPred_eq]
    tauto
  rw [heq]
  exact hS.diff (isOpen_treeDirection v w)

/-- Deleting the inward direction at a length-core point leaves a compact
subtree of length at least two. -/
theorem compl_treeDirection_length_ge_two [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} (hS : IsCompact S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    {v w : X} (hv : v ∈ lengthCore S L) (hw : w ∈ S) :
    2 ≤ (RealTree.lengthMeasure X (S \ treeDirection S v w)).toReal := by
  let μ := RealTree.lengthMeasure X
  let U := treeDirection S v w
  let D := S \ U
  have hUS : U ⊆ S := inter_subset_left
  have hDS : D ⊆ S := sdiff_subset
  have hfin : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hUfin : μ U ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hUS)
  have hDfin : μ D ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hDS)
  have hDcompact : IsCompact D := isCompact_compl_treeDirection hS v w
  have hunion : U ∪ D = S := union_sdiff_cancel hUS
  have hadd := congrArg ENNReal.toReal
    (measure_union (μ := μ) (disjoint_sdiff_right : Disjoint U D)
      hDcompact.isClosed.measurableSet)
  rw [hunion, ENNReal.toReal_add hUfin hDfin, hL,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hadd
  have hUle : (μ U).toReal ≤ L - 2 := by
    have hle := (ENNReal.toReal_le_toReal hUfin ENNReal.ofReal_ne_top).mpr (hv.2 w hw)
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2)] at hle
  change 2 ≤ (μ D).toReal
  linarith

/-- The two geometric and metric properties needed when an endpoint cell is
removed in Appendix B.2. -/
theorem endpointCell_spec [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : IsCompact S)
    (h : TreeMetric X) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    {v w : X} (hv : v ∈ lengthCore S L) (hw : w ∈ S) :
    IsCompact (S \ treeDirection S v w) ∧
      (∀ a ∈ S \ treeDirection S v w, ∀ b ∈ S \ treeDirection S v w,
        segment a b ⊆ S \ treeDirection S v w) ∧
      2 ≤ (RealTree.lengthMeasure X (S \ treeDirection S v w)).toReal :=
  ⟨isCompact_compl_treeDirection hS v w,
    segment_closed_compl_treeDirection h hSconv,
    compl_treeDirection_length_ge_two hS hL h2 hv hw⟩

/-- Almost saturation bounds the mass of an endpoint cell by its length. -/
theorem endpointCell_mass_le_length [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) (σ : Measure X) {S : Set X} (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hbound : CompactSubtreeMassBound S σ) {v w : X}
    (hv : v ∈ lengthCore S L) (hw : w ∈ S) :
    (σ (S \ treeDirection S v w)).toReal ≤
      (RealTree.lengthMeasure X (S \ treeDirection S v w)).toReal :=
  hbound _ sdiff_subset (isCompact_compl_treeDirection hS v w)
    (segment_closed_compl_treeDirection h hSconv)
    (compl_treeDirection_length_ge_two hS hL h2 hv hw)


/-- A finite family of compact grafts attached to an arc.  Projection fibres
make the base atoms explicit: they belong to the arc or to the endpoint cell,
never to an open branch. -/
structure FiniteArcGraftData [MeasurableSpace X] [BorelSpace X]
    (S arc : Set X) (ι : Type*) [Fintype ι] where
  base : ι → X
  graft : ι → Set X
  projection : X → X
  arc_measurable : MeasurableSet arc
  height : ι → ℝ
  ell : ι → ℝ
  base_mem_arc : ∀ i, base i ∈ arc
  base_mem_graft : ∀ i, base i ∈ graft i
  graft_subset : ∀ i, graft i ⊆ S
  graft_compact : ∀ i, IsCompact (graft i)
  graft_segment_closed : ∀ i, ∀ x ∈ graft i, ∀ y ∈ graft i, segment x y ⊆ graft i
  graft_axis : ∀ i, arc ∩ graft i = {base i}
  graft_pairwise : ∀ i j, i ≠ j → Disjoint (graft i) (graft j)
  projection_eq_self : ∀ x ∈ arc, projection x = x
  projection_graft : ∀ i, ∀ x ∈ graft i, projection x = base i
  height_nonneg : ∀ i, 0 ≤ height i
  height_bound : ∀ i, ∀ x ∈ graft i, dist x (base i) ≤ height i
  ell_eq : ∀ i, ell i = (RealTree.lengthMeasure X (graft i)).toReal
  graft_length_finite : ∀ i, RealTree.lengthMeasure X (graft i) ≠ ∞
  height_le_ell : ∀ i, height i ≤ ell i
  cover : S = arc ∪ ⋃ i, graft i
  total_length : (RealTree.lengthMeasure X S).toReal =
    (RealTree.lengthMeasure X arc).toReal + ∑ i, ell i

variable [MeasurableSpace X] [BorelSpace X]

/-- Every compact segment-closed subset of a finite span has a finite graft
decomposition relative to any segment joining two of its points.  Unlike the
diameter model, no diameter or shallowness hypothesis is needed. -/
theorem exists_finiteArcGraftData [CompactSpace X] (h : TreeMetric X)
    {S : Set X} (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hfin : RealTree.lengthMeasure X S ≠ ∞)
    {n : ℕ} (sample : Fin n → X) (hSsub : S ⊆ span sample)
    {v w : X} (hv : v ∈ S) (hw : w ∈ S) :
    ∃ feet : Finset X, Nonempty (FiniteArcGraftData S (segment v w) ↥feet) := by
  classical
  obtain ⟨x, hx⟩ := exists_span_eq_of_compact_convex_subset_span h hS
    ⟨v, hv⟩ hSconv sample hSsub
  let D := segment v w
  have hD : IsCompact D := (RealTree.isClosed_segment _ _).isCompact
  have hDne : D.Nonempty := ⟨v, RealTree.left_mem_segment _ _⟩
  have hDconv : ∀ a ∈ D, ∀ b ∈ D, segment a b ⊆ D :=
    fun _ ha _ hb ↦ segment_closed_under_segments h.1 ha hb
  have hDS : D ⊆ S := hSconv v hv w hw
  let p := treeProjection h hD hDne hDconv
  have hp (z : X) : p z ∈ D := treeProjection_mem h hD hDne hDconv z
  have hpfix {z : X} (hz : z ∈ D) : p z = z :=
    treeProjection_eq_self h hD hDne hDconv hz
  have hpcont : Continuous p := (lipschitz_treeProjection h hD hDne hDconv).continuous
  let feet := Finset.univ.image (fun i ↦ p (x i))
  have hfeet (i : ↥feet) : (i : X) ∈ D := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    rw [← hj]
    exact hp (x j)
  let f (i : ↥feet) := S ∩ p ⁻¹' ({(i : X)} : Set X)
  have f_attach (i : ↥feet) : (i : X) ∈ f i := ⟨hDS (hfeet i), hpfix (hfeet i)⟩
  have f_compact (i : ↥feet) : IsCompact (f i) :=
    hS.inter_right (isClosed_singleton.preimage hpcont)
  have f_pairwise (i j : ↥feet) (hij : i ≠ j) : Disjoint (f i) (f j) := by
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact hij (Subtype.ext ((mem_singleton_iff.mp hzi.2).symm.trans
      (mem_singleton_iff.mp hzj.2)))
  have f_axis (i : ↥feet) : D ∩ f i = {i.val} := by
    ext z
    constructor
    · rintro ⟨hzD, _, hz⟩
      change p z = (i : X) at hz
      rwa [hpfix hzD] at hz
    · intro hz
      rw [mem_singleton_iff.mp hz]
      exact ⟨hfeet i, f_attach i⟩
  have f_convex (i : ↥feet) : ∀ z ∈ f i, ∀ y ∈ f i, segment z y ⊆ f i := by
    have leg {z : X} (hz : z ∈ f i) : segment z i ⊆ f i := by
      intro q hq
      have hzi : p z = (i : X) := hz.2
      have hq' : q ∈ segment z (p z) := hzi.symm ▸ hq
      have he : p q = p z := treeProjection_eq_along_projecting_segment h hD hDne hDconv hq'
      exact ⟨hSconv z hz.1 i (f_attach i).1 hq, he.trans hzi⟩
    intro z hz y hy q hq
    rcases segment_subset_union_segments h.1 z y (i : X) hq with hq | hq
    · exact leg hz hq
    · exact leg hy (segment_comm (i : X) y ▸ hq)
  have htotal : S = D ∪ ⋃ i, f i := by
    ext z
    constructor
    · intro hz
      by_cases hzD : z ∈ D
      · exact Or.inl hzD
      · have hzspan : z ∈ span x := hx ▸ hz
        obtain ⟨i, j, hzseg⟩ := mem_iUnion₂.mp hzspan
        have hgate := projection_eq_one_endpoint_of_mem_segment h hD hDne hDconv hzseg hzD
        have hzfoot : p z ∈ feet := by
          rcases hgate with hh | hh
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hh⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨p z, hzfoot⟩, hz, rfl⟩)
    · rintro (hz | hz)
      · exact hDS hz
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact hi.1
  let ell (i : ↥feet) := (RealTree.lengthMeasure X (f i)).toReal
  have hf_fin (i : ↥feet) : RealTree.lengthMeasure X (f i) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hAttain (i : ↥feet) : ∃ t ∈ f i, IsMaxOn (dist (i : X)) (f i) t :=
    (f_compact i).exists_isMaxOn ⟨i, f_attach i⟩
      ((continuous_const (y := (i : X))).dist continuous_id).continuousOn
  choose tip htip hmax using hAttain
  let height (i : ↥feet) := dist (i : X) (tip i)
  have hheight (i : ↥feet) {z : X} (hz : z ∈ f i) : dist z (i : X) ≤ height i := by
    rw [dist_comm z (i : X)]
    exact hmax i hz
  have hheight_ell (i : ↥feet) : height i ≤ ell i := by
    have hsub : segment (i : X) (tip i) ⊆ f i := f_convex i _ (f_attach i) _ (htip i)
    have hle := ENNReal.toReal_mono (hf_fin i)
      (measure_mono (μ := RealTree.lengthMeasure X) hsub)
    rwa [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) i (tip i)).1,
      ENNReal.toReal_ofReal dist_nonneg] at hle
  have hlength : (RealTree.lengthMeasure X S).toReal =
      (RealTree.lengthMeasure X D).toReal + ∑ i, ell i := by
    let P (j : Option ↥feet) := j.elim D f
    have hP (j : Option ↥feet) : MeasurableSet (P j) := by
      rcases j with _ | j
      · exact RealTree.measurableSet_segment _ _
      · exact (f_compact j).isClosed.measurableSet
    have hpair (i j : Option ↥feet) (hij : i ≠ j) : (P i ∩ P j).Finite := by
      rcases i with _ | i <;> rcases j with _ | j
      · exact (hij rfl).elim
      · change (D ∩ f j).Finite
        rw [f_axis]
        exact finite_singleton _
      · change (f i ∩ D).Finite
        rw [inter_comm, f_axis]
        exact finite_singleton _
      · change (f i ∩ f j).Finite
        rw [Set.disjoint_iff_inter_eq_empty.mp (f_pairwise i j
          (fun he ↦ hij (congrArg some he)))]
        exact finite_empty
    have hcover : (⋃ j : Option ↥feet, P j) = S := by
      rw [htotal]
      ext z
      constructor
      · intro hz
        obtain ⟨j, hz⟩ := mem_iUnion.mp hz
        rcases j with _ | j
        · exact Or.inl hz
        · exact Or.inr (mem_iUnion.mpr ⟨j, hz⟩)
      · rintro (hz | hz)
        · exact mem_iUnion.mpr ⟨none, hz⟩
        · obtain ⟨j, hz⟩ := mem_iUnion.mp hz
          exact mem_iUnion.mpr ⟨some j, hz⟩
    have hPfin (j : Option ↥feet) : RealTree.lengthMeasure X (P j) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (measure_mono (hcover ▸ subset_iUnion P j))
    have hsum := congrArg ENNReal.toReal (lengthMeasure_iUnion_sum_of_finite_inter P hP hpair)
    rw [hcover, ENNReal.toReal_sum (fun j _ ↦ hPfin j), Fintype.sum_option] at hsum
    exact hsum
  refine ⟨feet, ⟨{
    base := fun i ↦ i
    graft := f
    projection := p
    arc_measurable := RealTree.measurableSet_segment _ _
    height := height
    ell := ell
    base_mem_arc := hfeet
    base_mem_graft := f_attach
    graft_subset := fun _ ↦ inter_subset_left
    graft_compact := f_compact
    graft_segment_closed := f_convex
    graft_axis := f_axis
    graft_pairwise := f_pairwise
    projection_eq_self := fun _ hz ↦ hpfix hz
    projection_graft := fun _ _ hz ↦ hz.2
    height_nonneg := fun _ ↦ dist_nonneg
    height_bound := fun i _ hz ↦ hheight i hz
    ell_eq := fun _ ↦ rfl
    graft_length_finite := hf_fin
    height_le_ell := hheight_ell
    cover := htotal
    total_length := hlength }⟩⟩


namespace FiniteArcGraftData

variable [Fintype ι] {S arc : Set X} (d : FiniteArcGraftData S arc ι)

/-- A graft with its base atom removed. -/
def openBranch (i : ι) : Set X := d.graft i \ {d.base i}

theorem measurable_openBranch (i : ι) : MeasurableSet (d.openBranch i) :=
  (d.graft_compact i).isClosed.measurableSet.diff (measurableSet_singleton _)

theorem openBranch_subset (i : ι) : d.openBranch i ⊆ S :=
  sdiff_subset.trans (d.graft_subset i)

theorem openBranch_pairwise {i j : ι} (hij : i ≠ j) :
    Disjoint (d.openBranch i) (d.openBranch j) :=
  (d.graft_pairwise i j hij).mono sdiff_subset sdiff_subset

theorem disjoint_arc_openBranch (i : ι) : Disjoint arc (d.openBranch i) := by
  apply Set.disjoint_left.mpr
  intro x hxarc hx
  have hxbase : x ∈ ({d.base i} : Set X) := by
    rw [← d.graft_axis i]
    exact ⟨hxarc, hx.1⟩
  exact hx.2 hxbase

/-- Removing the base does not change skeletal length. -/
theorem length_openBranch [CompactSpace X] (h : TreeMetric X) (i : ι) :
    RealTree.lengthMeasure X (d.openBranch i) = RealTree.lengthMeasure X (d.graft i) := by
  exact measure_sdiff_null (skeletal_length_singleton h (d.base i))

theorem toReal_length_openBranch [CompactSpace X] (h : TreeMetric X) (i : ι) :
    (RealTree.lengthMeasure X (d.openBranch i)).toReal = d.ell i := by
  rw [d.length_openBranch h, ← d.ell_eq i]

theorem near_openBranch {z : ℝ} {i : ι} (hi : ¬z < d.height i)
    {x : X} (hx : x ∈ d.openBranch i) :
    ∃ a ∈ arc, dist x a ≤ z := by
  refine ⟨d.base i, d.base_mem_arc i, ?_⟩
  exact (d.height_bound i x hx.1).trans (le_of_not_gt hi)

theorem projection_openBranch (i : ι) :
    d.projection '' d.openBranch i ⊆ arc := by
  rintro _ ⟨x, hx, rfl⟩
  rw [d.projection_graft i x hx.1]
  exact d.base_mem_arc i

theorem projection_arc : d.projection '' arc ⊆ arc := by
  rintro _ ⟨x, hx, rfl⟩
  rwa [d.projection_eq_self x hx]

end FiniteArcGraftData


/-- Assemble Appendix B.2's near-arc theorem from a finite graft model.  All
geometric side conditions are discharged by the projection fibres and their
base-atom decomposition; only mass and aggregate length estimates remain. -/
theorem exists_measurable_near_arc_of_finite_grafts
    (σ : Measure X) [IsFiniteMeasure σ] [Fintype ι]
    {S arc : Set X} (d : FiniteArcGraftData S arc ι) (s : Finset ι)
    {u L δ : ℝ} (hL : 0 ≤ L) (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hu : 0 ≤ u)
    (hlength : ∑ i ∈ s, d.ell i ≤ L)
    (hinitial : u + (∑ i ∈ s, d.ell i) - δ ≤
      (σ (arc ∪ ⋃ i ∈ s, d.openBranch i)).toReal)
    (hmass : ∀ i ∈ s, (σ (d.openBranch i)).toReal ≤ d.ell i + δ)
    (hshort_mass : (σ (arc ∪ ⋃ i ∈ s.filter (fun i ↦ ¬(1 / 2 : ℝ) < d.ell i),
      d.openBranch i)).toReal ≤ 151 / 100) :
    ∃ T : Set X, MeasurableSet T ∧ arc ⊆ T ∧
      T ⊆ ⋃ a ∈ arc, closedBall a NearArcMass.radius ∧
      d.projection '' T ⊆ arc ∧ u - NearArcMass.radius ≤ (σ T).toReal := by
  exact NearArcMass.exists_measurable_near_arc_explicit σ s d.openBranch arc
    d.projection arc d.ell d.height hL hLmax hδ hδmax hu
    (fun i hi ↦ (d.ell_eq i ▸ ENNReal.toReal_nonneg))
    (fun i _ ↦ d.height_le_ell i) hlength
    d.arc_measurable (fun i _ ↦ d.measurable_openBranch i)
    (fun _ hi _ hj hij ↦ d.openBranch_pairwise hij) (fun i _ ↦ d.disjoint_arc_openBranch i)
    hinitial hmass hshort_mass (fun i _ hi _ hx ↦ d.near_openBranch hi hx)
    d.projection_arc (fun i _ ↦ d.projection_openBranch i)

end Burning.CoreArcGeometry

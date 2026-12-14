module

public import Burning.Explicit.CoreArcInterior
public import Burning.Explicit.PriceSlack

public section

namespace Burning.CoreArcGeometry.FiniteArcGraftData

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] {S : Set X} {v w : X}

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem add_toReal_of_disjoint {μ : Measure X} {A B : Set X}
    (hAB : Disjoint A B) (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    (μ (A ∪ B)).toReal = (μ A).toReal + (μ B).toReal := by
  rw [measure_union hAB hB, ENNReal.toReal_add hAfin hBfin]

/-- The two endpoint cells and the intervening region partition the whole
subtree. This decomposition counts each endpoint atom in its own cell. -/
theorem endpoint_interior_toReal_decomposition (h : TreeMetric X)
    (hS : IsCompact S) (hvw : v ≠ w) (μ : Measure X) (hfin : μ S ≠ ∞) :
    (μ S).toReal =
      (μ (S \ treeDirection S v w)).toReal +
      (μ (S \ treeDirection S w v)).toReal +
      (μ (treeDirection S v w ∩ treeDirection S w v)).toReal := by
  let A := S \ treeDirection S v w
  let B := S \ treeDirection S w v
  let U := A ∪ B
  have hAS : A ⊆ S := sdiff_subset
  have hBS : B ⊆ S := sdiff_subset
  have hUS : U ⊆ S := union_subset hAS hBS
  have hBm : MeasurableSet B := (isCompact_compl_treeDirection hS w v).isClosed.measurableSet
  have hUm : MeasurableSet U :=
    (isCompact_compl_treeDirection hS v w).isClosed.measurableSet.union hBm
  have hf {C : Set X} (hCS : C ⊆ S) : μ C ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono hCS)
  rw [interior_eq_sdiff_endpointCells]
  change (μ S).toReal = (μ A).toReal + (μ B).toReal + (μ (S \ U)).toReal
  calc
    (μ S).toReal = (μ (U ∪ (S \ U))).toReal := by rw [union_sdiff_cancel hUS]
    _ = (μ U).toReal + (μ (S \ U)).toReal :=
      add_toReal_of_disjoint disjoint_sdiff_right (hS.isClosed.measurableSet.diff hUm)
        (hf hUS) (hf sdiff_subset)
    _ = _ := by
      rw [show (μ U).toReal = _ from
        add_toReal_of_disjoint (disjoint_endpointCells h hvw) hBm (hf hAS) (hf hBS)]



variable (d : FiniteArcGraftData S (segment v w) ι)

/-- The skeletal length of the interior region is the length of the arc
plus the sum of the lengths of its open grafts. -/
theorem interior_length_decomposition (h : TreeMetric X)
    (hfin : RealTree.lengthMeasure X S ≠ ∞) :
    (RealTree.lengthMeasure X (treeDirection S v w ∩ treeDirection S w v)).toReal =
      dist v w + ∑ i ∈ d.interiorIndices, d.ell i := by
  classical
  let μ := RealTree.lengthMeasure X
  let A := openArc v w
  let s := d.interiorIndices
  let B := ⋃ i ∈ s, d.openBranch i
  have hAS : A ⊆ S := by
    intro x hx
    rw [d.cover]
    exact Or.inl (mem_openArc.mp hx).1
  have hBS : B ⊆ S := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
    exact d.openBranch_subset i hi
  have hf {C : Set X} (hCS : C ⊆ S) : μ C ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono hCS)
  have hAB : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hxB => ?_
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hxB
    exact disjoint_left.mp (d.disjoint_arc_openBranch i) (mem_openArc.mp hx).1 hi
  have hBm : MeasurableSet B := s.measurableSet_biUnion (fun i _ => d.measurable_openBranch i)
  have hB : (μ B).toReal = ∑ i ∈ s, d.ell i := by
    have hdis : Set.PairwiseDisjoint (s : Set ι) d.openBranch :=
      fun _ _ _ _ hij => d.openBranch_pairwise hij
    change (μ (⋃ i ∈ s, d.openBranch i)).toReal = _
    rw [measure_biUnion_finset hdis (fun i _ => d.measurable_openBranch i),
      ENNReal.toReal_sum (fun i _ => hf (d.openBranch_subset i))]
    exact Finset.sum_congr rfl fun i _ => d.toReal_length_openBranch h i
  have hA : (μ A).toReal = dist v w := by
    have ht : μ ({v, w} : Set X) = 0 :=
      measure_union_null (skeletal_length_singleton h v) (skeletal_length_singleton h w)
    have he : A = segment v w \ ({v, w} : Set X) := by
      ext x
      change x ∈ openArc v w ↔ x ∈ segment v w \ ({v, w} : Set X)
      simp [mem_openArc, not_or]
    rw [he, measure_sdiff_null ht,
      RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) v w).1,
      ENNReal.toReal_ofReal dist_nonneg]
  rw [d.interior_decomposition h]
  change (μ (A ∪ B)).toReal = dist v w + ∑ i ∈ s, d.ell i
  rw [add_toReal_of_disjoint hAB hBm (hf hAS) (hf hBS), hA, hB]

/-- Deleting the two endpoint cells preserves the length-minus-defect lower
bound on mass in the intervening region. -/
theorem interior_mass_lower (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    (hS : IsCompact S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hv : v ∈ lengthCore S L) (hw : w ∈ lengthCore S L) (hvw : v ≠ w) :
    dist v w + (∑ i ∈ d.interiorIndices, d.ell i) - δ ≤
      (σ (treeDirection S v w ∩ treeDirection S w v)).toReal := by
  let μ := RealTree.lengthMeasure X
  have hfin : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hlen := endpoint_interior_toReal_decomposition h hS hvw μ hfin
  have hM := endpoint_interior_toReal_decomposition h hS hvw σ (measure_ne_top σ S)
  have hA := endpointCell_mass_le_length h σ hS hSconv hL h2 hbound hv hw.1
  have hB := endpointCell_mass_le_length h σ hS hSconv hL h2 hbound hw hv.1
  have hI := d.interior_length_decomposition h hfin
  rw [hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hlen
  linarith only [hlen, hM, hA, hB, hI, hmass]

omit [CompactSpace X] in
/-- The open arc and its grafts of length at most one half fit in the
midpoint ball with radius `(1 + hArc) / 2`. -/
theorem short_grafts_subset_midpoint_ball (h : TreeMetric X)
    {hArc : ℝ} (hu : dist v w ≤ hArc) :
    ∃ c ∈ segment v w, (openArc v w ∪ ⋃ i ∈ d.interiorIndices.filter
      (fun i => ¬(1 / 2 : ℝ) < d.ell i), d.openBranch i) ⊆ closedBall c ((1 + hArc) / 2) := by
  classical
  obtain ⟨c, hvc, hcw⟩ := h.2 v w
  have hc : c ∈ segment v w := mem_segment_iff.mpr (by linarith)
  have hclose {x : X} (hx : x ∈ segment v w) : dist x c ≤ dist v w / 2 := by
    have hxsum := mem_segment_iff.mp hx
    have hfour := h.1 v w x c
    rw [dist_comm w c, hvc, hcw] at hfour
    rcases le_max_iff.mp hfour with hfour | hfour <;>
      linarith only [hfour, hxsum, dist_comm w x, dist_nonneg (x := v) (y := x),
        dist_nonneg (x := x) (y := w)]
  refine ⟨c, hc, fun x hx => mem_closedBall.mpr ?_⟩
  rcases hx with hx | hx
  · have := hclose (mem_openArc.mp hx).1
    linarith
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  have hheight : dist x (d.base i) ≤ (1 / 2 : ℝ) :=
    ((d.height_bound i x hx.1).trans (d.height_le_ell i)).trans
      (le_of_not_gt (Finset.mem_filter.mp hi).2)
  linarith only [dist_triangle x (d.base i) c, hheight, hclose (d.base_mem_arc i), hu]


/-- The total length of the interior grafts is bounded by the ambient
skeletal length. -/
theorem interior_graft_length_le (h : TreeMetric X) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L) :
    ∑ i ∈ d.interiorIndices, d.ell i ≤ L := by
  have hfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hle := measure_mono (μ := RealTree.lengthMeasure X)
    (inter_subset_left.trans inter_subset_left :
      treeDirection S v w ∩ treeDirection S w v ⊆ S)
  have hreal := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top hfin hle) hfin).mpr hle
  rw [d.interior_length_decomposition h hfin, hL,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hreal
  linarith [dist_nonneg (x := v) (y := w)]

/-- At the source's small arc scales, the open arc together with all grafts
of length at most one half has mass at most `151 / 100`. -/
theorem short_graft_mass_le (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hδ : 0 < δ)
    (hδmax : δ ≤ 10 ^ (-35 : ℤ))
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (hv : v ∈ S) (hw : w ∈ S) (hu : 0 < dist v w) (husmall : dist v w ≤ 1 / 100) :
    (σ (openArc v w ∪ ⋃ i ∈ d.interiorIndices.filter
      (fun i ↦ ¬(1 / 2 : ℝ) < d.ell i), d.openBranch i)).toReal ≤ 151 / 100 := by
  let r := (1 + dist v w) / 2
  have hr : r ∈ Ioo (0 : ℝ) 1 := by
    dsimp [r]
    constructor <;> linarith
  have hrL : 2 * r ≤ L := by dsimp [r]; linarith
  have hfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := ⟨v, hv⟩
  have hquad0 := mass_bound_subtree_of_finiteAtomic h hS ⟨v, hv⟩ hSconv σ hprice hInt
    (finiteAtomicEstimate (treeMetric_subtype h hSconv)) hfin hr.1 hr.2.le (by
      rwa [hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)])
  rw [hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hquad0
  have hLpos : 0 < L := by linarith
  have hmul := mul_le_mul_of_nonneg_right hmass (sq_nonneg r)
  have hquad : (1 - δ / L) * r ^ 2 ≤ PriceCalculus.primitive M r := by
    rw [show 1 - δ / L = (L - δ) / L by field_simp]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hLpos).mpr
    nlinarith only [hquad0, hmul]
  have hM := PriceSlack.price_le_one_add hmono hr hLpos hδ.le hbudget hquad
  have hden : 0 < L * (1 - r) := mul_pos hLpos (sub_pos.mpr hr.2)
  have herror : δ / (L * (1 - r)) ≤ 1 / 1000 := by
    apply (div_le_iff₀ hden).mpr
    dsimp [r]
    norm_num at hδmax ⊢
    nlinarith only [hδmax, h2, husmall]
  obtain ⟨c, hc, hsub⟩ := d.short_grafts_subset_midpoint_ball h (hArc := dist v w) le_rfl
  have hcS : c ∈ S := hSconv v hv w hw hc
  change (σ (openArc v w ∪ ⋃ i ∈ d.interiorIndices.filter
    (fun i ↦ ¬(1 / 2 : ℝ) < d.ell i), d.openBranch i)).toReal ≤ _
  calc
    _ ≤ (σ (closedBall c r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hsub)
    _ ≤ M r := hprice c hcS r hr
    _ ≤ 1 + r + δ / (L * (1 - r)) := hM
    _ ≤ 151 / 100 := by dsimp [r] at *; linarith


/-- Saturation and the compact-subtree bound give a length-minus-defect
lower bound for every direction at a length-core point. -/
theorem direction_mass_lower {p a : X} (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] (hS : IsCompact S)
    (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hp : p ∈ lengthCore S L) (ha : a ∈ S) :
    (RealTree.lengthMeasure X (treeDirection S p a)).toReal - δ ≤
      (σ (treeDirection S p a)).toReal := by
  let μ := RealTree.lengthMeasure X
  let D := treeDirection S p a
  let C := S \ D
  have hDS : D ⊆ S := inter_subset_left
  have hCS : C ⊆ S := sdiff_subset
  have hfin : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hμD : μ D ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hDS)
  have hμC : μ C ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hCS)
  have hCm : MeasurableSet C := (isCompact_compl_treeDirection hS p a).isClosed.measurableSet
  have hμadd := congrArg ENNReal.toReal
    (measure_union (μ := μ) (disjoint_sdiff_right : Disjoint D C) hCm)
  have hσadd := congrArg ENNReal.toReal
    (measure_union (μ := σ) (disjoint_sdiff_right : Disjoint D C) hCm)
  rw [union_sdiff_cancel hDS, ENNReal.toReal_add hμD hμC, hL,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hμadd
  rw [union_sdiff_cancel hDS,
    ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _)] at hσadd
  have hCbound : (σ C).toReal ≤ (μ C).toReal :=
    endpointCell_mass_le_length h σ hS hSconv hL h2 hbound hp ha
  change (μ D).toReal - δ ≤ (σ D).toReal
  linarith

/-- Every open graft based in the interior of the core arc has mass at most
its length plus the saturation defect. -/
theorem openBranch_mass_le (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    (hS : IsCompact S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hv : v ∈ lengthCore S L) (hw : w ∈ lengthCore S L) (hvw : v ≠ w)
    (i : ι) (hi : i ∈ d.interiorIndices) :
    (σ (d.openBranch i)).toReal ≤ d.ell i + δ := by
  have _hvw : v ≠ w := hvw
  let μ := RealTree.lengthMeasure X
  let p := d.base i
  let D := treeDirection S p v
  let K := D ∪ d.graft i
  have hpv : p ≠ v := (d.mem_interiorIndices.mp hi).1
  have hvp : v ≠ p := hpv.symm
  have hpS : p ∈ S := d.graft_subset i (d.base_mem_graft i)
  have hp : p ∈ lengthCore S L :=
    segment_subset_lengthCore h hS hSconv hL h2 hv hv hw (d.base_mem_arc i)
  have hgraft_not_direction {x : X} (hx : x ∈ d.graft i) :
      x ∉ openTreeDirection p v := by
    have hproj : arcProjection h v w x = p := by
      rw [← d.projection_eq_arcProjection h (d.graft_subset i hx)]
      exact d.projection_graft i x hx
    have hdist := arcProjection_dist h (x := x) (RealTree.left_mem_segment v w)
    rw [hproj] at hdist
    intro hxdir
    change 0 < gromovProduct p v x at hxdir
    rw [gromovProduct_eq] at hxdir
    linarith [dist_comm x p, dist_comm x v, dist_comm p v]
  have hdisjoint : Disjoint D (d.graft i) := by
    refine disjoint_left.mpr fun x hxD hxgraft => ?_
    exact hgraft_not_direction hxgraft hxD.2
  have hbase_between {x y : X} (hx : x ∈ openTreeDirection p v)
      (hy : y ∈ d.graft i) : p ∈ segment x y := by
    have hcomp : openTreeDirection p v = connectedComponentIn ({p} : Set X)ᶜ v :=
      treeDirection_eq_connectedComponentIn h hvp
    have hxcomp : x ∈ connectedComponentIn ({p} : Set X)ᶜ v := hcomp ▸ hx
    by_contra hpnot
    have hsub : segment x y ⊆ ({p} : Set X)ᶜ := by
      intro q hq
      simp only [mem_compl_iff, mem_singleton_iff]
      intro hqp
      exact hpnot (hqp ▸ hq)
    have hycomp := (isPreconnected_segment h x y).subset_connectedComponentIn
      (RealTree.left_mem_segment x y) hsub (RealTree.right_mem_segment x y)
    rw [← connectedComponentIn_eq hxcomp] at hycomp
    exact hgraft_not_direction hy (hcomp.symm ▸ hycomp)
  have hKS : K ⊆ S := union_subset inter_subset_left (d.graft_subset i)
  have hKcompact : IsCompact K := by
    have hclosedDirection : IsCompact (S ∩ insert p (openTreeDirection p v)) := by
      rw [← closure_treeDirection h hvp]
      exact hS.inter_right isClosed_closure
    have heq : K = (S ∩ insert p (openTreeDirection p v)) ∪ d.graft i := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inl ⟨hx.1, Or.inr hx.2⟩
        · by_cases hxp : x = p
          · exact Or.inl ⟨hxp ▸ hpS, Or.inl hxp⟩
          · exact Or.inr hx
      · rintro (⟨hxS, hxD⟩ | hx)
        · rcases hxD with rfl | hxD
          · exact Or.inr (d.base_mem_graft i)
          · exact Or.inl ⟨hxS, hxD⟩
        · exact Or.inr hx
    rw [heq]
    exact hclosedDirection.union (d.graft_compact i)
  have hKconv : ∀ x ∈ K, ∀ y ∈ K, segment x y ⊆ K := by
    have hcross {x y : X} (hx : x ∈ D) (hy : y ∈ d.graft i) :
        segment x y ⊆ K := by
      intro z hz
      have hpseg := hbase_between hx.2 hy
      rw [segment_eq_union_of_mem h.1 hpseg] at hz
      rcases hz with hz | hz
      · have hzS := hSconv x hx.1 p hpS hz
        have hzclosed := segment_subset_closedTreeDirection h.1
          (Or.inr hx.2) (Or.inl rfl) hz
        rcases hzclosed with hzp | hzdir
        · exact Or.inr (hzp ▸ d.base_mem_graft i)
        · exact Or.inl ⟨hzS, hzdir⟩
      · exact Or.inr (d.graft_segment_closed i p (d.base_mem_graft i) y hy hz)
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact fun z hz => Or.inl ⟨hSconv x hx.1 y hy.1 hz,
        segment_subset_treeDirection h.1 hx.2 hy.2 hz⟩
    · exact hcross hx hy
    · intro z hz
      rw [RealTree.segment_comm] at hz
      exact hcross hy hx hz
    · exact fun z hz => Or.inr (d.graft_segment_closed i x hx y hy hz)
  have hμfin : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hμDfin : μ D ≠ ∞ :=
    ne_top_of_le_ne_top hμfin (measure_mono inter_subset_left)
  have hμKfin : μ K ≠ ∞ := ne_top_of_le_ne_top hμfin (measure_mono hKS)
  have hμK : (μ K).toReal = (μ D).toReal + d.ell i := by
    change (μ (D ∪ d.graft i)).toReal = (μ D).toReal + d.ell i
    rw [add_toReal_of_disjoint hdisjoint (d.graft_compact i).isClosed.measurableSet
      hμDfin (d.graft_length_finite i), ← d.ell_eq i]
  have hKlength : 2 ≤ (μ K).toReal := by
    let E := S \ treeDirection S v p
    have hES : E ⊆ insert v K := by
      intro z hz
      by_cases hzv : z = v
      · exact mem_insert_iff.mpr (Or.inl hzv)
      · apply mem_insert_of_mem v
        apply Or.inl
        refine ⟨hz.1, ?_⟩
        have hzdir : z ∉ openTreeDirection v p := fun hzd => hz.2 ⟨hz.1, hzd⟩
        have hproj : arcProjection h v p z = v :=
          (arcProjection_eq_left_iff h v p z).mpr hzdir
        have hdist := arcProjection_dist h (x := z) (RealTree.right_mem_segment v p)
        rw [hproj] at hdist
        change 0 < gromovProduct p v z
        rw [gromovProduct_eq]
        have hpvpos : 0 < dist p v := dist_pos.mpr hpv
        linarith [dist_comm z p, dist_comm z v, dist_comm p v]
    have hElength : 2 ≤ (μ E).toReal :=
      compl_treeDirection_length_ge_two hS hL h2 hv hpS
    have hμinsert : μ (insert v K) = μ K := by
      apply le_antisymm ?_ (measure_mono (subset_insert _ _))
      rw [← singleton_union]
      exact (measure_union_le _ _).trans_eq
        (by rw [skeletal_length_singleton h v, zero_add])
    have hle := ENNReal.toReal_mono (by rwa [hμinsert]) (measure_mono hES)
    rw [hμinsert] at hle
    exact hElength.trans hle
  have hKbound : (σ K).toReal ≤ (μ K).toReal :=
    hbound K hKS hKcompact hKconv hKlength
  have hDmass : (μ D).toReal - δ ≤ (σ D).toReal :=
    direction_mass_lower h σ hS hSconv hL h2 hmass hbound hp hv.1
  have hBsub : D ∪ d.openBranch i ⊆ K :=
    union_subset subset_union_left (fun _ hx => Or.inr hx.1)
  have hBdisjoint : Disjoint D (d.openBranch i) :=
    hdisjoint.mono Subset.rfl sdiff_subset
  have hσadd := congrArg ENNReal.toReal
    (measure_union (μ := σ) hBdisjoint (d.measurable_openBranch i))
  rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _)] at hσadd
  have hσle := ENNReal.toReal_mono (measure_ne_top σ K) (measure_mono hBsub)
  rw [hμK] at hKbound
  linarith

/-- Near-arc assembly at the actual geometric data, with the remaining
open-graft mass estimate isolated as the sole non-price hypothesis. -/
theorem exists_measurable_near_openArc_of_price (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hv : v ∈ lengthCore S L) (hw : w ∈ lengthCore S L) (hvw : v ≠ w)
    (hLmax : L ≤ 4 * 10 ^ 15) (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ))
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (husmall : dist v w ≤ 1 / 100)
    (hgraft : ∀ i ∈ d.interiorIndices, (σ (d.openBranch i)).toReal ≤ d.ell i + δ) :
    ∃ T : Set X, MeasurableSet T ∧ openArc v w ⊆ T ∧
      T ⊆ ⋃ a ∈ openArc v w, closedBall a NearArcMass.radius ∧
      d.projection '' T ⊆ openArc v w ∧
      dist v w - NearArcMass.radius ≤ (σ T).toReal := by
  have hL0 : 0 ≤ L := by linarith
  have hu : 0 < dist v w := dist_pos.mpr hvw
  have hinitial := d.interior_mass_lower h σ hS hSconv hL h2 hmass hbound hv hw hvw
  have hlength := d.interior_graft_length_le h hL h2
  have hshort := d.short_graft_mass_le h σ hS hSconv hL h2 hmass hδ hδmax
    hmono hbudget hprice hv.1 hw.1 hu husmall
  exact d.exists_measurable_near_openArc h σ hL0 hLmax hδ hδmax hu.le hlength
    hinitial hgraft hshort

/-- Near-arc assembly with the open-graft mass estimate proved from the
compact-subtree mass bound. -/
theorem exists_measurable_near_openArc_of_core (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hv : v ∈ lengthCore S L) (hw : w ∈ lengthCore S L) (hvw : v ≠ w)
    (hLmax : L ≤ 4 * 10 ^ 15) (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ))
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (husmall : dist v w ≤ 1 / 100) :
    ∃ T : Set X, MeasurableSet T ∧ openArc v w ⊆ T ∧
      T ⊆ ⋃ a ∈ openArc v w, closedBall a NearArcMass.radius ∧
      d.projection '' T ⊆ openArc v w ∧
      dist v w - NearArcMass.radius ≤ (σ T).toReal := by
  exact d.exists_measurable_near_openArc_of_price h σ hS hSconv hL h2 hmass hbound
    hv hw hvw hLmax hδ hδmax hmono hbudget hprice husmall
    (fun i hi => d.openBranch_mass_le h σ hS hSconv hL h2 hmass hbound hv hw hvw i hi)

end Burning.CoreArcGeometry.FiniteArcGraftData

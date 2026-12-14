module

public import Burning.FiniteGeometry

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment openSegment mem_segment_iff mem_openSegment_iff)

variable {X : Type*} [MetricSpace X]

/-- A finite span partitioned into vertices and the interiors of its nondegenerate edges. -/
structure FiniteTreeEdges (S : Set X) where
  vertices : Finset X
  edges : Finset (X × X)
  endpoints : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices
  nondegenerate : ∀ e ∈ edges, e.1 ≠ e.2
  vertex_not_inside : ∀ e ∈ edges, ∀ v ∈ vertices, v ∉ openSegment e.1 e.2
  pairwise : (↑edges : Set (X × X)).PairwiseDisjoint (fun e ↦ openSegment e.1 e.2)
  cover : S = (↑vertices : Set X) ∪ ⋃ e ∈ edges, openSegment e.1 e.2

namespace FiniteTreeEdges

theorem vertex_mem {S : Set X} (d : FiniteTreeEdges S) {p : X} (hp : p ∈ d.vertices) :
    p ∈ S := by
  rw [d.cover]
  exact Or.inl hp

theorem inside_mem {S : Set X} (d : FiniteTreeEdges S) {e : X × X} (he : e ∈ d.edges)
    {q : X} (hq : q ∈ openSegment e.1 e.2) : q ∈ S := by
  rw [d.cover]
  exact Or.inr (mem_iUnion_of_mem e (mem_iUnion_of_mem he hq))

theorem exists_edge_of_not_vertex {S : Set X} (d : FiniteTreeEdges S) {p : X}
    (hp : p ∈ S) (hv : p ∉ d.vertices) : ∃ e ∈ d.edges, p ∈ openSegment e.1 e.2 := by
  rw [d.cover] at hp
  rcases hp with hp | hp
  · exact (hv hp).elim
  · obtain ⟨e, h⟩ := mem_iUnion.mp hp
    obtain ⟨he, hp⟩ := mem_iUnion.mp h
    exact ⟨e, he, hp⟩

theorem edge_mem {S : Set X} (d : FiniteTreeEdges S) {e : X × X} (he : e ∈ d.edges)
    {q : X} (hq : q ∈ segment e.1 e.2) : q ∈ S := by
  by_cases h₁ : q = e.1
  · rw [h₁]
    exact d.vertex_mem (d.endpoints e he).1
  by_cases h₂ : q = e.2
  · rw [h₂]
    exact d.vertex_mem (d.endpoints e he).2
  exact d.inside_mem he (mem_openSegment_iff.mpr ⟨hq, h₁, h₂⟩)

/-- Distinct closed edge segments can meet only at a common endpoint. -/
theorem inter_subset_common_endpoints {S : Set X} (d : FiniteTreeEdges S)
    {e f : X × X} (he : e ∈ d.edges) (hf : f ∈ d.edges) (hef : e ≠ f) :
    segment e.1 e.2 ∩ segment f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
  classical
  intro q hq
  have hend (e : X × X) (he : e ∈ d.edges) (hq : q ∈ segment e.1 e.2)
      (hv : q ∈ d.vertices) : q ∈ ({e.1, e.2} : Set X) := by
    by_contra heq
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at heq
    exact d.vertex_not_inside e he q hv (mem_openSegment_iff.mpr ⟨hq, heq.1, heq.2⟩)
  have hv : q ∈ d.vertices := by
    by_contra hv
    have hinside (e : X × X) (he : e ∈ d.edges) (hq : q ∈ segment e.1 e.2) :
        q ∈ openSegment e.1 e.2 := by
      refine mem_openSegment_iff.mpr ⟨hq, ?_, ?_⟩
      · rintro rfl
        exact hv (d.endpoints e he).1
      · rintro rfl
        exact hv (d.endpoints e he).2
    exact Set.disjoint_left.mp (d.pairwise he hf hef)
      (hinside e he hq.1) (hinside f hf hq.2)
  exact ⟨hend e he hq.1 hv, hend f hf hq.2 hv⟩

/-- The skeletal length is the sum of edge lengths in any such partition. -/
theorem lengthMeasure_eq_sum [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (d : FiniteTreeEdges S) (h4 : RealTree.FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, RealTree.IsSegment a b γ) :
    RealTree.lengthMeasure X S = ENNReal.ofReal (∑ e ∈ d.edges, dist e.1 e.2) := by
  let μ := RealTree.lengthMeasure X
  let U := ⋃ e ∈ d.edges, openSegment e.1 e.2
  let : NullSingletonClass (μH[1] : Measure X) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff X zero_lt_one
  have hv₀ : (μH[1] : Measure X) (↑d.vertices) = 0 :=
    d.vertices.countable_toSet.measure_zero _
  have hv : μ (↑d.vertices) = 0 := le_antisymm
    ((Measure.measure_mono_left (μ := μ) Measure.restrict_le_self _).trans_eq hv₀) bot_le
  have hsub : U ⊆ S := by
    intro q hq
    rw [d.cover]
    exact Or.inr hq
  have hdiff : S \ U ⊆ (↑d.vertices : Set X) := by
    intro q hq
    have hqS := hq.1
    rw [d.cover] at hqS
    exact hqS.resolve_right hq.2
  change μ S = _
  rw [← measure_eq_measure_of_null_sdiff hsub (measure_mono_null hdiff hv)]
  have hsum : μ U = ∑ e ∈ d.edges, μ (openSegment e.1 e.2) :=
    measure_biUnion_finset d.pairwise (fun e _ ↦ RealTree.measurableSet_openSegment _ _)
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
  exact Finset.sum_congr rfl fun e _ ↦ RealTree.lengthMeasure_openSegment h4 (hseg e.1 e.2)

private theorem left_open_subset {a b p : X} (hp : p ∈ openSegment a b) :
    openSegment a p ⊆ openSegment a b := by
  simp only [mem_openSegment_iff, mem_segment_iff] at hp
  intro q hq
  simp only [mem_openSegment_iff, mem_segment_iff] at hq ⊢
  refine ⟨?_, hq.2.1, ?_⟩
  · linarith [dist_triangle q p b, dist_triangle a q b]
  · intro hqb
    subst q
    linarith [dist_comm p b, dist_pos.mpr hp.2.2, dist_comm a b]

private theorem right_open_subset {a b p : X} (hp : p ∈ openSegment a b) :
    openSegment p b ⊆ openSegment a b := by
  rw [RealTree.openSegment_symm p b, RealTree.openSegment_symm a b]
  exact left_open_subset (by rwa [RealTree.openSegment_symm b a])

private theorem split_open {a b p : X} (h4 : RealTree.FourPoint X)
    (hp : p ∈ openSegment a b) :
    openSegment a b = insert p (openSegment a p ∪ openSegment p b) := by
  ext q
  constructor
  · intro hq
    by_cases hqp : q = p
    · exact Or.inl hqp
    · refine Or.inr ?_
      obtain ⟨hq, hqa, hqb⟩ := mem_openSegment_iff.mp hq
      rw [segment_eq_union_of_mem h4 (mem_openSegment_iff.mp hp).1] at hq
      rcases hq with hq | hq
      · exact Or.inl (mem_openSegment_iff.mpr ⟨hq, hqa, hqp⟩)
      · exact Or.inr (mem_openSegment_iff.mpr ⟨hq, hqp, hqb⟩)
  · rintro (rfl | hq | hq)
    · exact hp
    · exact left_open_subset hp hq
    · exact right_open_subset hp hq

private theorem split_open_disjoint {a b p : X} (hp : p ∈ segment a b) :
    Disjoint (openSegment a p) (openSegment p b) := by
  rw [Set.disjoint_left]
  intro q hq hr
  have hqp : q ≠ p := (mem_openSegment_iff.mp hq).2.2
  have hleft := mem_segment_iff.mp (mem_openSegment_iff.mp hq).1
  have hright := mem_segment_iff.mp (mem_openSegment_iff.mp hr).1
  have h := mem_segment_iff.mp hp
  linarith [dist_triangle a q b, dist_pos.mpr hqp, dist_comm p q]

/-- Subdivide the edge containing `p`, or keep the partition if `p` is already a vertex. -/
theorem insert_vertex {S : Set X} (d : FiniteTreeEdges S) (h4 : RealTree.FourPoint X)
    {p : X} (hp : p ∈ S) :
    ∃ d' : FiniteTreeEdges S, (↑d'.vertices : Set X) = insert p (↑d.vertices) := by
  classical
  by_cases hv : p ∈ d.vertices
  · exact ⟨d, (Set.insert_eq_of_mem hv).symm⟩
  obtain ⟨e, he, hpe⟩ := d.exists_edge_of_not_vertex hp hv
  let f : X × X := (e.1, p)
  let g : X × X := (p, e.2)
  let F := d.edges.erase e
  have hf : openSegment f.1 f.2 ⊆ openSegment e.1 e.2 := left_open_subset hpe
  have hg : openSegment g.1 g.2 ⊆ openSegment e.1 e.2 := right_open_subset hpe
  have hefg := split_open h4 hpe
  change openSegment e.1 e.2 = insert p (openSegment f.1 f.2 ∪ openSegment g.1 g.2) at hefg
  have ndegf : f.1 ≠ f.2 := (mem_openSegment_iff.mp hpe).2.1.symm
  have ndegg : g.1 ≠ g.2 := (mem_openSegment_iff.mp hpe).2.2
  have hkeep {u : X × X} (hu : u ∈ F) : u ∈ d.edges := Finset.mem_of_mem_erase hu
  have hdifferent {u : X × X} (hu : u ∈ F) : e ≠ u :=
    (Finset.ne_of_mem_erase hu).symm
  have hdisjoint {u : X × X} (hu : u ∈ F) :
      Disjoint (openSegment e.1 e.2) (openSegment u.1 u.2) :=
    d.pairwise he (hkeep hu) (hdifferent hu)
  refine ⟨⟨insert p d.vertices, insert f (insert g F), ?_, ?_, ?_, ?_, ?_⟩, Finset.coe_insert _ _⟩
  · intro u hu
    simp only [Finset.mem_insert] at hu ⊢
    rcases hu with rfl | rfl | hu
    · exact ⟨Or.inr (d.endpoints e he).1, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (d.endpoints e he).2⟩
    · exact ⟨Or.inr (d.endpoints u (hkeep hu)).1, Or.inr (d.endpoints u (hkeep hu)).2⟩
  · intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hu
    · exact ndegf
    · exact ndegg
    · exact d.nondegenerate _ (hkeep hu)
  · intro u hu v hvm hq
    simp only [Finset.mem_insert] at hu hvm
    rcases hu with rfl | rfl | hu <;> rcases hvm with rfl | hvm
    · exact (mem_openSegment_iff.mp hq).2.2 rfl
    · exact d.vertex_not_inside e he v hvm (hf hq)
    · exact (mem_openSegment_iff.mp hq).2.1 rfl
    · exact d.vertex_not_inside e he v hvm (hg hq)
    · exact Set.disjoint_left.mp (hdisjoint hu) hpe hq
    · exact d.vertex_not_inside u (hkeep hu) v hvm hq
  · rw [Finset.coe_insert, Finset.coe_insert]
    have hF : (↑F : Set (X × X)).PairwiseDisjoint (fun e ↦ openSegment e.1 e.2) := by
      intro u hu v hv huv
      exact d.pairwise (hkeep hu) (hkeep hv) huv
    apply (hF.insert (fun u hu _ ↦ (hdisjoint hu).mono_left hg)).insert
    intro u hu _
    rcases hu with rfl | hu
    · exact split_open_disjoint (mem_openSegment_iff.mp hpe).1
    · exact (hdisjoint hu).mono_left hf
  · ext q
    rw (occs := .pos [1]) [d.cover]
    simp only [mem_union, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_iUnion]
    constructor
    · rintro (hvq | ⟨u, hu, hq⟩)
      · exact Or.inl (Or.inr hvq)
      · by_cases h : u = e
        · subst u
          rw [hefg] at hq
          rcases hq with hq | hq | hq
          · exact Or.inl (Or.inl hq)
          · exact Or.inr ⟨f, by simp, hq⟩
          · exact Or.inr ⟨g, by simp, hq⟩
        · exact Or.inr ⟨u, by simp [F, h, hu], hq⟩
    · rintro ((rfl | hvq) | ⟨u, hu, hq⟩)
      · exact Or.inr ⟨e, he, hpe⟩
      · exact Or.inl hvq
      · simp only [Finset.mem_insert] at hu
        rcases hu with rfl | rfl | hu
        · exact Or.inr ⟨e, he, hf hq⟩
        · exact Or.inr ⟨e, he, hg hq⟩
        · exact Or.inr ⟨u, hkeep hu, hq⟩

/-- Adjoin a segment meeting the current subtree just at one of its vertices. -/
theorem attach {S : Set X} (d : FiniteTreeEdges S) {p z : X} (hp : p ∈ d.vertices)
    (hmeet : S ∩ segment p z = {p}) :
    ∃ d' : FiniteTreeEdges (S ∪ segment p z), (↑d'.vertices : Set X) = insert z (↑d.vertices) := by
  classical
  by_cases hpz : p = z
  · subst z
    have hu : S ∪ segment p p = S := by
      refine union_eq_left.mpr fun q hq ↦ ?_
      have heq : q = p := by
        rw [mem_segment_iff, dist_self] at hq
        exact dist_eq_zero.mp (le_antisymm
          (by linarith [dist_nonneg (x := p) (y := q)]) dist_nonneg)
      rw [heq]
      exact d.vertex_mem hp
    rw [hu]
    exact ⟨d, (Set.insert_eq_of_mem hp).symm⟩
  let e : X × X := (p,z)
  have hz : z ∉ S := by
    intro h
    have hzmem : z ∈ S ∩ segment p z := ⟨h, RealTree.right_mem_segment p z⟩
    rw [hmeet, mem_singleton_iff] at hzmem
    exact hpz hzmem.symm
  have hsep {q : X} (hq : q ∈ openSegment p z) : q ∉ S := by
    intro h
    obtain ⟨hq, hqp, _⟩ := mem_openSegment_iff.mp hq
    have hqmem : q ∈ S ∩ segment p z := ⟨h, hq⟩
    rw [hmeet, mem_singleton_iff] at hqmem
    exact hqp hqmem
  refine ⟨⟨insert z d.vertices, insert e d.edges, ?_, ?_, ?_, ?_, ?_⟩, Finset.coe_insert _ _⟩
  · intro u hu
    simp only [Finset.mem_insert] at hu ⊢
    rcases hu with rfl | hu
    · exact ⟨Or.inr hp, Or.inl rfl⟩
    · exact ⟨Or.inr (d.endpoints u hu).1, Or.inr (d.endpoints u hu).2⟩
  · intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact hpz
    · exact d.nondegenerate u hu
  · intro u hu v hv hq
    simp only [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (mem_openSegment_iff.mp hq).2.2 rfl
    · exact hsep hq (d.vertex_mem hv)
    · exact hz (d.inside_mem hu hq)
    · exact d.vertex_not_inside u hu v hv hq
  · rw [Finset.coe_insert]
    apply d.pairwise.insert
    intro u hu _
    exact Set.disjoint_left.mpr (fun _ hq hr ↦ hsep hq (d.inside_mem hu hr))
  · ext q
    simp only [mem_union, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_iUnion]
    constructor
    · rintro (hq | hq)
      · rw [d.cover] at hq
        rcases hq with hq | hq
        · exact Or.inl (Or.inr hq)
        · obtain ⟨u, hq⟩ := mem_iUnion.mp hq
          obtain ⟨hu, hq⟩ := mem_iUnion.mp hq
          exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, hq⟩
      · by_cases hqz : q = z
        · exact Or.inl (Or.inl hqz)
        · by_cases hqp : q = p
          · exact Or.inl (Or.inr (hqp.symm ▸ hp))
          · exact Or.inr ⟨e, Finset.mem_insert_self _ _, mem_openSegment_iff.mpr ⟨hq,hqp,hqz⟩⟩
    · rintro ((hqz | hq) | ⟨u, hu, hq⟩)
      · rw [hqz]
        exact Or.inr (RealTree.right_mem_segment p z)
      · exact Or.inl (d.vertex_mem hq)
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Or.inr (mem_openSegment_iff.mp hq).1
        · exact Or.inl (d.inside_mem hu hq)

end FiniteTreeEdges

variable [CompactSpace X]

/-- A nonempty finite span is a finite union of nondegenerate edges and vertices.
The sample points are vertices, including samples inside a previously formed edge. -/
theorem span_finiteTreeEdges (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) :
    ∃ d : FiniteTreeEdges (span x), ∀ i, x i ∈ d.vertices := by
  classical
  induction n with
  | zero =>
    have hspan : span x = {x 0} := by
      ext q
      constructor
      · intro hq
        change q ∈ RealTree.span x at hq
        simp only [RealTree.span, mem_iUnion] at hq
        obtain ⟨i, j, hq⟩ := hq
        rw [Fin.eq_zero i, Fin.eq_zero j, mem_segment_iff, dist_self] at hq
        exact mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm
          (by linarith [dist_nonneg (x := x 0) (y := q)]) dist_nonneg))
      · intro hq
        rw [mem_singleton_iff.mp hq]
        exact RealTree.sample_mem_span x 0
    rw [hspan]
    refine ⟨⟨{x 0}, ∅, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    intro i
    simp [Fin.eq_zero i]
  | succ n ih =>
    let z := x (Fin.last (n + 1))
    let g := fun a b ↦ ((treeMetric_iff X).mp h a b).1
    let p := RealTree.spanProjection h.1 g (Fin.init x) z
    have hp : p ∈ span (Fin.init x) := RealTree.spanProjection_mem h.1 g _ _
    have hsplit : span x = span (Fin.init x) ∪ segment p z ∧
        span (Fin.init x) ∩ segment p z = {p} := span_eq_union_last_segment h x
    obtain ⟨d, hd⟩ := ih (Fin.init x)
    obtain ⟨d', hd'⟩ := d.insert_vertex h.1 hp
    have hpv : p ∈ d'.vertices := by
      change p ∈ (↑d'.vertices : Set X)
      rw [hd']
      exact Set.mem_insert _ _
    obtain ⟨d'', hd''⟩ := d'.attach hpv hsplit.2
    rw [hsplit.1]
    refine ⟨d'', fun i ↦ ?_⟩
    change x i ∈ (↑d''.vertices : Set X)
    rw [hd'', hd']
    rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hd i))
    · exact Set.mem_insert _ _

/-- The length of a span equals the sum of its edge lengths, independently of subdivision. -/
theorem spanLength_eq_sum_of_edges (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    (d : FiniteTreeEdges (span x)) :
    spanLength x = ∑ e ∈ d.edges, dist e.1 e.2 := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hL : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ ↦ infDist_nonneg
  have hsum : 0 ≤ ∑ e ∈ d.edges, dist e.1 e.2 := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have he := (length_span h x).symm.trans
    (d.lengthMeasure_eq_sum h.1 (fun a b ↦ ((treeMetric_iff X).mp h a b).1))
  simpa only [ENNReal.toReal_ofReal hL, ENNReal.toReal_ofReal hsum] using
    congrArg ENNReal.toReal he

end Burning

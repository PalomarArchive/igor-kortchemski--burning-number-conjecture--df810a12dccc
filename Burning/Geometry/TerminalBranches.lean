module

public import Burning.Geometry.BranchCounts
public import Burning.RigidityMass
public import Burning.Descendants

public section

namespace Burning

open Set Metric MeasureTheory Filter BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal Topology

variable {X ι : Type*} [MetricSpace X]

/-- The finite span of a family indexed by a finite type. -/
@[expose] noncomputable def indexedTreeSpan [Fintype ι] (mark : ι → X) : Set X :=
  span (mark ∘ (Fintype.equivFin ι).symm)

/-- Membership in the finite span is witnessed by two marked endpoints. -/
theorem mem_indexedTreeSpan_iff [Fintype ι] (mark : ι → X) (x : X) :
    x ∈ indexedTreeSpan mark ↔ ∃ i j, x ∈ segment (mark i) (mark j) := by
  let e := Fintype.equivFin ι
  change x ∈ RealTree.span (mark ∘ e.symm) ↔ _
  simp only [RealTree.span, mem_iUnion]
  constructor
  · rintro ⟨i, j, hx⟩
    exact ⟨e.symm i, e.symm j, hx⟩
  · rintro ⟨i, j, hx⟩
    exact ⟨e i, e j, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx⟩

theorem indexedTreeSpan_mark_mem [Fintype ι] (mark : ι → X) (i : ι) :
    mark i ∈ indexedTreeSpan mark :=
  (mem_indexedTreeSpan_iff _ _).mpr ⟨i, i, RealTree.left_mem_segment _ _⟩

theorem indexedTreeSpan_mono {κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → X} {q : κ → X} (h : Set.range p ⊆ Set.range q) :
    indexedTreeSpan p ⊆ indexedTreeSpan q := by
  intro x hx
  obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
  obtain ⟨l, hl⟩ := h (Set.mem_range_self i)
  obtain ⟨r, hr⟩ := h (Set.mem_range_self j)
  exact (mem_indexedTreeSpan_iff _ _).mpr ⟨l, r, by rwa [hl, hr]⟩

variable [CompactSpace X]

theorem indexedTreeSpan_isCompact [Fintype ι] (tree : TreeMetric X) (mark : ι → X) :
    IsCompact (indexedTreeSpan mark) :=
  RealTree.isCompact_span tree.1 (fun a b => ((treeMetric_iff _).mp tree a b).1) _

theorem indexedTreeSpan_convex [Fintype ι] (tree : TreeMetric X) (mark : ι → X) :
    ∀ x ∈ indexedTreeSpan mark, ∀ y ∈ indexedTreeSpan mark,
      segment x y ⊆ indexedTreeSpan mark :=
  fun _ hx _ hy => RealTree.segment_subset_span tree.1
    (fun a b => ((treeMetric_iff _).mp tree a b).1) _ hx hy

/-- The hull of all marks except the indicated one. -/
@[expose] noncomputable def otherTreeSpan [Fintype ι] [DecidableEq ι] (mark : ι → X) (i : ι) :
    Set X := indexedTreeSpan (fun j : {j : ι // j ≠ i} => mark j.val)

omit [CompactSpace X] in
theorem otherTreeSpan_subset [Fintype ι] [DecidableEq ι] (mark : ι → X) (i : ι) :
    otherTreeSpan mark i ⊆ indexedTreeSpan mark :=
  indexedTreeSpan_mono (by rintro _ ⟨j, rfl⟩; exact mem_range_self j.val)

omit [CompactSpace X] in
theorem otherTreeSpan_mem_mark [Fintype ι] [DecidableEq ι] (mark : ι → X) {i j : ι}
    (hji : j ≠ i) : mark j ∈ otherTreeSpan mark i :=
  indexedTreeSpan_mark_mem (fun j : {j : ι // j ≠ i} => mark j.val) ⟨j, hji⟩

/-- For each mark, retain its gate in the hull of the other marks and
the point reached by walking toward the gate for at most the cap. -/
structure CappedTerminalSites [Fintype ι] [DecidableEq ι] (mark : ι → X) (cap : ℝ) where
  gate : ι → X
  site : ι → X
  gate_mem : ∀ i, gate i ∈ otherTreeSpan mark i
  gate_dist : ∀ i q, q ∈ otherTreeSpan mark i →
    dist (mark i) q = dist (mark i) (gate i) + dist (gate i) q
  site_between : ∀ i, site i ∈ segment (mark i) (gate i)
  site_dist : ∀ i, dist (mark i) (site i) = min cap (dist (mark i) (gate i))

/-- The actual terminal sites exist with the prescribed cap, including
an internal mark with a zero stem. -/
theorem exists_cappedTerminalSites [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (tree : TreeMetric X) (mark : ι → X) {cap : ℝ} (hcap : 0 ≤ cap) :
    Nonempty (CappedTerminalSites mark cap) := by
  classical
  have hex (i : ι) : ∃ b ∈ otherTreeSpan mark i,
      ∀ q ∈ otherTreeSpan mark i, dist (mark i) q = dist (mark i) b + dist b q := by
    let others (j : {j : ι // j ≠ i}) := mark j.val
    obtain ⟨j, hji⟩ := exists_ne i
    exact (exists_unique_gate tree (indexedTreeSpan_isCompact tree others)
      ⟨mark j, otherTreeSpan_mem_mark mark hji⟩ (indexedTreeSpan_convex tree others) (mark i)).exists
  choose gate hg hdist using hex
  have hex' (i : ι) : ∃ s ∈ segment (mark i) (gate i),
      dist (mark i) s = min cap (dist (mark i) (gate i)) := by
    obtain ⟨γ, hγ⟩ := ((treeMetric_iff _).mp tree (mark i) (gate i)).1
    let d := min cap (dist (mark i) (gate i))
    have hd : d ∈ Icc 0 (dist (mark i) (gate i)) :=
      ⟨le_min hcap dist_nonneg, min_le_right _ _⟩
    refine ⟨γ d, ?_, hγ.dist_left hd⟩
    rw [RealTree.segment_eq_image tree.1 hγ]
    exact ⟨d, hd, rfl⟩
  choose site hs hsite using hex'
  exact ⟨⟨gate, site, hg, hdist, hs, hsite⟩⟩

namespace CappedTerminalSites

variable [Fintype ι] [DecidableEq ι] {mark : ι → X} {cap : ℝ}

variable (d : CappedTerminalSites mark cap)

/-- Length of the capped stem. -/
@[expose] noncomputable def stemLength (i : ι) : ℝ := dist (mark i) (d.site i)

/-- The closed terminal stem up to its site. -/
@[expose] def stem (i : ι) : Set X := segment (mark i) (d.site i)

/-- The hull of the sites after the terminal stems are removed. -/
@[expose] noncomputable def connector : Set X := indexedTreeSpan d.site

omit [CompactSpace X] in
theorem stemLength_le (i : ι) : d.stemLength i ≤ cap := by
  exact (d.site_dist i).trans_le (min_le_left _ _)

theorem site_mem (tree : TreeMetric X) (i : ι) : d.site i ∈ indexedTreeSpan mark := by
  apply indexedTreeSpan_convex tree mark (mark i) (indexedTreeSpan_mark_mem mark i)
    (d.gate i) (otherTreeSpan_subset mark i (d.gate_mem i))
  exact d.site_between i

omit [CompactSpace X] in
/-- A capped stem is an initial subsegment of each path to a different mark. -/
theorem site_mem_segment_mark (tree : TreeMetric X) {i j : ι} (hij : i ≠ j) :
    d.site i ∈ segment (mark i) (mark j) := by
  have hgate : d.gate i ∈ segment (mark i) (mark j) :=
    mem_segment_iff.mpr (d.gate_dist i _ (otherTreeSpan_mem_mark mark hij.symm)).symm
  have h := Set.mem_union_left (segment (d.gate i) (mark j)) (d.site_between i)
  rwa [← segment_eq_union_of_mem tree.1 hgate] at h

omit [CompactSpace X] in
/-- The stems from different marks are disjoint. -/
theorem stems_disjoint
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) {i j : ι} (hij : i ≠ j) :
    Disjoint (d.stem i) (d.stem j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hi' := mem_segment_iff.mp hi
  have hj' := mem_segment_iff.mp hj
  have hli : dist (mark i) (d.site i) ≤ cap := d.stemLength_le i
  have hlj : dist (mark j) (d.site j) ≤ cap := d.stemLength_le j
  rw [dist_comm (mark j) x] at hj'
  linarith [dist_triangle (mark i) x (mark j),
    dist_nonneg (x := x) (y := d.site i), dist_nonneg (x := x) (y := d.site j), hsep i j hij]

omit [CompactSpace X] in
/-- On a segment between different marks, the two sites occur in order
and leave a positive gap strictly exceeding the two deficits combined. -/
theorem site_mem_segment_to_site (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) {i j : ι} (hij : i ≠ j) :
    d.site i ∈ segment (mark i) (d.site j) ∧ d.site j ∈ segment (d.site i) (mark j) := by
  have hi := d.site_mem_segment_mark tree hij
  have hj : d.site j ∈ segment (mark i) (mark j) := by
    rw [RealTree.segment_comm]
    exact d.site_mem_segment_mark tree hij.symm
  have hdist : dist (mark i) (d.site i) ≤ dist (mark i) (d.site j) := by
    have hh := mem_segment_iff.mp hj
    have hli : dist (mark i) (d.site i) ≤ cap := d.stemLength_le i
    have hlj : dist (mark j) (d.site j) ≤ cap := d.stemLength_le j
    rw [dist_comm (d.site j) (mark j)] at hh
    linarith [hsep i j hij]
  have hsuf := mem_segment_of_dist_le tree.1 hi hj hdist
  have hpref : d.site i ∈ segment (mark i) (d.site j) := by
    have h₁ := mem_segment_iff.mp hi
    have h₂ := mem_segment_iff.mp hj
    have h₃ := mem_segment_iff.mp hsuf
    exact mem_segment_iff.mpr (by linarith)
  exact ⟨hpref, hsuf⟩

omit [CompactSpace X] in
theorem site_distance_eq (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) {i j : ι} (hij : i ≠ j) :
    dist (mark i) (mark j) = d.stemLength i + dist (d.site i) (d.site j) + d.stemLength j := by
  have hf := mem_segment_iff.mp (d.site_mem_segment_to_site tree hsep hij).1
  have hl := mem_segment_iff.mp (d.site_mem_segment_mark tree hij.symm)
  rw [dist_comm (mark j) (mark i), dist_comm (d.site j) (mark i)] at hl
  change _ = dist (mark i) (d.site i) + _ + dist (mark j) (d.site j)
  linarith

omit [CompactSpace X] in
theorem site_distance_gt_deficits (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) {i j : ι} (hij : i ≠ j) :
    (cap - d.stemLength i) + (cap - d.stemLength j) < dist (d.site i) (d.site j) := by
  linarith [d.site_distance_eq tree hsep hij, hsep i j hij]

/-- The connecting span stays inside the marked hull. -/
theorem connector_subset (tree : TreeMetric X) : d.connector ⊆ indexedTreeSpan mark := by
  intro x hx
  obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
  exact indexedTreeSpan_convex tree mark _ (d.site_mem tree i) _ (d.site_mem tree j) hx

theorem stem_subset (tree : TreeMetric X) (i : ι) : d.stem i ⊆ indexedTreeSpan mark :=
  indexedTreeSpan_convex tree mark _ (indexedTreeSpan_mark_mem mark i) _ (d.site_mem tree i)

/-- The hull is exactly the union of the connecting span and the stems. -/
theorem span_eq_connector_union_stems (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    indexedTreeSpan mark = d.connector ∪ ⋃ i, d.stem i := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (d.connector_subset tree) (iUnion_subset (d.stem_subset tree)))
  obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
  by_cases hij : i = j
  · subst j
    have hm := mem_segment_iff.mp hx
    rw [dist_self] at hm
    have heq : x = mark i := dist_le_zero.mp (by linarith [dist_nonneg (x := mark i) (y := x)])
    rw [heq]
    exact Or.inr (mem_iUnion_of_mem i (RealTree.left_mem_segment _ _))
  · have hs := d.site_mem_segment_to_site tree hsep hij
    rw [segment_eq_union_of_mem tree.1 (d.site_mem_segment_mark tree hij),
      segment_eq_union_of_mem tree.1 hs.2] at hx
    rcases hx with hx | hx | hx
    · exact Or.inr (mem_iUnion_of_mem i hx)
    · exact Or.inl ((mem_indexedTreeSpan_iff _ _).mpr ⟨i, j, hx⟩)
    · exact Or.inr (mem_iUnion_of_mem j (by
        change x ∈ segment (mark j) (d.site j)
        rwa [RealTree.segment_comm]))

omit [DecidableEq ι] in
theorem indexedTreeSpan_gate_of_marks (tree : TreeMetric X) (sample : ι → X)
    {x a : X} (ha : a ∈ indexedTreeSpan sample)
    (hgateSample : ∀ i, dist x (sample i) = dist x a + dist a (sample i)) :
    ∀ q ∈ indexedTreeSpan sample, dist x q = dist x a + dist a q := by
  obtain ⟨p, ⟨hp, hgate⟩, _⟩ := exists_unique_gate tree (indexedTreeSpan_isCompact tree sample)
    ⟨a, ha⟩ (indexedTreeSpan_convex tree sample) x
  obtain ⟨i, j, hp⟩ := (mem_indexedTreeSpan_iff _ _).mp hp
  have hpi := mem_segment_iff.mp hp
  have hdist (k : ι) : dist p (sample k) = dist p a + dist a (sample k) := by
    linarith [hgateSample k, hgate _ (indexedTreeSpan_mark_mem sample k), hgate a ha]
  rw [dist_comm (sample i) p, hdist i, hdist j] at hpi
  have heq : p = a := dist_le_zero.mp (by
    linarith [dist_triangle (sample i) a (sample j), dist_comm (sample i) a])
  subst p
  exact hgate

/-- Looking from a mark into the connecting span, its own site is the
gate. Hence no point past the site on a terminal stem belongs to it. -/
theorem connector_gate (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (i : ι) :
    ∀ q ∈ d.connector, dist (mark i) q = d.stemLength i + dist (d.site i) q := by
  apply indexedTreeSpan_gate_of_marks tree d.site (indexedTreeSpan_mark_mem d.site i)
  intro j
  by_cases hij : i = j
  · subst j
    simp
  · exact (mem_segment_iff.mp (d.site_mem_segment_to_site tree hsep hij).1).symm

theorem connector_inter_stem (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (i : ι) :
    d.connector ∩ d.stem i = {d.site i} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hg := d.connector_gate tree hsep i x hx.1
    have hs := mem_segment_iff.mp hx.2
    change dist (mark i) x = dist (mark i) (d.site i) + dist (d.site i) x at hg
    exact mem_singleton_iff.mpr (dist_le_zero.mp (by
      linarith [dist_nonneg (x := d.site i) (y := x)]))
  · rintro x rfl
    exact ⟨indexedTreeSpan_mark_mem d.site i, RealTree.right_mem_segment _ _⟩

omit [CompactSpace X] in
/-- A stem shorter than the cap reaches its gate. -/
theorem site_eq_gate_of_short (i : ι) (hshort : d.stemLength i < cap) :
    d.site i = d.gate i := by
  have hl := d.site_dist i
  have hlt : dist (mark i) (d.gate i) < cap := by
    by_contra! h
    rw [min_eq_left h] at hl
    exact (lt_irrefl cap) (hl.symm.trans_lt hshort)
  rw [min_eq_right hlt.le] at hl
  have h := mem_segment_iff.mp (d.site_between i)
  exact dist_le_zero.mp (by linarith)

omit [CompactSpace X] in
/-- A site of positive deficit lies between two different other sites.
These two paths in the connector supply the two lengths needed in the
deficit budget. -/
theorem short_site_between_other_sites (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    (i : ι) (hshort : d.stemLength i < cap) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ d.site i ∈ segment (d.site j) (d.site k) := by
  have hgate := d.site_eq_gate_of_short i hshort
  have hmem : d.site i ∈ otherTreeSpan mark i := hgate.symm ▸ d.gate_mem i
  obtain ⟨⟨j, hji⟩, ⟨k, hki⟩, hp⟩ := (mem_indexedTreeSpan_iff _ _).mp hmem
  have hother (u : ι) (hu : u ≠ i) : cap < dist (mark u) (d.site i) := by
    have h := d.gate_dist i (mark u) (otherTreeSpan_mem_mark mark hu)
    rw [← hgate, dist_comm (d.site i) (mark u)] at h
    change dist (mark i) (d.site i) < cap at hshort
    linarith [hsep i u hu.symm]
  have hjk : j ≠ k := by
    intro h
    subst k
    have hzero := mem_segment_iff.mp hp
    rw [dist_self, dist_comm (d.site i) (mark j)] at hzero
    change dist (mark i) (d.site i) < cap at hshort
    linarith [hother j hji, dist_nonneg (x := mark i) (y := d.site i)]
  have hsiteJ := d.site_mem_segment_mark tree hjk
  have hsiteK : d.site k ∈ segment (mark j) (mark k) := by
    rw [RealTree.segment_comm]
    exact d.site_mem_segment_mark tree hjk.symm
  have hpJ : d.site i ∈ segment (d.site j) (mark k) :=
    mem_segment_of_dist_le tree.1 hsiteJ hp ((d.stemLength_le j).trans (hother j hji).le)
  have hKp : d.site k ∈ segment (d.site i) (mark k) := by
    apply mem_segment_of_dist_le tree.1 hp hsiteK
    have h₁ := mem_segment_iff.mp hp
    have h₂ := mem_segment_iff.mp hsiteK
    have hcap : dist (mark k) (d.site k) ≤ cap := d.stemLength_le k
    rw [dist_comm (d.site i) (mark k)] at h₁
    rw [dist_comm (d.site k) (mark k)] at h₂
    linarith [hother k hki]
  have hJp := mem_segment_iff.mp hpJ
  have hKp' := mem_segment_iff.mp hKp
  have hJK := mem_segment_iff.mp (d.site_mem_segment_to_site tree hsep hjk).2
  exact ⟨j, k, hji, hki, hjk, mem_segment_iff.mpr (by linarith)⟩

end CappedTerminalSites

omit [CompactSpace X] in
/-- If gates are different, the path between the exterior points goes
through both gates and preserves the exact distance sum. -/
theorem dist_eq_of_distinct_tree_gates (tree : RealTree.FourPoint X)
    {x y p q : X} (hpq : p ≠ q)
    (hx : dist x q = dist x p + dist p q) (hy : dist y p = dist y q + dist q p) :
    dist x y = dist x p + dist p q + dist y q := by
  apply le_antisymm
  · linarith [dist_triangle x q y, dist_comm q y]
  · have hh := tree x q y p
    rw [hx, hy, dist_comm q p, dist_comm q y] at hh
    rcases le_max_iff.mp hh with h | h <;> linarith [dist_pos.mpr hpq]

/-- Projection onto a compact subtree maps each segment into the segment
between the two projections. -/
theorem treeProjection_segment_mem (tree : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {x y z : X} (hz : z ∈ segment x y) :
    treeProjection tree hS hne hconv z ∈
      segment (treeProjection tree hS hne hconv x) (treeProjection tree hS hne hconv y) := by
  let π := treeProjection tree hS hne hconv
  let p := π x
  let q := π y
  let r := π z
  have hπ (u : X) : π u ∈ S := treeProjection_mem tree hS hne hconv u
  have hg (u v : X) : dist u (π v) = dist u (π u) + dist (π u) (π v) :=
    dist_eq_dist_treeProjection_add_dist tree hS hne hconv (hπ v)
  change r ∈ segment p q
  by_cases hrp : r = p
  · rw [hrp]
    exact RealTree.left_mem_segment _ _
  by_cases hrq : r = q
  · rw [hrq]
    exact RealTree.right_mem_segment _ _
  have h₁ := dist_eq_of_distinct_tree_gates tree.1 (fun h => hrp h.symm) (hg x z) (hg z x)
  have h₂ := dist_eq_of_distinct_tree_gates tree.1 hrq (hg z y) (hg y z)
  have h₃ : dist x y ≤ dist x p + dist p q + dist y q := by
    linarith [dist_triangle x p y, dist_triangle p q y, dist_comm q y]
  have h₄ := mem_segment_iff.mp hz
  exact mem_segment_iff.mpr
    (le_antisymm (by linarith [dist_nonneg (x := z) (y := r)]) (dist_triangle _ _ _))

omit [CompactSpace X] in
theorem indexedTreeSpan_nonempty [Fintype ι] [Nonempty ι] (mark : ι → X) :
    (indexedTreeSpan mark).Nonempty :=
  Nonempty.elim ‹Nonempty ι› (fun i => ⟨mark i, indexedTreeSpan_mark_mem mark i⟩)

/-- Projection onto the hull of the marks. -/
@[expose] noncomputable def markedTreeProjection [Fintype ι] [Nonempty ι] (tree : TreeMetric X)
    (mark : ι → X) : X → X :=
  treeProjection tree (indexedTreeSpan_isCompact tree mark) (indexedTreeSpan_nonempty mark)
    (indexedTreeSpan_convex tree mark)

theorem markedTreeProjection_mem [Fintype ι] [Nonempty ι] (tree : TreeMetric X)
    (mark : ι → X) (x : X) : markedTreeProjection tree mark x ∈ indexedTreeSpan mark :=
  treeProjection_mem _ _ _ _ _

theorem markedTreeProjection_dist [Fintype ι] [Nonempty ι] (tree : TreeMetric X)
    (mark : ι → X) (x : X) {q : X} (hq : q ∈ indexedTreeSpan mark) :
    dist x q = dist x (markedTreeProjection tree mark x) +
      dist (markedTreeProjection tree mark x) q :=
  dist_eq_dist_treeProjection_add_dist _ _ _ _ hq

theorem markedTreeProjection_eq_of_mem [Fintype ι] [Nonempty ι] (tree : TreeMetric X)
    (mark : ι → X) {x : X} (hx : x ∈ indexedTreeSpan mark) :
    markedTreeProjection tree mark x = x := by
  have h := markedTreeProjection_dist tree mark x hx
  rw [dist_self] at h
  exact dist_le_zero.mp (by linarith [dist_nonneg (x := x) (y := markedTreeProjection tree mark x)])

theorem markedTreeProjection_continuous [Fintype ι] [Nonempty ι] (tree : TreeMetric X)
    (mark : ι → X) : Continuous (markedTreeProjection tree mark) :=
  (lipschitz_treeProjection tree (indexedTreeSpan_isCompact tree mark) (indexedTreeSpan_nonempty mark)
    (indexedTreeSpan_convex tree mark)).continuous

namespace CappedTerminalSites

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] {mark : ι → X} {cap : ℝ}
variable (d : CappedTerminalSites mark cap)

/-- The private tree contains the closed stem and the grafts whose
attachment on the marked hull is strictly beyond the site. -/
@[expose] noncomputable def privateTree (tree : TreeMetric X) (ambient : Set X) (i : ι) : Set X :=
  {x ∈ ambient | markedTreeProjection tree mark x ∈ d.stem i ∧
    (markedTreeProjection tree mark x = d.site i → x = d.site i)}

/-- The rest of the ambient tree, including the grafts attached directly
to the connecting span. -/
@[expose] noncomputable def connectorWithGrafts (tree : TreeMetric X) (ambient : Set X) : Set X :=
  {x ∈ ambient | markedTreeProjection tree mark x ∈ d.connector}

theorem stem_subset_privateTree (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient) (i : ι) : d.stem i ⊆ d.privateTree tree ambient i := by
  intro x hx
  refine ⟨hF (d.stem_subset tree i hx), ?_⟩
  rw [markedTreeProjection_eq_of_mem tree mark (d.stem_subset tree i hx)]
  exact ⟨hx, fun h => h⟩

/-- A point whose attachment is the site sees the private tree through
that site. This excludes grafts attached at the site from the private tree. -/
theorem dist_privateTree_of_projection_eq_site (tree : TreeMetric X) {ambient : Set X}
    {i : ι} {x z : X} (hx : x ∈ d.privateTree tree ambient i)
    (hz : markedTreeProjection tree mark z = d.site i) :
    dist x z = dist x (d.site i) + dist z (d.site i) := by
  let π := markedTreeProjection tree mark
  have hgate (u v : X) : dist u (π v) = dist u (π u) + dist (π u) (π v) :=
    markedTreeProjection_dist tree mark u (markedTreeProjection_mem tree mark v)
  by_cases hh : π x = d.site i
  · rw [hx.2.2 hh, dist_self, zero_add, dist_comm]
  · have hneq : π x ≠ π z := fun h => hh (h.trans hz)
    have h := dist_eq_of_distinct_tree_gates tree.1 hneq (hgate x z) (hgate z x)
    change π z = d.site i at hz
    rw [hz] at h
    rw [h, markedTreeProjection_dist tree mark x (d.site_mem tree i)]

theorem privateTree_isCompact (tree : TreeMetric X) {ambient : Set X}
    (hT : IsCompact ambient) (i : ι) : IsCompact (d.privateTree tree ambient i) := by
  have hU : IsClosed (ambient ∩ (markedTreeProjection tree mark) ⁻¹' d.stem i) :=
    hT.isClosed.inter ((RealTree.isClosed_segment _ _).preimage (markedTreeProjection_continuous tree mark))
  have hsub : d.privateTree tree ambient i ⊆ ambient ∩ (markedTreeProjection tree mark) ⁻¹' d.stem i :=
    fun _ hx => ⟨hx.1, hx.2.1⟩
  refine hT.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) (fun _ hx => hx.1)
  have hxU := closure_minimal hsub hU hx
  refine ⟨hxU.1, hxU.2, fun hproj => ?_⟩
  by_contra hne
  obtain ⟨z, hz, hnear⟩ := Metric.mem_closure_iff.mp hx _ (dist_pos.mpr hne)
  have h := d.dist_privateTree_of_projection_eq_site tree hz hproj
  rw [dist_comm z x] at h
  linarith [dist_nonneg (x := z) (y := d.site i)]

theorem privateTree_convex (tree : TreeMetric X) {ambient : Set X}
    (hT : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient) (i : ι) :
    ∀ x ∈ d.privateTree tree ambient i, ∀ y ∈ d.privateTree tree ambient i,
      segment x y ⊆ d.privateTree tree ambient i := by
  intro x hx y hy z hz
  have hproj := treeProjection_segment_mem tree (indexedTreeSpan_isCompact tree mark)
    (indexedTreeSpan_nonempty mark) (indexedTreeSpan_convex tree mark) hz
  have hstem : markedTreeProjection tree mark z ∈ d.stem i :=
    segment_subset_of_endpoints_in_segment tree hx.2.1 hy.2.1 hproj
  refine ⟨hT x hx.1 y hy.1 hz, hstem, fun heq => ?_⟩
  have hx' := d.dist_privateTree_of_projection_eq_site tree hx heq
  have hy' := d.dist_privateTree_of_projection_eq_site tree hy heq
  have hseg := mem_segment_iff.mp hz
  rw [dist_comm z y] at hseg
  exact dist_le_zero.mp (by
    linarith [dist_triangle x (d.site i) y, dist_comm (d.site i) y])

theorem connectorWithGrafts_isCompact (tree : TreeMetric X) {ambient : Set X} (hT : IsCompact ambient) :
    IsCompact (d.connectorWithGrafts tree ambient) :=
  hT.of_isClosed_subset
    (hT.isClosed.inter ((indexedTreeSpan_isCompact tree d.site).isClosed.preimage
      (markedTreeProjection_continuous tree mark))) (fun _ hx => hx.1)

theorem connectorWithGrafts_convex (tree : TreeMetric X) {ambient : Set X}
    (hT : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient) :
    ∀ x ∈ d.connectorWithGrafts tree ambient, ∀ y ∈ d.connectorWithGrafts tree ambient,
      segment x y ⊆ d.connectorWithGrafts tree ambient := by
  intro x hx y hy z hz
  have hproj := treeProjection_segment_mem tree (indexedTreeSpan_isCompact tree mark)
    (indexedTreeSpan_nonempty mark) (indexedTreeSpan_convex tree mark) hz
  exact ⟨hT x hx.1 y hy.1 hz, indexedTreeSpan_convex tree d.site _ hx.2 _ hy.2 hproj⟩

theorem privateTree_pairwise_disjoint (tree : TreeMetric X) {ambient : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    Pairwise (fun i j => Disjoint (d.privateTree tree ambient i) (d.privateTree tree ambient j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (d.stems_disjoint hsep hij) hx.2.1 hy.2.1

theorem connectorWithGrafts_inter_privateTree (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (i : ι) :
    d.connectorWithGrafts tree ambient ∩ d.privateTree tree ambient i = {d.site i} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxC, hxP⟩
    have h : markedTreeProjection tree mark x ∈ d.connector ∩ d.stem i := ⟨hxC.2, hxP.2.1⟩
    rw [d.connector_inter_stem tree hsep i] at h
    exact mem_singleton_iff.mpr (hxP.2.2 (mem_singleton_iff.mp h))
  · rintro x rfl
    exact ⟨⟨hF (d.site_mem tree i), by
      rw [markedTreeProjection_eq_of_mem tree mark (d.site_mem tree i)]
      exact indexedTreeSpan_mark_mem d.site i⟩,
      d.stem_subset_privateTree tree hF i (RealTree.right_mem_segment _ _)⟩

/-- The private trees and the connecting tree with its own grafts
account for the entire ambient tree. -/
theorem ambient_eq_connectorWithGrafts_union_privateTrees (tree : TreeMetric X) {ambient : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    ambient = d.connectorWithGrafts tree ambient ∪ ⋃ i, d.privateTree tree ambient i := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (fun _ h => h.1) (iUnion_subset fun _ _ h => h.1))
  have hp := markedTreeProjection_mem tree mark x
  rw [d.span_eq_connector_union_stems tree hsep] at hp
  rcases hp with hp | hp
  · exact Or.inl ⟨hx, hp⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    by_cases h : markedTreeProjection tree mark x = d.site i
    · exact Or.inl ⟨hx, h.symm ▸ indexedTreeSpan_mark_mem d.site i⟩
    · exact Or.inr (mem_iUnion_of_mem i ⟨hx, hi, fun hh => (h hh).elim⟩)

/-- An internal mark, or any zero stem, has only its site in the private tree. -/
theorem privateTree_eq_singleton_of_zero (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient) (i : ι) (hzero : d.stemLength i = 0) :
    d.privateTree tree ambient i = {d.site i} := by
  have heq : mark i = d.site i := dist_eq_zero.mp hzero
  have hstem : d.stem i = {d.site i} := by
    change segment (mark i) (d.site i) = _
    rw [heq, segment_self_eq_singleton]
  apply Subset.antisymm
  · intro x hx
    have h := hx.2.1
    rw [hstem] at h
    exact mem_singleton_iff.mpr (hx.2.2 (mem_singleton_iff.mp h))
  · rintro x rfl
    exact d.stem_subset_privateTree tree hF i (RealTree.right_mem_segment _ _)

/-- The private tree has no other part of the original marked hull besides
its closed stem. -/
theorem privateTree_inter_hull (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient) (i : ι) :
    d.privateTree tree ambient i ∩ indexedTreeSpan mark = d.stem i := by
  apply Subset.antisymm
  · intro x hx
    have h := hx.1.2.1
    rwa [markedTreeProjection_eq_of_mem tree mark hx.2] at h
  · intro x hx
    exact ⟨d.stem_subset_privateTree tree hF i hx, d.stem_subset tree i hx⟩

/-- Points in distinct private trees see one another through both sites. -/
theorem dist_between_privateTrees (tree : TreeMetric X) {ambient : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {i j : ι} (hij : i ≠ j) {x y : X}
    (hx : x ∈ d.privateTree tree ambient i) (hy : y ∈ d.privateTree tree ambient j) :
    dist x y = dist x (d.site i) + dist (d.site i) (d.site j) + dist (d.site j) y := by
  let p := markedTreeProjection tree mark x
  let q := markedTreeProjection tree mark y
  have hpq : p ≠ q := by
    intro h
    have hq : q ∈ d.stem j := hy.2.1
    have hp : p ∈ d.stem j := h.symm ▸ hq
    exact Set.disjoint_left.mp (d.stems_disjoint hsep hij) hx.2.1 hp
  have hp := mem_segment_iff.mp hx.2.1
  have hq := mem_segment_iff.mp hy.2.1
  have h := d.site_distance_eq tree hsep hij
  change dist (mark i) (mark j) =
    dist (mark i) (d.site i) + dist (d.site i) (d.site j) + dist (mark j) (d.site j) at h
  have hsites : dist p q = dist p (d.site i) + dist (d.site i) (d.site j) + dist (d.site j) q := by
    apply le_antisymm
    · linarith [dist_triangle p (d.site i) q, dist_triangle (d.site i) (d.site j) q]
    · linarith [dist_triangle (mark i) p (mark j), dist_triangle p q (mark j),
        dist_comm q (mark j), dist_comm q (d.site j)]
  have hprojX := markedTreeProjection_dist tree mark x (markedTreeProjection_mem tree mark y)
  have hprojY := markedTreeProjection_dist tree mark y (markedTreeProjection_mem tree mark x)
  have hdist := dist_eq_of_distinct_tree_gates tree.1 hpq hprojX hprojY
  have hsideX := markedTreeProjection_dist tree mark x (d.site_mem tree i)
  have hsideY := markedTreeProjection_dist tree mark y (d.site_mem tree j)
  rw [dist_comm (d.site j) y]
  linarith [dist_comm (d.site j) q]

/-- Every path from a private tree to the central tree with its grafts
passes through the private tree's site. -/
theorem dist_privateTree_to_connectorWithGrafts (tree : TreeMetric X) {ambient : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {i : ι} {x y : X}
    (hx : x ∈ d.privateTree tree ambient i) (hy : y ∈ d.connectorWithGrafts tree ambient) :
    dist x y = dist x (d.site i) + dist (d.site i) y := by
  let p := markedTreeProjection tree mark x
  let q := markedTreeProjection tree mark y
  by_cases hq : q = d.site i
  · rw [dist_comm (d.site i) y]
    exact d.dist_privateTree_of_projection_eq_site tree hx hq
  · have hpq : p ≠ q := by
      intro he
      have h : q ∈ d.connector ∩ d.stem i := ⟨hy.2, he ▸ hx.2.1⟩
      rw [d.connector_inter_stem tree hsep i] at h
      exact hq (mem_singleton_iff.mp h)
    have hstem := mem_segment_iff.mp hx.2.1
    have hgate := d.connector_gate tree hsep i q hy.2
    change dist (mark i) q = dist (mark i) (d.site i) + dist (d.site i) q at hgate
    have hpSide : dist p q = dist p (d.site i) + dist (d.site i) q := by
      exact le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle (mark i) p q])
    have hprojX := markedTreeProjection_dist tree mark x (markedTreeProjection_mem tree mark y)
    have hprojY := markedTreeProjection_dist tree mark y (markedTreeProjection_mem tree mark x)
    have hdist := dist_eq_of_distinct_tree_gates tree.1 hpq hprojX hprojY
    have hsideX := markedTreeProjection_dist tree mark x (d.site_mem tree i)
    have hsideY := markedTreeProjection_dist tree mark y (d.site_mem tree i)
    rw [dist_comm (d.site i) y]
    linarith [dist_comm (d.site i) q]

end CappedTerminalSites

section Length

variable [MeasurableSpace X] [BorelSpace X]

theorem indexedTreeSpan_lengthMeasure_ne_top [Fintype ι] (tree : TreeMetric X) (mark : ι → X) :
    RealTree.lengthMeasure X (indexedTreeSpan mark) ≠ ⊤ := by
  let μ := RealTree.lengthMeasure X
  have hsub : indexedTreeSpan mark ⊆ ⋃ i, ⋃ j, segment (mark i) (mark j) := by
    intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    exact mem_iUnion_of_mem i (mem_iUnion_of_mem j hx)
  have hmeasure : μ (indexedTreeSpan mark) ≤ ∑ i, ∑ j, μ (segment (mark i) (mark j)) :=
    ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)).trans
      (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)
  refine ne_top_of_le_ne_top ?_ hmeasure
  simp only [ENNReal.sum_ne_top]
  intro i hi j hj
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree (mark i) (mark j)).1)]
  exact ENNReal.ofReal_ne_top

namespace CappedTerminalSites

variable [Fintype ι] [DecidableEq ι] {mark : ι → X} {cap : ℝ}
variable (d : CappedTerminalSites mark cap)

/-- The stems account for exactly the length lost when retaining the
connecting span alone. -/
theorem connector_lengthMeasure_add_stems (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    RealTree.lengthMeasure X (indexedTreeSpan mark) =
      RealTree.lengthMeasure X d.connector + ∑ i, ENNReal.ofReal (d.stemLength i) := by
  let μ := RealTree.lengthMeasure X
  let stems := ⋃ i, d.stem i
  have hinter : μ (d.connector ∩ stems) = 0 := by
    have hsub : d.connector ∩ stems ⊆ ⋃ i, ({d.site i} : Set X) := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      have h : x ∈ d.connector ∩ d.stem i := ⟨hx, hi⟩
      rw [d.connector_inter_stem tree hsep i] at h
      exact mem_iUnion_of_mem i h
    exact measure_mono_null hsub (measure_iUnion_null fun i => skeletal_length_singleton tree (d.site i))
  have hStemMeas (i : ι) : MeasurableSet (d.stem i) := RealTree.measurableSet_segment _ _
  have hUnion := measure_union_add_inter (μ := μ) d.connector (MeasurableSet.iUnion hStemMeas)
  change μ (d.connector ∪ stems) + μ (d.connector ∩ stems) = μ d.connector + μ stems at hUnion
  rw [hinter, add_zero, ← d.span_eq_connector_union_stems tree hsep] at hUnion
  change μ (indexedTreeSpan mark) = μ d.connector + _
  rw [hUnion]
  congr 1
  have hdis : Pairwise (fun i j => Disjoint (d.stem i) (d.stem j)) :=
    fun _ _ hij => d.stems_disjoint hsep hij
  rw [measure_iUnion hdis hStemMeas, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree (mark i) (d.site i)).1)

theorem connector_length_add_stems (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal =
      (RealTree.lengthMeasure X d.connector).toReal + ∑ i, d.stemLength i := by
  have hfinite : RealTree.lengthMeasure X d.connector ≠ ⊤ :=
    ne_top_of_le_ne_top (indexedTreeSpan_lengthMeasure_ne_top tree mark)
      (measure_mono (d.connector_subset tree))
  have hnn (i : ι) : 0 ≤ d.stemLength i := dist_nonneg
  rw [d.connector_lengthMeasure_add_stems tree hsep,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i),
    ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnn i)]

private theorem lengthMeasure_ball_inter_ge_of_two_sides (tree : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {left centre right : X} (hl : left ∈ S) (hr : right ∈ S) (hc : centre ∈ S)
    (hbetween : centre ∈ segment left right) {r : ℝ} (hr₀ : 0 ≤ r)
    (hrl : r ≤ dist centre left) (hrr : r ≤ dist centre right) :
    ENNReal.ofReal (2 * r) ≤ RealTree.lengthMeasure X (closedBall centre r ∩ S) := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff _).mp tree centre left).1
  obtain ⟨δ, hδ⟩ := ((treeMetric_iff _).mp tree centre right).1
  let a := γ r
  let b := δ r
  have ha₀ : dist centre a = r := hγ.dist_left ⟨hr₀, hrl⟩
  have hb₀ : dist centre b = r := hδ.dist_left ⟨hr₀, hrr⟩
  have haL : dist a left = dist centre left - r := hγ.dist_right ⟨hr₀, hrl⟩
  have hbR : dist b right = dist centre right - r := hδ.dist_right ⟨hr₀, hrr⟩
  have haS : a ∈ S := hconv centre hc left hl (by
    rw [RealTree.segment_eq_image tree.1 hγ]
    exact ⟨r, ⟨hr₀, hrl⟩, rfl⟩)
  have hbS : b ∈ S := hconv centre hc right hr (by
    rw [RealTree.segment_eq_image tree.1 hδ]
    exact ⟨r, ⟨hr₀, hrr⟩, rfl⟩)
  have haB : a ∈ closedBall centre r := mem_closedBall.mpr (by rw [dist_comm, ha₀])
  have hbB : b ∈ closedBall centre r := mem_closedBall.mpr (by rw [dist_comm, hb₀])
  have hdist : dist a b = 2 * r := by
    have h := mem_segment_iff.mp hbetween
    apply le_antisymm
    · linarith [dist_triangle a centre b, dist_comm a centre]
    · linarith [dist_triangle left a right, dist_triangle a b right,
        dist_comm left a, dist_comm left centre]
  have hsub : segment a b ⊆ closedBall centre r ∩ S :=
    subset_inter (segment_subset_closedBall tree.1 haB hbB) (hconv a haS b hbS)
  calc
    _ = RealTree.lengthMeasure X (segment a b) := by
      rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree a b).1), hdist]
    _ ≤ _ := measure_mono hsub

/-- Every positive stem deficit can be charged twice to disjoint lengths
of the connecting tree, with a strictly positive margin overall. -/
theorem twice_sum_deficits_lt_connector_length [Nontrivial ι] (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    2 * (∑ i, (cap - d.stemLength i)) < (RealTree.lengthMeasure X d.connector).toReal := by
  classical
  let z (i : ι) := cap - d.stemLength i
  let L := RealTree.lengthMeasure X d.connector
  have hL : L ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree d.site
  have hz (i : ι) : 0 ≤ z i := sub_nonneg.mpr (d.stemLength_le i)
  have hsep' (i j : ι) (h : i ≠ j) : z i + z j < dist (d.site i) (d.site j) :=
    d.site_distance_gt_deficits tree hsep h
  by_cases hpos : 0 < ∑ i, z i
  · have hNear (i j : ι) : ∀ᶠ t : ℝ in 𝓝 0,
        i ≠ j → (1 + t) * z i + (1 + t) * z j < dist (d.site i) (d.site j) := by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · have hc : Continuous (fun t : ℝ => (1 + t) * z i + (1 + t) * z j) := by fun_prop
        have hlimit := hc.tendsto 0
        have h := (tendsto_order.mp hlimit).2 _ (by simpa only [add_zero, one_mul] using hsep' i j hij)
        exact h.mono (fun _ ht _ => ht)
    have hBoth : ∀ᶠ t : ℝ in 𝓝 0,
        ∀ i j, i ≠ j → (1 + t) * z i + (1 + t) * z j < dist (d.site i) (d.site j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hNear i j
    have hpositive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨η, hη, hηsep⟩ := (hpositive.and
      (hBoth.filter_mono nhdsWithin_le_nhds)).exists
    let r (i : ι) := (1 + η) * z i
    have hr (i : ι) : 0 ≤ r i := mul_nonneg (by linarith [hη]) (hz i)
    let ball (i : ι) := closedBall (d.site i) (r i) ∩ d.connector
    have hdis : Pairwise (fun i j => Disjoint (ball i) (ball j)) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      have h := hηsep i j hij
      have hx' := mem_closedBall.mp hx.1
      have hy' := mem_closedBall.mp hy.1
      change r i + r j < dist (d.site i) (d.site j) at h
      linarith [dist_triangle (d.site i) x (d.site j), dist_comm (d.site i) x]
    have hlower (i : ι) : ENNReal.ofReal (2 * r i) ≤ RealTree.lengthMeasure X (ball i) := by
      by_cases hs : 0 < z i
      · obtain ⟨j, k, hji, hki, _, hs⟩ := d.short_site_between_other_sites tree hsep i (by
          change 0 < cap - d.stemLength i at hs
          linarith)
        have hleft : r i ≤ dist (d.site i) (d.site j) := by
          have h : r i + r j < dist (d.site i) (d.site j) := hηsep i j hji.symm
          linarith [hr j]
        have hright : r i ≤ dist (d.site i) (d.site k) := by
          have h : r i + r k < dist (d.site i) (d.site k) := hηsep i k hki.symm
          linarith [hr k]
        exact lengthMeasure_ball_inter_ge_of_two_sides tree (indexedTreeSpan_convex tree d.site)
          (indexedTreeSpan_mark_mem d.site j) (indexedTreeSpan_mark_mem d.site k)
          (indexedTreeSpan_mark_mem d.site i) hs (hr i) hleft hright
      · have heq : z i = 0 := le_antisymm (le_of_not_gt hs) (hz i)
        simp [r, heq]
    have hmeas (i : ι) : MeasurableSet (ball i) :=
      isClosed_closedBall.measurableSet.inter (indexedTreeSpan_isCompact tree d.site).isClosed.measurableSet
    have hsum : (∑ i, ENNReal.ofReal (2 * r i)) ≤ L := calc
      _ ≤ ∑ i, RealTree.lengthMeasure X (ball i) := Finset.sum_le_sum fun i _ => hlower i
      _ = RealTree.lengthMeasure X (⋃ i, ball i) := by rw [measure_iUnion hdis hmeas, tsum_fintype]
      _ ≤ L := measure_mono (iUnion_subset fun _ _ h => h.2)
    have hnonneg (i : ι) : 0 ≤ 2 * r i := by linarith [hr i]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)] at hsum
    have hreal : (∑ i, 2 * r i) ≤ L.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (hsum.trans_eq (ENNReal.ofReal_toReal hL).symm)
    have heq : (∑ i, 2 * r i) = 2 * (1 + η) * (∑ i, z i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc 2 (1 + η) (z i) |>.symm
    rw [heq] at hreal
    change 2 * (∑ i, z i) < L.toReal
    have hη' : 0 < η := hη
    have hgap := mul_pos hη' hpos
    nlinarith
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hd : 0 < dist (d.site i) (d.site j) := by linarith [hsep' i j hij, hz i, hz j]
    have hsub := indexedTreeSpan_convex tree d.site _ (indexedTreeSpan_mark_mem d.site i)
      _ (indexedTreeSpan_mark_mem d.site j)
    have h := measure_mono (μ := RealTree.lengthMeasure X) hsub
    rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree (d.site i) (d.site j)).1)] at h
    have hle : dist (d.site i) (d.site j) ≤ L.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (h.trans_eq (ENNReal.ofReal_toReal hL).symm)
    change 2 * (∑ i, z i) < L.toReal
    linarith

/-- The length identity, strict deficit bound, and both budgets (6.1)
for the actual capped stems of the marked hull. -/
theorem terminal_sites_length_budget [Nontrivial ι] (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient) (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {Δ : ℝ} (hbudget : (RealTree.lengthMeasure X ambient).toReal ≤ (Fintype.card ι : ℝ) * cap + Δ) :
    let LF := (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal
    let LK := (RealTree.lengthMeasure X d.connector).toReal
    let E := LF - (Fintype.card ι : ℝ) * cap
    let B := (RealTree.lengthMeasure X ambient).toReal - LF
    let Z := ∑ i, (cap - d.stemLength i)
    LK = E + Z ∧ Z < E ∧ Z + B ≤ Δ ∧ LK + 2 * B ≤ 2 * Δ := by
  have hdiff := d.twice_sum_deficits_lt_connector_length tree hsep
  have hlen := d.connector_length_add_stems tree hsep
  have hb : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal ≤
      (RealTree.lengthMeasure X ambient).toReal :=
    ENNReal.toReal_mono hfinite (measure_mono hF)
  dsimp only
  have hs : (∑ i, (cap - d.stemLength i)) = (Fintype.card ι : ℝ) * cap - ∑ i, d.stemLength i := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem measureReal_diff_eq_sub_of_subset {μ : Measure X} {A B : Set X}
    (hsub : B ⊆ A) (hB : MeasurableSet B) (hA : μ A ≠ ⊤) :
    (μ (A \ B)).toReal = (μ A).toReal - (μ B).toReal := by
  have hdis : Disjoint (A \ B) B := Set.disjoint_left.mpr fun _ h h' => h.2 h'
  have hUnion : A \ B ∪ B = A := by
    apply Subset.antisymm (union_subset Set.sdiff_subset hsub)
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hEq := measure_union_add_inter (μ := μ) (A \ B) hB
  rw [hUnion, Set.disjoint_iff_inter_eq_empty.mp hdis, measure_empty, add_zero] at hEq
  have hfinite1 : μ (A \ B) ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono Set.sdiff_subset)
  have hfinite2 : μ B ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono hsub)
  have hEq' := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_add hfinite1 hfinite2] at hEq'
  linarith

variable [Nonempty ι]

/-- In the private tree only the stem lies in the marked hull, so its
off-stem length is exactly its share of the off-hull length. -/
theorem privateTree_off_length (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient) (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (i : ι) :
    (RealTree.lengthMeasure X (d.privateTree tree ambient i \ indexedTreeSpan mark)).toReal =
      (RealTree.lengthMeasure X (d.privateTree tree ambient i)).toReal - d.stemLength i := by
  let branch := d.privateTree tree ambient i
  have hfinite' : RealTree.lengthMeasure X branch ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono fun _ hx => hx.1)
  have heq : branch \ indexedTreeSpan mark = branch \ d.stem i := by
    ext x
    constructor
    · exact fun h => ⟨h.1, fun hs => h.2 (d.stem_subset tree i hs)⟩
    · exact fun h => ⟨h.1, fun hf => h.2 ((d.privateTree_inter_hull tree hF i).subset ⟨h.1, hf⟩)⟩
  change (RealTree.lengthMeasure X (branch \ indexedTreeSpan mark)).toReal = _
  rw [heq, measureReal_diff_eq_sub_of_subset (d.stem_subset_privateTree tree hF i)
    (RealTree.measurableSet_segment _ _) hfinite']
  change _ - (RealTree.lengthMeasure X (segment (mark i) (d.site i))).toReal = _
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1),
    ENNReal.toReal_ofReal dist_nonneg]
  rfl

/-- Summing the lengths off the private stems never exceeds the length
off the marked hull in the whole ambient tree. -/
theorem sum_privateTree_off_length_le (tree : TreeMetric X) {ambient : Set X}
    (hT : IsCompact ambient) (hF : indexedTreeSpan mark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    (∑ i, ((RealTree.lengthMeasure X (d.privateTree tree ambient i)).toReal - d.stemLength i)) ≤
      (RealTree.lengthMeasure X ambient).toReal -
        (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal := by
  let μ := RealTree.lengthMeasure X
  let off (i : ι) := d.privateTree tree ambient i \ indexedTreeSpan mark
  have hFmeas := (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet
  have hmeas (i : ι) : MeasurableSet (off i) :=
    ((d.privateTree_isCompact tree hT i).isClosed.measurableSet).diff hFmeas
  have hdis : Pairwise (fun i j => Disjoint (off i) (off j)) :=
    fun _ _ h => (d.privateTree_pairwise_disjoint tree hsep h).mono sdiff_subset sdiff_subset
  have hsub : (⋃ i, off i) ⊆ ambient \ indexedTreeSpan mark :=
    iUnion_subset fun _ _ h => ⟨h.1.1, h.2⟩
  have hMeasure : (∑ i, μ (off i)) ≤ μ (ambient \ indexedTreeSpan mark) := calc
    _ = μ (⋃ i, off i) := by rw [measure_iUnion hdis hmeas, tsum_fintype]
    _ ≤ _ := measure_mono hsub
  have hfin : μ (ambient \ indexedTreeSpan mark) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)
  have hfin' (i : ι) : μ (off i) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono fun _ h => h.1.1)
  have hreal := ENNReal.toReal_mono hfin hMeasure
  rw [ENNReal.toReal_sum (fun i _ => hfin' i),
    measureReal_diff_eq_sub_of_subset hF hFmeas hfinite] at hreal
  simpa only [off, μ, d.privateTree_off_length tree hF hfinite] using hreal

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty ι] in
/-- The site balls clipped to the connecting span, with radii equal to
the stem deficits. -/
@[expose] noncomputable def siteBalls : Set X :=
  ⋃ i, closedBall (d.site i) (cap - d.stemLength i) ∩ d.connector

omit [Nonempty ι] in
/-- The site balls pay for at least twice the total deficit, so at most
`E-Z` of the connecting span lies outside all of them. -/
theorem connector_length_off_siteBalls_le (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    (RealTree.lengthMeasure X (d.connector \ d.siteBalls)).toReal ≤
      (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (Fintype.card ι : ℝ) * cap -
        ∑ i, (cap - d.stemLength i) := by
  let μ := RealTree.lengthMeasure X
  let z (i : ι) := cap - d.stemLength i
  let ball (i : ι) := closedBall (d.site i) (z i) ∩ d.connector
  have hz (i : ι) : 0 ≤ z i := sub_nonneg.mpr (d.stemLength_le i)
  have hdis : Pairwise (fun i j => Disjoint (ball i) (ball j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h := d.site_distance_gt_deficits tree hsep hij
    change z i + z j < dist (d.site i) (d.site j) at h
    linarith [mem_closedBall.mp hx.1, mem_closedBall.mp hy.1,
      dist_triangle (d.site i) x (d.site j), dist_comm (d.site i) x]
  have hlower (i : ι) : ENNReal.ofReal (2 * z i) ≤ μ (ball i) := by
    by_cases h : 0 < z i
    · obtain ⟨j, k, hji, hki, _, hs⟩ := d.short_site_between_other_sites tree hsep i (by
        change 0 < cap - d.stemLength i at h
        linarith)
      have hleft : z i ≤ dist (d.site i) (d.site j) := by
        have h : z i + z j < dist (d.site i) (d.site j) := d.site_distance_gt_deficits tree hsep hji.symm
        linarith [hz j]
      have hright : z i ≤ dist (d.site i) (d.site k) := by
        have h : z i + z k < dist (d.site i) (d.site k) := d.site_distance_gt_deficits tree hsep hki.symm
        linarith [hz k]
      exact lengthMeasure_ball_inter_ge_of_two_sides tree (indexedTreeSpan_convex tree d.site)
        (indexedTreeSpan_mark_mem d.site j) (indexedTreeSpan_mark_mem d.site k)
        (indexedTreeSpan_mark_mem d.site i) hs (hz i) hleft hright
    · have hzero : z i = 0 := le_antisymm (le_of_not_gt h) (hz i)
      simp [hzero]
  have hMeas (i : ι) : MeasurableSet (ball i) :=
    isClosed_closedBall.measurableSet.inter (indexedTreeSpan_isCompact tree d.site).isClosed.measurableSet
  have hsub : d.siteBalls ⊆ d.connector := iUnion_subset fun _ _ h => h.2
  have hKfin : μ d.connector ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree d.site
  have hfin : μ d.siteBalls ≠ ⊤ := ne_top_of_le_ne_top hKfin (measure_mono hsub)
  have hSum : (∑ i, ENNReal.ofReal (2 * z i)) ≤ μ d.siteBalls := calc
    _ ≤ ∑ i, μ (ball i) := Finset.sum_le_sum fun i _ => hlower i
    _ = _ := by
      change (∑ i, μ (ball i)) = μ (⋃ i, ball i)
      rw [measure_iUnion hdis hMeas, tsum_fintype]
  have hz' (i : ι) : 0 ≤ 2 * z i := by linarith [hz i]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hz' i)] at hSum
  have hSum' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (hSum.trans_eq (ENNReal.ofReal_toReal hfin).symm)
  rw [← Finset.mul_sum] at hSum'
  have hOther := measureReal_diff_eq_sub_of_subset hsub (MeasurableSet.iUnion hMeas) hKfin
  have hLen := d.connector_length_add_stems tree hsep
  have hZ : (∑ i, z i) = (Fintype.card ι : ℝ) * cap - (∑ i, d.stemLength i) := by
    simp [z, Finset.sum_sub_distrib, nsmul_eq_mul]
  change _ ≤ (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - _ - (∑ i, z i)
  rw [hOther]
  linarith

/-- The central graft length and the private tree lengths account for
all the length of the ambient tree. -/
theorem ambient_length_add_privateTrees (tree : TreeMetric X) {ambient : Set X}
    (hT : IsCompact ambient) (hF : indexedTreeSpan mark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) :
    (RealTree.lengthMeasure X ambient).toReal =
      (RealTree.lengthMeasure X (d.connectorWithGrafts tree ambient)).toReal +
        ∑ i, (RealTree.lengthMeasure X (d.privateTree tree ambient i)).toReal := by
  let μ := RealTree.lengthMeasure X
  let C := d.connectorWithGrafts tree ambient
  let P (i : ι) := d.privateTree tree ambient i
  have hmeas (i : ι) : MeasurableSet (P i) := (d.privateTree_isCompact tree hT i).isClosed.measurableSet
  have hUnion := measure_union_add_inter (μ := μ) C (MeasurableSet.iUnion hmeas)
  have hinter : μ (C ∩ ⋃ i, P i) = 0 := by
    have hsub : C ∩ ⋃ i, P i ⊆ ⋃ i, ({d.site i} : Set X) := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      have h : x ∈ C ∩ P i := ⟨hx, hi⟩
      change x ∈ d.connectorWithGrafts tree ambient ∩ d.privateTree tree ambient i at h
      rw [d.connectorWithGrafts_inter_privateTree tree hF hsep i] at h
      exact mem_iUnion_of_mem i h
    exact measure_mono_null hsub (measure_iUnion_null fun i => skeletal_length_singleton tree (d.site i))
  rw [← d.ambient_eq_connectorWithGrafts_union_privateTrees tree hsep, hinter, add_zero,
    measure_iUnion (d.privateTree_pairwise_disjoint tree hsep) hmeas, tsum_fintype] at hUnion
  have hCfin : μ C ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono fun _ h => h.1)
  have hPfin (i : ι) : μ (P i) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono fun _ h => h.1)
  have hsum : (∑ i, μ (P i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hPfin i
  rw [hUnion, ENNReal.toReal_add hCfin hsum, ENNReal.toReal_sum fun i _ => hPfin i]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem segment_mem_from_root_to_one_side (tree : RealTree.FourPoint X)
    {a b q root : X} (hq : q ∈ segment a b) : q ∈ segment root a ∨ q ∈ segment root b := by
  have hf := tree root q a b
  have hseg := mem_segment_iff.mp hq
  rcases le_max_iff.mp hf with h | h
  · left
    exact mem_segment_iff.mpr (le_antisymm (by linarith [dist_comm a q]) (dist_triangle _ _ _))
  · right
    exact mem_segment_iff.mpr (le_antisymm (by linarith [dist_comm a q]) (dist_triangle _ _ _))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem exists_leaf_along_descendants (tree : RealTree.FourPoint X) {S : Set X}
    (hS : IsCompact S) {root x : X} (hx : x ∈ S) :
    ∃ y ∈ leaves S, x ∈ segment root y := by
  have hD : IsCompact (descendants S root x) :=
    hS.of_isClosed_subset (isClosed_descendants hS.isClosed root x) descendants_subset
  have hxD : x ∈ descendants S root x := ⟨hx, RealTree.right_mem_segment _ _⟩
  obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn ⟨x, hxD⟩
    ((continuous_const (y := root)).dist continuous_id).continuousOn
  refine ⟨y, ⟨hy.1, ?_⟩, hy.2⟩
  intro a ha b hb hyp
  rcases segment_mem_from_root_to_one_side tree (root := root) hyp with h | h
  · left
    have haD : a ∈ descendants S root x := ⟨ha, mem_segment_trans_left hy.2 h⟩
    have hdist : dist root a ≤ dist root y := hmax haD
    exact dist_le_zero.mp (by linarith [mem_segment_iff.mp h])
  · right
    have hbD : b ∈ descendants S root x := ⟨hb, mem_segment_trans_left hy.2 h⟩
    have hdist : dist root b ≤ dist root y := hmax hbD
    exact dist_le_zero.mp (by linarith [mem_segment_iff.mp h])

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem gate_formula_extend_outwards (tree : RealTree.FourPoint X) {p q x y : X}
    (hx : p ≠ x) (hxy : x ∈ segment p y) (hq : dist x q = dist x p + dist p q) :
    dist y q = dist y p + dist p q := by
  have hf := tree q x y p
  have hs := mem_segment_iff.mp hxy
  rw [dist_comm q x, dist_comm x p, dist_comm y p] at hf
  rcases le_max_iff.mp hf with h | h
  · exact le_antisymm (dist_triangle _ _ _) (by
      linarith [dist_comm q y, dist_comm x p, dist_comm y p, dist_comm p y])
  · exfalso
    linarith [dist_pos.mpr hx, dist_comm x p, dist_comm q p]

omit [MeasurableSpace X] [BorelSpace X] [Nonempty ι] in
private theorem indexedTreeSpan_update_eq (tree : TreeMetric X) (mark : ι → X)
    (i : ι) {x p : X}
    (hp : p ∈ otherTreeSpan mark i)
    (hgate : ∀ q ∈ otherTreeSpan mark i, dist x q = dist x p + dist p q) :
    indexedTreeSpan (Function.update mark i x) = otherTreeSpan mark i ∪ segment p x := by
  let upd := Function.update mark i x
  let left := otherTreeSpan mark i
  let others (j : {j : ι // j ≠ i}) := mark j.val
  have hsub : left ⊆ indexedTreeSpan upd := by
    apply indexedTreeSpan_mono (p := others)
    rintro _ ⟨j, rfl⟩
    exact ⟨j.val, Function.update_of_ne j.property _ _⟩
  have hp' : p ∈ indexedTreeSpan upd := hsub hp
  have hx' : x ∈ indexedTreeSpan upd := by
    simpa only [upd, Function.update_self] using indexedTreeSpan_mark_mem upd i
  have hcross (j : ι) (hj : j ≠ i) : segment x (mark j) ⊆ left ∪ segment p x := by
    have hmem : mark j ∈ left := otherTreeSpan_mem_mark mark hj
    rw [segment_eq_union_of_mem tree.1 (mem_segment_iff.mpr (hgate _ hmem).symm)]
    rw [RealTree.segment_comm x p]
    exact union_subset subset_union_right
      ((indexedTreeSpan_convex tree others p hp (mark j) hmem).trans subset_union_left)
  change indexedTreeSpan upd = left ∪ _
  refine Subset.antisymm (fun y hy => ?_) (union_subset hsub (indexedTreeSpan_convex tree upd p hp' x hx'))
  obtain ⟨j, k, hy⟩ := (mem_indexedTreeSpan_iff _ _).mp hy
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp only [upd, Function.update_self, segment_self_eq_singleton, mem_singleton_iff] at hy
      rw [hy]
      exact Or.inr (RealTree.right_mem_segment _ _)
    · simp only [upd, Function.update_self, Function.update_of_ne hk] at hy
      exact hcross _ hk hy
  · by_cases hk : k = i
    · subst k
      simp only [upd, Function.update_self, Function.update_of_ne hj] at hy
      rw [RealTree.segment_comm] at hy
      exact hcross _ hj hy
    · simp only [upd, Function.update_of_ne hj, Function.update_of_ne hk] at hy
      exact Or.inl ((mem_indexedTreeSpan_iff _ _).mpr ⟨⟨j, hj⟩, ⟨k, hk⟩, hy⟩)

omit [Nonempty ι] in
private theorem indexedTreeSpan_update_length (tree : TreeMetric X) (mark : ι → X)
    (i : ι) {x p : X} (hp : p ∈ otherTreeSpan mark i)
    (hgate : ∀ q ∈ otherTreeSpan mark i, dist x q = dist x p + dist p q) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update mark i x))).toReal =
      (RealTree.lengthMeasure X (otherTreeSpan mark i)).toReal + dist p x := by
  let left := otherTreeSpan mark i
  let μ := RealTree.lengthMeasure X
  have hinter : left ∩ segment p x = {p} := by
    apply Subset.antisymm
    · rintro y ⟨hy, hseg⟩
      have h := mem_segment_iff.mp hseg
      have he := hgate y hy
      exact mem_singleton_iff.mpr (dist_le_zero.mp (by
        linarith [dist_comm y x, dist_comm p x, dist_comm y p]))
    · rintro _ rfl
      exact ⟨hp, RealTree.left_mem_segment _ _⟩
  have h := measure_union_add_inter (μ := μ) left (RealTree.measurableSet_segment p x)
  rw [hinter, skeletal_length_singleton tree, add_zero,
    RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree p x).1)] at h
  have hpF : μ left ≠ ⊤ :=
    indexedTreeSpan_lengthMeasure_ne_top tree (fun j : {j : ι // j ≠ i} => mark j.val)
  rw [indexedTreeSpan_update_eq tree mark i hp hgate, h, ENNReal.toReal_add hpF ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal dist_nonneg]

omit [MeasurableSpace X] [BorelSpace X] [Nonempty ι] in
/-- The marked hull acquires the path to one mark by joining it at the
gate in the hull of the other marks. -/
theorem hull_eq_otherTreeSpan_union_gate_segment (tree : TreeMetric X) (i : ι) :
    indexedTreeSpan mark = otherTreeSpan mark i ∪ segment (d.gate i) (mark i) := by
  simpa only [Function.update_eq_self] using
    indexedTreeSpan_update_eq tree mark i (d.gate_mem i) (d.gate_dist i)

omit [MeasurableSpace X] [BorelSpace X] [Nonempty ι] in
/-- With a positive cap, exactly the internal marks have zero stems. -/
theorem stem_zero_iff_internal (tree : TreeMetric X) (hcap : 0 < cap)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (i : ι) :
    d.stemLength i = 0 ↔ mark i ∉ leaves (indexedTreeSpan mark) := by
  have hlo : d.stemLength i = min cap (dist (mark i) (d.gate i)) := d.site_dist i
  constructor
  · intro hzero hleaf
    have hd : dist (mark i) (d.gate i) = 0 := by
      rw [hzero] at hlo
      rcases le_total cap (dist (mark i) (d.gate i)) with h | h
      · rw [min_eq_left h] at hlo
        linarith
      · simpa only [min_eq_right h] using hlo.symm
    have hOther : mark i ∈ otherTreeSpan mark i := (dist_eq_zero.mp hd).symm ▸ d.gate_mem i
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, h⟩ := (mem_indexedTreeSpan_iff _ _).mp hOther
    rcases hleaf.2 _ (indexedTreeSpan_mark_mem mark j) _ (indexedTreeSpan_mark_mem mark k) h with he | he
    · have h' := hsep i j hj.symm
      rw [he, dist_self] at h'
      linarith
    · have h' := hsep i k hk.symm
      rw [he, dist_self] at h'
      linarith
  · intro h
    by_contra hzero
    have hgatePos : 0 < dist (mark i) (d.gate i) := by
      apply lt_of_le_of_ne dist_nonneg
      intro he
      exact hzero (by simp [hlo, ← he, hcap.le])
    refine h ⟨indexedTreeSpan_mark_mem mark i, ?_⟩
    intro a ha b hb hyp
    by_contra! hne
    let t := min (dist (mark i) (d.gate i)) (min (dist (mark i) a) (dist (mark i) b)) / 2
    have ht₀ : 0 < t := by
      dsimp only [t]
      exact half_pos (lt_min hgatePos (lt_min (dist_pos.mpr hne.1) (dist_pos.mpr hne.2)))
    have ht (r : X) (hr : min (dist (mark i) (d.gate i))
        (min (dist (mark i) a) (dist (mark i) b)) ≤ dist (mark i) r) :
        t ≤ dist (mark i) r := by
      dsimp only [t]
      linarith [dist_nonneg (x := mark i) (y := r)]
    obtain ⟨γ, hγ⟩ := ((treeMetric_iff _).mp tree (mark i) (d.gate i)).1
    have htime : t ∈ Icc 0 (dist (mark i) (d.gate i)) := ⟨ht₀.le, ht _ (min_le_left _ _)⟩
    let q := γ t
    have hqd : dist (mark i) q = t := hγ.dist_left htime
    have hq : q ∈ segment (mark i) (d.gate i) := by
      change γ t ∈ _
      rw [RealTree.segment_eq_image tree.1 hγ]
      exact ⟨t, htime, rfl⟩
    have toward (r : X) (hr : r ∈ indexedTreeSpan mark) (htr : t ≤ dist (mark i) r) :
        q ∈ segment (mark i) r := by
      rw [d.hull_eq_otherTreeSpan_union_gate_segment tree i] at hr
      rcases hr with hr | hr
      · exact mem_segment_trans_left hq (mem_segment_iff.mpr (d.gate_dist i r hr).symm)
      · rw [RealTree.segment_comm] at hr
        have hrq := mem_segment_of_dist_le tree.1 hq hr (hqd.symm ▸ htr)
        apply mem_segment_iff.mpr
        linarith [mem_segment_iff.mp hq, mem_segment_iff.mp hr, mem_segment_iff.mp hrq]
    have hqa := mem_segment_iff.mp (toward a ha (ht _ ((min_le_right _ _).trans (min_le_left _ _))))
    have hqb := mem_segment_iff.mp (toward b hb (ht _ ((min_le_right _ _).trans (min_le_right _ _))))
    linarith [dist_triangle a q b, dist_comm a (mark i), dist_comm a q]

omit [MeasurableSpace X] [BorelSpace X] [Nonempty ι] in
/-- The path from a mark encounters no branch point before its gate. -/
theorem not_branching_before_gate (tree : TreeMetric X) (i : ι) {x : X}
    (hx : x ∈ segment (mark i) (d.gate i)) (hne : x ≠ d.gate i) :
    ¬ BranchingAt (indexedTreeSpan mark) x := by
  intro hb
  rw [d.hull_eq_otherTreeSpan_union_gate_segment tree i] at hb
  have hg (q : X) (hq : q ∈ otherTreeSpan mark i) : d.gate i ∈ segment (mark i) q :=
    mem_segment_iff.mpr (d.gate_dist i q hq).symm
  rcases branchingAt_union_segment tree.1 (d.gate_mem i) hg hb with he | hOther
  · exact hne he
  · have hh := d.gate_dist i x hOther.1
    exact hne (dist_le_zero.mp (by linarith [mem_segment_iff.mp hx, dist_comm (d.gate i) x]))

omit [MeasurableSpace X] [BorelSpace X] [Nonempty ι] in
/-- A nonzero stem stopping before the cap reaches the first branch point. -/
theorem short_positive_site_is_branch (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    (i : ι) (hpos : 0 < d.stemLength i) (hshort : d.stemLength i < cap) :
    BranchingAt (indexedTreeSpan mark) (d.site i) := by
  obtain ⟨j, k, hji, hki, _, hs⟩ := d.short_site_between_other_sites tree hsep i hshort
  have hneJ : d.site j ≠ d.site i := by
    have h := d.site_distance_gt_deficits tree hsep hji
    intro he
    rw [he, dist_self] at h
    linarith [d.stemLength_le j, d.stemLength_le i]
  have hneK : d.site k ≠ d.site i := by
    have h := d.site_distance_gt_deficits tree hsep hki
    intro he
    rw [he, dist_self] at h
    linarith [d.stemLength_le k, d.stemLength_le i]
  exact ⟨d.site_mem tree i, mark i, indexedTreeSpan_mark_mem mark i,
    d.site j, d.site_mem tree j, d.site k, d.site_mem tree k, dist_pos.mp hpos, hneJ, hneK,
    openTreeDirection_ne_of_opposite (d.site_mem_segment_to_site tree hsep hji.symm).1 hneJ,
    openTreeDirection_ne_of_opposite hs hneK,
    openTreeDirection_ne_of_opposite (d.site_mem_segment_to_site tree hsep hki.symm).1 hneK⟩

/-- Length-maximizing separated marks have no longer private branch,
and every leaf of their marked hull is already a leaf of the ambient tree.
It suffices that none of the admissible single-mark replacements by the
given candidate leaves can increase the marked hull length. -/
theorem privateTree_height_and_leaf_subset_of_maximal (tree : TreeMetric X)
    {ambient candidates : Set X} (hT : IsCompact ambient)
    (hF : indexedTreeSpan mark ⊆ ambient) (hCandidates : leaves ambient ⊆ candidates)
    (hcap : 0 ≤ cap) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * cap < dist (Function.update mark i y j) (Function.update mark i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update mark i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal) :
    (∀ i x, x ∈ d.privateTree tree ambient i → dist (d.site i) x ≤ d.stemLength i) ∧
      leaves (indexedTreeSpan mark) ⊆ leaves ambient := by
  have forbid (i : ι) (x : X) (hx : x ∈ ambient)
      (hlong : dist (mark i) (d.gate i) < dist x (d.gate i))
      (hgateX : ∀ q ∈ otherTreeSpan mark i, dist x q = dist x (d.gate i) + dist (d.gate i) q) :
      False := by
    obtain ⟨y, hy, hxPath⟩ := exists_leaf_along_descendants tree.1 hT (root := d.gate i) hx
    have hdistY : dist (mark i) (d.gate i) < dist y (d.gate i) := by
      linarith [mem_segment_iff.mp hxPath, dist_comm (d.gate i) y, dist_comm (d.gate i) x,
        dist_nonneg (x := x) (y := y)]
    have hne : d.gate i ≠ x := (dist_pos.mp (lt_of_le_of_lt dist_nonneg hlong)).symm
    have hgateY (q : X) (hq : q ∈ otherTreeSpan mark i) :
        dist y q = dist y (d.gate i) + dist (d.gate i) q :=
      gate_formula_extend_outwards tree.1 hne hxPath (hgateX q hq)
    have hlonger (j : ι) (hj : j ≠ i) : dist (mark i) (mark j) < dist y (mark j) := by
      have hq := otherTreeSpan_mem_mark mark hj
      linarith [d.gate_dist i (mark j) hq, hgateY _ hq]
    have hsep' (j k : ι) (hjk : j ≠ k) :
        2 * cap < dist (Function.update mark i y j) (Function.update mark i y k) := by
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, Function.update_of_ne hjk.symm]
        exact (hsep i k hjk).trans (hlonger k hjk.symm)
      · by_cases hk : k = i
        · subst k
          rw [Function.update_of_ne hj, Function.update_self, dist_comm (mark j) y]
          exact (hsep i j (fun h => hj h.symm)).trans (hlonger j hj)
        · rw [Function.update_of_ne hj, Function.update_of_ne hk]
          exact hsep j k hjk
    have hNew := indexedTreeSpan_update_length tree mark i (d.gate_mem i) hgateY
    have hOld := indexedTreeSpan_update_length tree mark i (d.gate_mem i) (d.gate_dist i)
    rw [Function.update_eq_self] at hOld
    have hnot := hmax i y (hCandidates hy) hsep'
    linarith [dist_comm (mark i) (d.gate i), dist_comm y (d.gate i)]
  refine ⟨?_, ?_⟩
  · intro i x hx
    by_contra! hlong
    let p := markedTreeProjection tree mark x
    have hp : p ∈ segment (mark i) (d.site i) := hx.2.1
    have hpGate : p ∈ segment (mark i) (d.gate i) := mem_segment_trans_left hp (d.site_between i)
    have hSite := markedTreeProjection_dist tree mark x (d.site_mem tree i)
    have hGate := markedTreeProjection_dist tree mark x (otherTreeSpan_subset mark i (d.gate_mem i))
    have hDist : dist (mark i) (d.gate i) < dist x (d.gate i) := by
      change dist (mark i) (d.site i) < dist (d.site i) x at hlong
      rw [dist_comm (d.site i) x] at hlong
      linarith [mem_segment_iff.mp hp, mem_segment_iff.mp hpGate]
    apply forbid i x hx.1 hDist
    intro q hq
    have hmarkGate : d.gate i ∈ segment (mark i) q := mem_segment_iff.mpr (d.gate_dist i q hq).symm
    have hgate : d.gate i ∈ segment p q := mem_segment_trans_right hpGate hmarkGate
    linarith [mem_segment_iff.mp hgate,
      markedTreeProjection_dist tree mark x (otherTreeSpan_subset mark i hq)]
  · intro x hx
    have hm : x ∈ Set.range mark := by
      obtain ⟨i, j, hxSpan⟩ := (mem_indexedTreeSpan_iff _ _).mp hx.1
      rcases hx.2 _ (indexedTreeSpan_mark_mem mark i) _ (indexedTreeSpan_mark_mem mark j) hxSpan with h | h
      · exact ⟨i, h.symm⟩
      · exact ⟨j, h.symm⟩
    obtain ⟨i, rfl⟩ := hm
    have hMarkNotOther : mark i ∉ otherTreeSpan mark i := by
      intro h
      obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, h⟩ := (mem_indexedTreeSpan_iff _ _).mp h
      rcases hx.2 _ (indexedTreeSpan_mark_mem mark j) _ (indexedTreeSpan_mark_mem mark k) h with he | he
      · have hs := hsep i j hj.symm
        rw [he, dist_self] at hs
        linarith
      · have hs := hsep i k hk.symm
        rw [he, dist_self] at hs
        linarith
    have hne : d.gate i ≠ mark i := fun h => hMarkNotOther (h ▸ d.gate_mem i)
    have side (y : X) (hy : y ∈ ambient) (hp : mark i ∈ segment (d.gate i) y) :
        mark i = y := by
      by_contra he
      have hDist : dist (mark i) (d.gate i) < dist y (d.gate i) := by
        linarith [mem_segment_iff.mp hp, dist_pos.mpr he,
          dist_comm (d.gate i) (mark i), dist_comm (d.gate i) y]
      exact forbid i y hy hDist
        (fun q hq => gate_formula_extend_outwards tree.1 hne hp (d.gate_dist i q hq))
    refine ⟨hF hx.1, fun a ha b hb hab => ?_⟩
    exact (segment_mem_from_root_to_one_side tree.1 (root := d.gate i) hab).imp
      (side a ha) (side b hb)

end CappedTerminalSites

/-- In a compact real tree, the hull of any finite sample above depth
`p` uses at most the last `L-p+b` of a deepest path and at most
`b` off that path, giving the remainder estimate (6.2). -/
theorem lengthLE_points_above_depth (tree : TreeMetric X) {ambient : Set X}
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    {root tip : X} (hroot : root ∈ ambient) (htip : tip ∈ ambient)
    (hdeep : ∀ x ∈ ambient, dist root x ≤ dist root tip)
    {p b : ℝ} (hb : 0 ≤ b)
    (hoff : RealTree.lengthMeasure X (ambient \ segment root tip) ≤ ENNReal.ofReal b) :
    LengthLE {x ∈ ambient | p < dist root x} (dist root tip - p + 2 * b) := by
  intro n sample hs
  let μ := RealTree.lengthMeasure X
  let path := segment root tip
  let L := dist root tip
  have hL : 0 ≤ L := dist_nonneg
  have hpL : p ≤ L := ((hs 0).2.le.trans (hdeep _ (hs 0).1))
  have hpathComp : IsCompact path := compact_metricSegment tree root tip
  have hpathNe : path.Nonempty := ⟨root, RealTree.left_mem_segment _ _⟩
  have hpathConv : ∀ a ∈ path, ∀ b ∈ path, segment a b ⊆ path :=
    fun _ ha _ hb => segment_subset_of_endpoints_in_segment tree ha hb
  let π := treeProjection tree hpathComp hpathNe hpathConv
  have hproj_mem (x : X) : π x ∈ path := treeProjection_mem tree hpathComp hpathNe hpathConv x
  have hgate (x : X) {q : X} (hq : q ∈ path) : dist x q = dist x (π x) + dist (π x) q :=
    dist_eq_dist_treeProjection_add_dist tree hpathComp hpathNe hpathConv hq
  have hfix (x : X) (hx : x ∈ path) : π x = x := by
    have h := hgate x hx
    rw [dist_self] at h
    exact dist_le_zero.mp (by linarith [dist_nonneg (x := x) (y := π x)])
  have hproj_bound (x : X) (hx : x ∈ ambient) : dist x (π x) ≤ b := by
    have hπ := hconv root hroot tip htip (hproj_mem x)
    have hsub : segment (π x) x \ ({π x} : Set X) ⊆ ambient \ path := by
      intro y hy
      refine ⟨hconv _ hπ x hx hy.1, fun h => ?_⟩
      have h₁ := hgate x h
      have h₂ := mem_segment_iff.mp hy.1
      have heq : y = π x := by
        apply dist_le_zero.mp
        rw [dist_comm y (π x)]
        linarith [dist_comm y x, dist_comm (π x) x]
      exact hy.2 (mem_singleton_iff.mpr heq)
    have hnull : μ (segment (π x) x \ (segment (π x) x \ {π x})) = 0 :=
      measure_mono_null (by intro y hy; by_contra h; exact hy.2 ⟨hy.1, h⟩)
        (skeletal_length_singleton tree (π x))
    have heq := measure_eq_measure_of_null_sdiff (μ := μ)
      (Set.sdiff_subset : segment (π x) x \ ({π x} : Set X) ⊆ segment (π x) x) hnull
    have hle := (measure_mono (μ := μ) hsub).trans hoff
    rw [heq, RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree (π x) x).1)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp (by rwa [dist_comm (π x) x] at hle)
  let θ := max 0 (p - b)
  have hθ : θ ∈ Icc 0 L := ⟨le_max_left _ _, max_le hL (by linarith)⟩
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff _).mp tree root tip).1
  let cut := γ θ
  have hcut : cut ∈ path := by
    change γ θ ∈ segment root tip
    rw [RealTree.segment_eq_image tree.1 hγ]
    exact ⟨θ, hθ, rfl⟩
  have hcutDepth : dist root cut = θ := hγ.dist_left hθ
  have hprojected_tail (i : Fin (n + 1)) : π (sample i) ∈ segment cut tip := by
    have hdist := hgate (sample i) (RealTree.left_mem_segment root tip)
    have hbound := hproj_bound (sample i) (hs i).1
    have hdepth : p < dist root (sample i) := (hs i).2
    rw [dist_comm (sample i) root, dist_comm (π (sample i)) root] at hdist
    have hθi : θ ≤ dist root (π (sample i)) := max_le dist_nonneg (by linarith)
    exact mem_segment_of_dist_le tree.1 hcut (hproj_mem _) (hcutDepth.symm ▸ hθi)
  have hcover : span sample ⊆ segment cut tip ∪ (ambient \ path) := by
    intro x hx
    change x ∈ RealTree.span sample at hx
    simp only [RealTree.span, mem_iUnion] at hx
    obtain ⟨i, j, hx⟩ := hx
    by_cases hw : x ∈ path
    · have hsegment := treeProjection_segment_mem tree hpathComp hpathNe hpathConv hx
      have hx' : π x ∈ segment cut tip :=
        segment_subset_of_endpoints_in_segment tree (hprojected_tail i) (hprojected_tail j) hsegment
      rw [hfix x hw] at hx'
      exact Or.inl hx'
    · exact Or.inr ⟨hconv _ (hs i).1 _ (hs j).1 hx, hw⟩
  have hcutDist : dist cut tip = L - θ := hγ.dist_right hθ
  have hmeasure : μ (span sample) ≤ ENNReal.ofReal (L - p + 2 * b) := calc
    _ ≤ μ (segment cut tip ∪ (ambient \ path)) := measure_mono hcover
    _ ≤ μ (segment cut tip) + μ (ambient \ path) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (L - θ) + ENNReal.ofReal b := by
      rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree cut tip).1), hcutDist]
      exact add_le_add_right hoff _
    _ = ENNReal.ofReal (L - θ + b) := (ENNReal.ofReal_add (sub_nonneg.mpr hθ.2) hb).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [show p - b ≤ θ from le_max_right _ _])
  change RealTree.lengthMeasure X (span sample) ≤ _ at hmeasure
  rw [length_span tree sample] at hmeasure
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hmeasure

end Length

end Burning

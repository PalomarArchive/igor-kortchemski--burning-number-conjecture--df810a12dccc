module

public import Burning.Geometry.CutSavings
public import Burning.Geometry.TrimmedComponents

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal BigOperators

variable {X : Type*} [MetricSpace X]

/-- The open component of `S \ closedBall o u` based at `y`. -/
def exteriorComponent (S : Set X) (o : X) (u : ℝ) (y : X) : Set X :=
  connectedComponentIn (S \ Metric.closedBall o u) y

/-- Distance is affine along a nested pair of real-tree segments. -/
private theorem dist_eq_add_of_nested_segments (h4 : RealTree.FourPoint X) {o y z w : X}
    (hz : z ∈ segment o y) (hw : w ∈ segment z y) :
    dist o w = dist o z + dist z w := by
  have hmem : w ∈ segment o y :=
    segment_closed_under_segments h4 hz (RealTree.right_mem_segment o y) hw
  rw [mem_segment_iff] at hz hw hmem
  linarith

/-- A closed radial shell segment on the arm from `o` to `y`. -/
theorem exists_radial_shell_segment [CompactSpace X] (tree : TreeMetric X)
    {S : Set X} {o y : X} {u a : ℝ}
    (hconv : ∀ x ∈ S, ∀ z ∈ S, segment x z ⊆ S)
    (ho : o ∈ S) (hy : y ∈ S) (hu : 0 ≤ u) (ha : 0 < a)
    (hfar : u + 4 * a < dist o y) :
    ∃ p q : X, p ∈ segment o y ∧ q ∈ segment o y ∧
      dist o p = u ∧ dist o q = u + 4 * a ∧ dist p q = 4 * a ∧
      p ∈ segment o q ∧ segment p q ⊆ S ∩ Metric.closedBall o (u + 4 * a) ∧
      (segment p q ∩ Metric.closedBall o u).Finite := by
  have hua : u + 4 * a ≤ dist o y := hfar.le
  obtain ⟨p, hp, hop, hpy⟩ := exists_point_on_segment_at_dist tree hu (by linarith : u ≤ dist o y)
  obtain ⟨q, hq, hoq, hqy⟩ := exists_point_on_segment_at_dist tree
    (by positivity : 0 ≤ u + 4 * a) hua
  have hpqmem : p ∈ segment o q := by
    apply mem_prefix_segment tree.1 hp hq
    rw [hop, hoq]
    linarith
  have hpq : dist p q = 4 * a := by
    rw [mem_segment_iff] at hpqmem
    linarith
  have hrad (z : X) (hz : z ∈ segment p q) : dist o z = u + dist p z := by
    have heq := dist_eq_add_of_nested_segments tree.1 hpqmem hz
    rw [hop] at heq
    exact heq
  have hqS : q ∈ S := hconv o ho y hy hq
  have hpS : p ∈ S := hconv o ho y hy hp
  have hball : segment p q ⊆ Metric.closedBall o (u + 4 * a) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_comm z o]
    have hz' : z ∈ segment o q :=
      segment_closed_under_segments tree.1 hpqmem (RealTree.right_mem_segment o q) hz
    rw [mem_segment_iff] at hz'
    linarith [hoq, dist_nonneg (x := z) (y := q)]
  refine ⟨p, q, hp, hq, hop, hoq, hpq, hpqmem,
    subset_inter (hconv p hpS q hqS) hball, Set.Finite.subset (Set.finite_singleton p) ?_⟩
  rintro z ⟨hz, huz⟩
  have hzrad := hrad z hz
  rw [Metric.mem_closedBall, dist_comm z o] at huz
  have hzp : dist p z = 0 := by linarith [dist_nonneg (x := p) (y := z)]
  simpa only [Set.mem_singleton_iff] using (dist_eq_zero.mp hzp).symm

/-- A point at positive radius on the segment `z y` is in the same exterior
component as `y`. -/
private theorem mem_exteriorComponent_of_root_segment [CompactSpace X]
    (tree : TreeMetric X) {S : Set X} {o y z : X} {u : ℝ}
    (hconv : ∀ x ∈ S, ∀ w ∈ S, segment x w ⊆ S)
    (hy : y ∈ S) (hz : z ∈ S) (hzy : z ∈ segment o y) (hu : u < dist o z) :
    z ∈ exteriorComponent S o u y := by
  apply (isPreconnected_segment tree y z).subset_connectedComponentIn
    (RealTree.left_mem_segment y z) ?_ (RealTree.right_mem_segment y z)
  intro w hw
  have hw' : w ∈ segment z y := by rwa [segment_comm] at hw
  have hwS : w ∈ S := hconv z hz y hy hw'
  have hwrad := dist_eq_add_of_nested_segments tree.1 hzy hw'
  refine ⟨hwS, ?_⟩
  rw [Metric.mem_closedBall, dist_comm w o]
  linarith [dist_nonneg (x := z) (y := w)]

/-- Finite retained exterior directions supply essentially disjoint length-`4a`
shell arcs. At the two radii, `V` is skeletal length in the finite subtree. -/
theorem exists_shellArcs_and_growth [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι] (tree : TreeMetric X)
    {S : Set X} (hS : IsClosed S) (hfinite : RealTree.lengthMeasure X S ≠ ⊤)
    (hconv : ∀ x ∈ S, ∀ z ∈ S, segment x z ⊆ S)
    {o : X} (ho : o ∈ S) (y : ι → X) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (hy : ∀ i, y i ∈ S) (hfar : ∀ i, u + 4 * a < dist o (y i))
    (hcomponents : ∀ i j, i ≠ j → exteriorComponent S o u (y i) ≠
      exteriorComponent S o u (y j)) :
    ∃ p q : ι → X,
      (∀ i, p i ∈ segment o (y i)) ∧ (∀ i, q i ∈ segment o (y i)) ∧
      (∀ i, dist o (p i) = u) ∧ (∀ i, dist o (q i) = u + 4 * a) ∧
      (∀ i, dist (p i) (q i) = 4 * a) ∧
      (∀ i, segment (p i) (q i) ⊆ S ∩ Metric.closedBall o (u + 4 * a)) ∧
      (∀ i, (segment (p i) (q i) ∩ Metric.closedBall o u).Finite) ∧
      (∀ i j, i ≠ j → (segment (p i) (q i) ∩ segment (p j) (q j)).Finite) ∧
      4 * a * (Fintype.card ι : ℝ) ≤
        (RealTree.lengthMeasure X (S ∩ Metric.closedBall o (u + 4 * a))).toReal -
        (RealTree.lengthMeasure X (S ∩ Metric.closedBall o u)).toReal := by
  classical
  let μ := RealTree.lengthMeasure X
  choose p q hp hq hop hoq hpq hpqo hArc hcentral using fun i ↦
    exists_radial_shell_segment tree hconv ho (hy i) hu ha (hfar i)
  have hArcMem (i : ι) {z : X} (hz : z ∈ segment (p i) (q i)) (hzu : u < dist o z) :
      z ∈ exteriorComponent S o u (y i) := by
    apply mem_exteriorComponent_of_root_segment tree hconv (hy i) (hArc i hz).1 ?_ hzu
    exact segment_closed_under_segments tree.1 (hp i) (hq i) hz
  have hpair (i j : ι) (hij : i ≠ j) :
      (segment (p i) (q i) ∩ segment (p j) (q j)).Finite := by
    apply Set.Finite.subset ((Set.finite_singleton (p j)).insert (p i))
    rintro z ⟨hzi, hzj⟩
    by_cases hzu : u < dist o z
    · exact (hcomponents i j hij (connectedComponentIn_eq (hArcMem i hzi hzu) |>.trans
        (connectedComponentIn_eq (hArcMem j hzj hzu)).symm)).elim
    · have hri := dist_eq_add_of_nested_segments tree.1 (hpqo i) hzi
      have hrj := dist_eq_add_of_nested_segments tree.1 (hpqo j) hzj
      rw [hop i] at hri
      rw [hop j] at hrj
      have hzi0 : dist (p i) z = 0 := by linarith [dist_nonneg (x := p i) (y := z)]
      have hzj0 : dist (p j) z = 0 := by linarith [dist_nonneg (x := p j) (y := z)]
      simp [dist_eq_zero.mp hzi0, dist_eq_zero.mp hzj0]
  let small := S ∩ Metric.closedBall o u
  let big := S ∩ Metric.closedBall o (u + 4 * a)
  let A : ι → Set X := fun i ↦ segment (p i) (q i)
  let P : Option ι → Set X := fun j ↦ match j with
    | none => small
    | some i => A i
  have hsmall : MeasurableSet small := hS.measurableSet.inter isClosed_closedBall.measurableSet
  have hAmeas (i : ι) : MeasurableSet (A i) := RealTree.measurableSet_segment _ _
  have hPmeas (j : Option ι) : MeasurableSet (P j) := by
    rcases j with _ | i
    · exact hsmall
    · exact hAmeas i
  have hPpair (i j : Option ι) (hij : i ≠ j) : (P i ∩ P j).Finite := by
    rcases i with _ | i <;> rcases j with _ | j
    · exact (hij rfl).elim
    · apply (hcentral j).subset
      rintro z ⟨⟨_, hzball⟩, hzarc⟩
      exact ⟨hzarc, hzball⟩
    · apply (hcentral i).subset
      rintro z ⟨hzarc, _, hzball⟩
      exact ⟨hzarc, hzball⟩
    · exact hpair i j (fun he ↦ hij (congrArg some he))
  have hPsub (j : Option ι) : P j ⊆ big := by
    rcases j with _ | i
    · intro z hz
      refine ⟨hz.1, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz.2).trans ?_)⟩
      linarith
    · exact hArc i
  have hPfin (j : Option ι) : μ (P j) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono ((hPsub j).trans inter_subset_left))
  have hbigfin : μ big ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono inter_subset_left)
  have hAmeasure (i : ι) : μ (A i) = ENNReal.ofReal (4 * a) := by
    change μ (segment (p i) (q i)) = _
    rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff X).mp tree) (p i) (q i)).1,
      hpq i]
  have hUnionSub : (⋃ j, P j) ⊆ big := iUnion_subset hPsub
  have hsum := congrArg ENNReal.toReal (lengthMeasure_iUnion_sum_of_finite_inter P hPmeas hPpair)
  rw [ENNReal.toReal_sum (fun j _ ↦ hPfin j), Fintype.sum_option] at hsum
  simp only [P] at hsum
  have hmeasure : (μ small).toReal + ∑ i : ι, (μ (A i)).toReal ≤ (μ big).toReal := by
    rw [← hsum]
    exact ENNReal.toReal_mono hbigfin (measure_mono hUnionSub)
  simp_rw [hAmeasure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * a)] at hmeasure
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmeasure
  refine ⟨p, q, hp, hq, hop, hoq, hpq, hArc, hcentral, hpair, ?_⟩
  dsimp only [small, big, μ] at hmeasure
  nlinarith

/-- Finite-span version of `exists_shellArcs_and_growth`: compactness,
convexity, and finiteness are discharged from the finite presentation. -/
theorem finiteSpan_shellArcs_and_growth [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι] (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    {S : Set X} (hspan : S = span sample) {o : X} (ho : o ∈ S)
    (y : ι → X) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (hy : ∀ i, y i ∈ S) (hfar : ∀ i, u + 4 * a < dist o (y i))
    (hcomponents : ∀ i j, i ≠ j → exteriorComponent S o u (y i) ≠
      exteriorComponent S o u (y j)) :
    ∃ p q : ι → X,
      (∀ i, p i ∈ segment o (y i)) ∧ (∀ i, q i ∈ segment o (y i)) ∧
      (∀ i, dist o (p i) = u) ∧ (∀ i, dist o (q i) = u + 4 * a) ∧
      (∀ i, dist (p i) (q i) = 4 * a) ∧
      (∀ i, segment (p i) (q i) ⊆ S ∩ Metric.closedBall o (u + 4 * a)) ∧
      (∀ i, (segment (p i) (q i) ∩ Metric.closedBall o u).Finite) ∧
      (∀ i j, i ≠ j → (segment (p i) (q i) ∩ segment (p j) (q j)).Finite) ∧
      4 * a * (Fintype.card ι : ℝ) ≤
        (RealTree.lengthMeasure X (S ∩ Metric.closedBall o (u + 4 * a))).toReal -
        (RealTree.lengthMeasure X (S ∩ Metric.closedBall o u)).toReal := by
  subst S
  let hseg := fun x z ↦ ((treeMetric_iff X).mp tree x z).1
  have hcompact : IsCompact (span sample) := RealTree.isCompact_span tree.1 hseg sample
  have hconv : ∀ x ∈ span sample, ∀ z ∈ span sample, segment x z ⊆ span sample :=
    fun _ hx _ hz ↦ RealTree.segment_subset_span tree.1 hseg sample hx hz
  have hfinite : RealTree.lengthMeasure X (span sample) ≠ ⊤ := by
    rw [length_span tree]
    exact ENNReal.ofReal_ne_top
  exact exists_shellArcs_and_growth tree hcompact.isClosed hfinite hconv ho y hu ha hy hfar hcomponents

/-- Components not selected as retained are contained in the enlarged central
ball. The hypothesis says that the selected directions exhaust all far points. -/
theorem nonretained_subset_enlarged [CompactSpace X]
    {ι : Type*} {S : Set X} {o : X} (y : ι → X) {u a : ℝ}
    (hretained : ∀ z ∈ S, u + 4 * a < dist o z →
      ∃ i, z ∈ exteriorComponent S o u (y i)) :
    ∀ z ∈ S, z ∈ Metric.closedBall o (u + 4 * a) ∨
      ∃ i, z ∈ exteriorComponent S o u (y i) := by
  intro z hz
  by_cases hzu : dist z o ≤ u + 4 * a
  · exact Or.inl (Metric.mem_closedBall.mpr hzu)
  · exact Or.inr (hretained z hz (by simpa [dist_comm] using lt_of_not_ge hzu))

/-- Typicality, the enlarged central price, and the individual retained-component
bounds imply the shell-count upper bound. -/
theorem shell_count_bound_of_mass {L m V u a δ N : ℝ}
    (htypical : L - δ ≤ m)
    (hmass : m ≤ 2 * (u + 4 * a) + a + (L - V) + 4 * a * N) :
    V - 2 * u ≤ δ + 9 * a + 4 * a * N := by
  linarith

/-- The exact discrete replacement for the differential inequality in V3 §8.3. -/
theorem shellGrowth_recurrence {V Vnext g u a δ N : ℝ}
    (hgu : g = V - 2 * u)
    (hg : V - 2 * u ≤ δ + 9 * a + 4 * a * N)
    (hshell : 4 * a * N ≤ Vnext - V) :
    2 * g - δ - 17 * a ≤ Vnext - 2 * (u + 4 * a) := by
  linarith

/-- Iterate `g (u + 4a) ≥ 2 g u - d`. -/
theorem iterated_shellGrowth_recurrence {g : ℕ → ℝ} {d : ℝ}
    (hstep : ∀ n, 2 * g n - d ≤ g (n + 1)) (n : ℕ) :
    (2 : ℝ) ^ n * g 0 - ((2 : ℝ) ^ n - 1) * d ≤ g n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hs := hstep n
      nlinarith

/-- The one-hundred-step form used with initial radius `100a`. -/
theorem hundred_step_shellGrowth {g : ℕ → ℝ} {a δ : ℝ}
    (hstep : ∀ n, 2 * g n - (δ + 17 * a) ≤ g (n + 1))
    (hstart : 100 * a ≤ g 0) :
    (2 : ℝ) ^ 100 * (100 * a) - ((2 : ℝ) ^ 100 - 1) * (δ + 17 * a) ≤ g 100 := by
  have h := iterated_shellGrowth_recurrence hstep 100
  have hleft := mul_le_mul_of_nonneg_left hstart
    (by positivity : 0 ≤ (2 : ℝ) ^ 100)
  nlinarith

end Burning

module

public import Burning.Geometry.TerminalBranches
public import Burning.Geometry.CutSavings

public section

namespace Burning.IsolatedMatchedRegions

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment openSegment segment_comm mem_segment_iff mem_openSegment_iff)
open scoped ENNReal

variable {X ι μ : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Nearest-point projection onto the metric segment between two points. -/
@[expose] noncomputable def segmentProjection (tree : TreeMetric X) (p q w : X) : X :=
  treeProjection tree ((RealTree.isClosed_segment p q).isCompact)
    ⟨p, RealTree.left_mem_segment p q⟩
    (fun _ ha _ hb => segment_closed_under_segments tree.1 ha hb) w

omit [MeasurableSpace X] [BorelSpace X] in
theorem segmentProjection_mem (tree : TreeMetric X) (p q w : X) :
    segmentProjection tree p q w ∈ segment p q :=
  treeProjection_mem _ _ _ _ _

omit [MeasurableSpace X] [BorelSpace X] in
theorem segmentProjection_dist (tree : TreeMetric X) {p q w z : X}
    (hz : z ∈ segment p q) :
    dist w z = dist w (segmentProjection tree p q w) +
      dist (segmentProjection tree p q w) z :=
  dist_eq_dist_treeProjection_add_dist _ _ _ _ hz

/-- A pair segment with an arm of length `5 * P` leaving its projection towards a
third point.  The universal gate identity records that `gate` is the projection
onto the pair segment; no proof fields depending on a particular ambient hull are needed. -/
structure MatchedRegion (p q w : X) (P : ℝ) where
  gate : X
  arm : X
  gate_mem : gate ∈ segment p q
  gate_dist : ∀ x ∈ segment p q, dist w x = dist w gate + dist gate x
  arm_mem : arm ∈ segment gate w
  arm_dist : dist gate arm = 5 * P

namespace MatchedRegion

variable {p q w : X} {P : ℝ}

/-- The actual closed region. -/
def carrier (M : MatchedRegion p q w P) : Set X :=
  segment p q ∪ segment M.gate M.arm

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem base_subset (M : MatchedRegion p q w P) : segment p q ⊆ M.carrier :=
  subset_union_left

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem arm_subset (M : MatchedRegion p q w P) : segment M.gate M.arm ⊆ M.carrier :=
  subset_union_right

omit [CompactSpace X] in
theorem measurableSet_carrier (M : MatchedRegion p q w P) : MeasurableSet M.carrier :=
  (RealTree.measurableSet_segment _ _).union (RealTree.measurableSet_segment _ _)

-- The projection formula gives the `R + (97 / 2) P` separation from the base.
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem dist_gate_gt (M : MatchedRegion p q w P) {R : ℝ}
    (hclose : dist p q ≤ 2 * R + 3 * P)
    (hfar : 4 * R + 100 * P < dist w p + dist w q) :
    R + 97 * P / 2 < dist w M.gate := by
  have hp := M.gate_dist p (RealTree.left_mem_segment p q)
  have hq := M.gate_dist q (RealTree.right_mem_segment p q)
  have hbase := mem_segment_iff.mp M.gate_mem
  rw [dist_comm p M.gate] at hbase
  linarith

-- Every point of a matched region is close to one endpoint of its pair.
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem exists_endpoint_near (M : MatchedRegion p q w P) {R ρ : ℝ}
    (hP : 0 ≤ P) (hρR : ρ ≤ R + 3 * P / 2) (hclose : dist p q ≤ 2 * ρ)
    {x : X} (hx : x ∈ M.carrier) :
    ∃ a, (a = p ∨ a = q) ∧ dist x a ≤ R + 13 * P / 2 := by
  have hbase : dist p q ≤ 2 * R + 3 * P := by linarith
  rcases hx with hx | hx
  · have hseg := mem_segment_iff.mp hx
    rcases le_total (dist x p) (dist x q) with h | h
    · refine ⟨p, Or.inl rfl, ?_⟩
      rw [dist_comm p x] at hseg
      linarith
    · refine ⟨q, Or.inr rfl, ?_⟩
      rw [dist_comm p x] at hseg
      linarith
  · have hxarm : dist M.gate x ≤ 5 * P := by
      have hseg := mem_segment_iff.mp hx
      rw [M.arm_dist] at hseg
      linarith [dist_nonneg (x := x) (y := M.arm)]
    have hgate := mem_segment_iff.mp M.gate_mem
    rw [dist_comm p M.gate] at hgate
    rcases le_total (dist M.gate p) (dist M.gate q) with h | h
    · refine ⟨p, Or.inl rfl, ?_⟩
      have hgp : dist M.gate p ≤ ρ := by linarith [dist_triangle M.gate p q]
      exact (dist_triangle x M.gate p).trans (by linarith [dist_comm x M.gate])
    · refine ⟨q, Or.inr rfl, ?_⟩
      have hgq : dist M.gate q ≤ ρ := by linarith [dist_triangle M.gate q p]
      exact (dist_triangle x M.gate q).trans (by linarith [dist_comm x M.gate])

-- Every other tip is more than `R + 43.5 P` away from the whole matched region.
omit [MeasurableSpace X] [BorelSpace X] in
theorem dist_other_gt (tree : TreeMetric X) (M : MatchedRegion p q w P) {R : ℝ}
    (hP : 0 ≤ P) {z : X} (hclose : dist p q ≤ 2 * R + 3 * P)
    (hfar : 4 * R + 100 * P < dist z p + dist z q)
    {x : X} (hx : x ∈ M.carrier) : R + 87 * P / 2 < dist z x := by
  let r := segmentProjection tree p q z
  have hr : R + 97 * P / 2 < dist z r := by
    have hp := segmentProjection_dist tree (p := p) (q := q) (w := z)
      (RealTree.left_mem_segment p q)
    have hq := segmentProjection_dist tree (p := p) (q := q) (w := z)
      (RealTree.right_mem_segment p q)
    have hbase := mem_segment_iff.mp (segmentProjection_mem tree p q z)
    rw [dist_comm p r] at hbase
    change R + 97 * P / 2 < dist z r
    linarith
  have hrg := segmentProjection_dist tree (p := p) (q := q) (w := z) M.gate_mem
  change dist z M.gate = dist z r + dist r M.gate at hrg
  rcases hx with hx | hx
  · have hproj := segmentProjection_dist tree (p := p) (q := q) (w := z) hx
    change dist z x = dist z r + dist r x at hproj
    have hnonneg : 0 ≤ dist r x := dist_nonneg
    rw [hproj]
    linarith
  · have hxarm : dist M.gate x ≤ 5 * P := by
      have hseg := mem_segment_iff.mp hx
      rw [M.arm_dist] at hseg
      have hnonneg : 0 ≤ dist x M.arm := dist_nonneg
      linarith
    have hnonneg : 0 ≤ dist r M.gate := dist_nonneg
    have hzg : R + 97 * P / 2 < dist z M.gate := by linarith
    have htri := dist_triangle z x M.gate
    rw [dist_comm x M.gate] at htri
    linarith

-- The open arm meets the base only at its attachment, which the open segment excludes.
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem disjoint_base_openArm (M : MatchedRegion p q w P) :
    Disjoint (segment p q) (openSegment M.gate M.arm) := by
  rw [Set.disjoint_right]
  intro x hxopen hxbase
  have hxne := (mem_openSegment_iff.mp hxopen).2.1
  have hxarm := (mem_openSegment_iff.mp hxopen).1
  have hxgatew : x ∈ segment M.gate w := mem_segment_trans_left hxarm M.arm_mem
  have hproj := M.gate_dist x hxbase
  have hseg := mem_segment_iff.mp hxgatew
  rw [dist_comm w x, dist_comm w M.gate] at hproj
  have hnonneg : 0 ≤ dist M.gate x := dist_nonneg
  have hzero : dist M.gate x = 0 := by linarith
  exact hxne (dist_eq_zero.mp hzero).symm

/-- The pair segment and the five-`P` arm add their lengths. -/
theorem length_lower (tree : TreeMetric X) (M : MatchedRegion p q w P) (hP : 0 ≤ P) :
    ENNReal.ofReal (dist p q + 5 * P) ≤ RealTree.lengthMeasure X M.carrier := by
  let A := openSegment M.gate M.arm
  have hAmeas : MeasurableSet A := RealTree.measurableSet_openSegment _ _
  have hdis : Disjoint (segment p q) A := M.disjoint_base_openArm
  have hsub : segment p q ∪ A ⊆ M.carrier :=
    union_subset M.base_subset (fun _ hx => M.arm_subset (mem_openSegment_iff.mp hx).1)
  have hmono : RealTree.lengthMeasure X (segment p q) + RealTree.lengthMeasure X A ≤
      RealTree.lengthMeasure X M.carrier := by
    rw [← measure_union hdis hAmeas]
    exact measure_mono hsub
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff X).mp tree) p q).1,
    RealTree.lengthMeasure_openSegment tree.1 (((treeMetric_iff X).mp tree) M.gate M.arm).1,
    M.arm_dist, ← ENNReal.ofReal_add dist_nonneg (by positivity)] at hmono
  exact hmono

end MatchedRegion

/-- Construct the projection arm after checking that the gate is at least `5 * P` away. -/
noncomputable def projectionMatchedRegion (tree : TreeMetric X) (p q w : X) {P : ℝ}
    (hP : 0 ≤ P) (hfar : 5 * P ≤ dist (segmentProjection tree p q w) w) :
    MatchedRegion p q w P :=
  let g := segmentProjection tree p q w
  let a := (exists_point_on_segment_at_dist tree (a := g) (b := w) (t := 5 * P)
    (by positivity) (by simpa [dist_comm] using hfar)).choose
  { gate := g
    arm := a
    gate_mem := segmentProjection_mem tree p q w
    gate_dist := by
      intro z hz
      simpa only [g] using (segmentProjection_dist tree (p := p) (q := q) (w := w) hz)
    arm_mem := (exists_point_on_segment_at_dist tree (a := g) (b := w) (t := 5 * P)
      (by positivity) (by simpa [dist_comm] using hfar)).choose_spec.1
    arm_dist := (exists_point_on_segment_at_dist tree (a := g) (b := w) (t := 5 * P)
      (by positivity) (by simpa [dist_comm] using hfar)).choose_spec.2.1 }

-- The sum of the two tip distances is large when distinct tips are separated and
-- there is no pair group.
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem fourR_add_hundredP_lt_sum {mark : ι → X} {R P : ℝ} {p q z : ι}
    (hsep : ∀ ⦃a b : ι⦄, a ≠ b → 2 * R < dist (mark a) (mark b))
    (hzp : z ≠ p) (hzq : z ≠ q)
    (hnoPair : 2 * R + 100 * P < dist (mark z) (mark p) ∨
      2 * R + 100 * P < dist (mark z) (mark q)) :
    4 * R + 100 * P < dist (mark z) (mark p) + dist (mark z) (mark q) := by
  have hzp' := hsep hzp
  have hzq' := hsep hzq
  rcases hnoPair with h | h <;> linarith

variable {H : Set X} {mark : ι → X} {R ρ P : ℝ}

/-- The promised separated, matched family.  The regions are actual pair segments
with projection arms, are pairwise disjoint, lie in the named hull, and carry the
required individual length and distance estimates. -/
theorem exists_disjoint_matchedRegions [Fintype ι] [Fintype μ]
    (tree : TreeMetric X) (hHconv : ∀ a ∈ H, ∀ b ∈ H, segment a b ⊆ H)
    (hmark : ∀ i, mark i ∈ H)
    (hP : 0 < P) (hR : 0 ≤ R) (hρR : ρ ≤ R + 3 * P / 2)
    (p q third : μ → ι) {eligible : Set ι}
    (hp : ∀ m, p m ∈ eligible) (hq : ∀ m, q m ∈ eligible)
    (hthird : ∀ m, third m ∈ eligible)
    (hsep : ∀ ⦃a b : ι⦄, a ≠ b → 2 * R < dist (mark a) (mark b))
    (hclose : ∀ m, dist (mark (p m)) (mark (q m)) ≤ 2 * ρ)
    (hpq : ∀ m, p m ≠ q m)
    (hthirdp : ∀ m, third m ≠ p m) (hthirdq : ∀ m, third m ≠ q m)
    (hpair : ∀ m n, m ≠ n →
      p m ≠ p n ∧ p m ≠ q n ∧ q m ≠ p n ∧ q m ≠ q n)
    (hnoPair : ∀ m z, z ∈ eligible → z ≠ p m → z ≠ q m →
      2 * R + 100 * P < dist (mark z) (mark (p m)) ∨
        2 * R + 100 * P < dist (mark z) (mark (q m))) :
    ∃ M : ∀ m, MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P,
      (∀ m, (M m).carrier ⊆ H) ∧
      Pairwise (fun m n => Disjoint (M m).carrier (M n).carrier) ∧
      (∀ m x, x ∈ (M m).carrier → ∀ z ∈ eligible, z ≠ p m → z ≠ q m →
        R + 87 * P / 2 < dist (mark z) x) ∧
      (∀ m, ENNReal.ofReal (dist (mark (p m)) (mark (q m)) + 5 * P) ≤
        RealTree.lengthMeasure X (M m).carrier) ∧
      (∀ m, ENNReal.ofReal (2 * ρ + 2 * P) ≤ RealTree.lengthMeasure X (M m).carrier) := by
  classical
  have hclose' (m : μ) : dist (mark (p m)) (mark (q m)) ≤ 2 * R + 3 * P := by
    linarith [hclose m]
  have hfar (m : μ) (z : ι) (hze : z ∈ eligible) (hzp : z ≠ p m) (hzq : z ≠ q m) :
      4 * R + 100 * P < dist (mark z) (mark (p m)) + dist (mark z) (mark (q m)) :=
    fourR_add_hundredP_lt_sum hsep hzp hzq (hnoPair m z hze hzp hzq)
  have hprojection (m : μ) : R + 97 * P / 2 <
      dist (mark (third m)) (segmentProjection tree (mark (p m)) (mark (q m)) (mark (third m))) := by
    let g := segmentProjection tree (mark (p m)) (mark (q m)) (mark (third m))
    have hg : g ∈ segment (mark (p m)) (mark (q m)) := segmentProjection_mem tree _ _ _
    have hd (x : X) (hx : x ∈ segment (mark (p m)) (mark (q m))) :
        dist (mark (third m)) x = dist (mark (third m)) g + dist g x := by
      simpa only [g] using (segmentProjection_dist tree
        (p := mark (p m)) (q := mark (q m)) (w := mark (third m)) hx)
    have hp := hd (mark (p m)) (RealTree.left_mem_segment _ _)
    have hq := hd (mark (q m)) (RealTree.right_mem_segment _ _)
    have hbase := mem_segment_iff.mp hg
    rw [dist_comm (mark (p m)) g] at hbase
    have hf := hfar m (third m) (hthird m) (hthirdp m) (hthirdq m)
    have hc := hclose' m
    change R + 97 * P / 2 < dist (mark (third m)) g
    linarith
  have hex (m : μ) : Nonempty (MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P) := by
    have h5 : 5 * P ≤ dist (segmentProjection tree (mark (p m)) (mark (q m)) (mark (third m)))
        (mark (third m)) := by
      rw [dist_comm]
      have hh := hprojection m
      linarith
    exact ⟨projectionMatchedRegion tree _ _ _ hP.le h5⟩
  let M : ∀ m, MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P :=
    fun m => (hex m).some
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x hx
    have hpH : mark (p m) ∈ H := hmark _
    have hqH : mark (q m) ∈ H := hmark _
    have hwH : mark (third m) ∈ H := hmark _
    rcases hx with hx | hx
    · exact hHconv _ hpH _ hqH hx
    · have hgw : segment (M m).gate (mark (third m)) ⊆ H :=
        hHconv _ (hHconv _ hpH _ hqH (M m).gate_mem) _ hwH
      exact hHconv _ (hHconv _ hpH _ hqH (M m).gate_mem) _ (hgw (M m).arm_mem) hx
  · intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    obtain ⟨b, hb, hbx⟩ := (M n).exists_endpoint_near hP.le hρR (hclose n) hxn
    have hfarX : R + 87 * P / 2 < dist b x := by
      rcases hb with rfl | rfl
      · have hpq' := (hpair m n hmn).1
        have hqq' := (hpair m n hmn).2.2.1
        have hh := (M m).dist_other_gt tree hP.le (z := mark (p n)) (hclose' m)
          (hfar m (p n) (hp n) hpq'.symm hqq'.symm) hxm
        exact hh
      · have hpp' := (hpair m n hmn).2.1
        have hqp' := (hpair m n hmn).2.2.2
        exact (M m).dist_other_gt tree hP.le (z := mark (q n)) (hclose' m)
          (hfar m (q n) (hq n) hpp'.symm hqp'.symm) hxm
    rw [dist_comm] at hbx
    linarith
  · intro m x hx z hze hzp hzq
    exact (M m).dist_other_gt tree hP.le (hclose' m) (hfar m z hze hzp hzq) hx
  · intro m
    exact (M m).length_lower tree hP.le
  · intro m
    calc
      ENNReal.ofReal (2 * ρ + 2 * P) ≤
          ENNReal.ofReal (dist (mark (p m)) (mark (q m)) + 5 * P) := by
        apply ENNReal.ofReal_le_ofReal
        have hh := hsep (hpq m)
        linarith
      _ ≤ RealTree.lengthMeasure X (M m).carrier := (M m).length_lower tree hP.le


/-- A segment of prescribed length leaving a tip towards another one. -/
structure ExcludedSegment (a b : X) (L : ℝ) where
  endpoint : X
  endpoint_mem : endpoint ∈ segment a b
  endpoint_dist : dist a endpoint = L

namespace ExcludedSegment

variable {a b : X} {L : ℝ}

/-- The closed excluded segment. -/
def carrier (E : ExcludedSegment a b L) : Set X := segment a E.endpoint

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem dist_start_le (E : ExcludedSegment a b L) {x : X} (hx : x ∈ E.carrier) :
    dist a x ≤ L := by
  have hseg := mem_segment_iff.mp hx
  rw [E.endpoint_dist] at hseg
  have hnonneg : 0 ≤ dist x E.endpoint := dist_nonneg
  linarith

omit [CompactSpace X] in
theorem measurableSet_carrier (E : ExcludedSegment a b L) : MeasurableSet E.carrier := by
  exact RealTree.measurableSet_segment _ _

end ExcludedSegment

/-- An excluded segment whenever the prescribed length fits between its two tips. -/
noncomputable def excludedSegment (tree : TreeMetric X) (a b : X) {L : ℝ}
    (hL : 0 ≤ L) (hfit : L ≤ dist a b) : ExcludedSegment a b L :=
  { endpoint := (exists_point_on_segment_at_dist tree hL hfit).choose
    endpoint_mem := (exists_point_on_segment_at_dist tree hL hfit).choose_spec.1
    endpoint_dist := (exists_point_on_segment_at_dist tree hL hfit).choose_spec.2.1 }

/-- A tip is unmatched when it is neither a matched endpoint nor an excluded tip. -/
@[expose] def IsUnmatched {ε : Type*} (p q : μ → ι) (exc : ε → ι) (z : ι) : Prop :=
  (∀ m, z ≠ p m ∧ z ≠ q m) ∧ ∀ e, z ≠ exc e

/-- The matched regions and excluded segments, indexed by their sum type. -/
@[expose] def assemblyPieces {ε : Type*} {p q third : μ → ι} {exc : ε → ι} {other : ε → ι}
    (M : ∀ m, MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P)
    (E : ∀ e, ExcludedSegment (mark (exc e)) (mark (other e)) (R - 7 * P)) :
    μ ⊕ ε → Set X
  | .inl m => (M m).carrier
  | .inr e => (E e).carrier

/-- The actual isolated subset `Q`. -/
@[expose] def assemblyCarrier {ε : Type*} {p q third : μ → ι} {exc : ε → ι} {other : ε → ι}
    (M : ∀ m, MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P)
    (E : ∀ e, ExcludedSegment (mark (exc e)) (mark (other e)) (R - 7 * P)) : Set X :=
  ⋃ j, assemblyPieces M E j

/-- Full construction from separated matched pairs and separately excluded tips. -/
theorem exists_isolatedMatchedAndExcluded [Fintype ι] [Fintype μ] {ε : Type*} [Fintype ε]
    (tree : TreeMetric X) (hHconv : ∀ a ∈ H, ∀ b ∈ H, segment a b ⊆ H)
    (hHfin : RealTree.lengthMeasure X H ≠ ⊤) (hmark : ∀ i, mark i ∈ H)
    (hP : 0 < P) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R + 3 * P / 2)
    (h7P : 7 * P ≤ R)
    (p q third : μ → ι) (exc other : ε → ι) {eligible : Set ι}
    (hp : ∀ m, p m ∈ eligible) (hq : ∀ m, q m ∈ eligible)
    (hthird : ∀ m, third m ∈ eligible)
    (hunmatched : ∀ z, IsUnmatched p q exc z → z ∈ eligible)
    (hsep : ∀ ⦃a b : ι⦄, a ≠ b → 2 * R < dist (mark a) (mark b))
    (hclose : ∀ m, dist (mark (p m)) (mark (q m)) ≤ 2 * ρ)
    (hpq : ∀ m, p m ≠ q m)
    (hthirdp : ∀ m, third m ≠ p m) (hthirdq : ∀ m, third m ≠ q m)
    (hpair : ∀ m n, m ≠ n →
      p m ≠ p n ∧ p m ≠ q n ∧ q m ≠ p n ∧ q m ≠ q n)
    (hnoPair : ∀ m z, z ∈ eligible → z ≠ p m → z ≠ q m →
      2 * R + 100 * P < dist (mark z) (mark (p m)) ∨
        2 * R + 100 * P < dist (mark z) (mark (q m)))
    (hexc : Function.Injective exc)
    (hexcPair : ∀ e m, exc e ≠ p m ∧ exc e ≠ q m)
    (hother : ∀ e, exc e ≠ other e) :
    ∃ (M : ∀ m, MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P)
      (E : ∀ e, ExcludedSegment (mark (exc e)) (mark (other e)) (R - 7 * P)),
      assemblyCarrier M E ⊆ H ∧
      Pairwise (fun i j => Disjoint (assemblyPieces M E i) (assemblyPieces M E j)) ∧
      (∀ x, x ∈ assemblyCarrier M E → ∀ z, IsUnmatched p q exc z →
        R + 7 * P < dist (mark z) x) ∧
      RealTree.lengthMeasure X (assemblyCarrier M E) =
        ∑ j, RealTree.lengthMeasure X (assemblyPieces M E j) ∧
      (2 * (Fintype.card μ : ℝ) + (Fintype.card ε : ℝ)) * ρ +
          2 * P * (Fintype.card μ : ℝ) - 9 * P * (Fintype.card ε : ℝ) ≤
        (RealTree.lengthMeasure X (assemblyCarrier M E)).toReal := by
  classical
  obtain ⟨M, hMH, hMdis, hMfar, hMlen, hMρ⟩ :=
    exists_disjoint_matchedRegions tree hHconv hmark hP hR hρR p q third hp hq hthird
      hsep hclose hpq hthirdp hthirdq hpair hnoPair
  have hexE (e : ε) : Nonempty (ExcludedSegment (mark (exc e)) (mark (other e)) (R - 7 * P)) := by
    have hs := hsep (hother e)
    exact ⟨excludedSegment tree _ _ (by linarith) (by linarith)⟩
  let E : ∀ e, ExcludedSegment (mark (exc e)) (mark (other e)) (R - 7 * P) :=
    fun e => (hexE e).some
  have hEH (e : ε) : (E e).carrier ⊆ H := by
    have hsub : segment (mark (exc e)) (mark (other e)) ⊆ H :=
      hHconv _ (hmark _) _ (hmark _)
    exact fun _ hx => hsub (segment_closed_under_segments tree.1
      (RealTree.left_mem_segment _ _) (E e).endpoint_mem hx)
  have hEdis : Pairwise (fun e f => Disjoint (E e).carrier (E f).carrier) := by
    intro e f hef
    rw [Set.disjoint_left]
    intro x hxe hxf
    have hne : exc e ≠ exc f := fun h => hef (hexc h)
    have hs := hsep hne
    have he := (E e).dist_start_le hxe
    have hf := (E f).dist_start_le hxf
    have ht := dist_triangle (mark (exc e)) x (mark (exc f))
    rw [dist_comm x (mark (exc f))] at ht
    linarith
  have hCross (m : μ) (e : ε) : Disjoint (M m).carrier (E e).carrier := by
    rw [Set.disjoint_left]
    intro x hxm hxe
    obtain ⟨a, ha, hax⟩ := (M m).exists_endpoint_near hP.le hρR (hclose m) hxm
    have hex := (E e).dist_start_le hxe
    have ht : dist (mark (exc e)) a ≤ dist (mark (exc e)) x + dist x a :=
      dist_triangle _ _ _
    have hs : 2 * R < dist (mark (exc e)) a := by
      rcases ha with rfl | rfl
      · exact hsep (hexcPair e m).1
      · exact hsep (hexcPair e m).2
    linarith
  let pieces := assemblyPieces M E
  let Q := assemblyCarrier M E
  have hQsub : Q ⊆ H := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rcases j with m | e
    · exact hMH m hj
    · exact hEH e hj
  have hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) := by
    intro i j hij
    rcases i with m | e <;> rcases j with n | f
    · exact hMdis (fun h => hij (congrArg Sum.inl h))
    · exact hCross m f
    · exact (hCross n e).symm
    · exact hEdis (fun h => hij (congrArg Sum.inr h))
  have hmeas (j : μ ⊕ ε) : MeasurableSet (pieces j) := by
    rcases j with m | e
    · exact (M m).measurableSet_carrier
    · exact (E e).measurableSet_carrier
  have hQfin : RealTree.lengthMeasure X Q ≠ ⊤ :=
    ne_top_of_le_ne_top hHfin (measure_mono hQsub)
  have hfin (j : μ ⊕ ε) : RealTree.lengthMeasure X (pieces j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hQfin
    exact measure_mono (fun _ hx => mem_iUnion.mpr ⟨j, hx⟩)
  have hlen : RealTree.lengthMeasure X Q = ∑ j, RealTree.lengthMeasure X (pieces j) := by
    apply lengthMeasure_iUnion_sum_of_finite_inter pieces hmeas
    intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty.mp (hdis hij)]
    exact finite_empty
  have hmatchedReal (m : μ) : 2 * ρ + 2 * P ≤
      (RealTree.lengthMeasure X (M m).carrier).toReal := by
    change 2 * ρ + 2 * P ≤ (RealTree.lengthMeasure X (pieces (.inl m))).toReal
    have hh := ENNReal.toReal_mono (hfin (.inl m)) (hMρ m)
    rw [ENNReal.toReal_ofReal (show 0 ≤ 2 * ρ + 2 * P by positivity)] at hh
    exact hh
  have hexcludedReal (e : ε) : ρ - 9 * P ≤
      (RealTree.lengthMeasure X (E e).carrier).toReal := by
    have hlenE : RealTree.lengthMeasure X (E e).carrier = ENNReal.ofReal (R - 7 * P) := by
      exact RealTree.lengthMeasure_segment tree.1
        (((treeMetric_iff X).mp tree) (mark (exc e)) (E e).endpoint).1 |>.trans
          (congrArg ENNReal.ofReal (E e).endpoint_dist)
    rw [hlenE, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hsumReal := congrArg ENNReal.toReal hlen
  rw [ENNReal.toReal_sum (fun j _ => hfin j), Fintype.sum_sum_type] at hsumReal
  refine ⟨M, E, hQsub, hdis, ?_, hlen, ?_⟩
  · intro x hx z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rcases j with m | e
    · have hh := hMfar m x hj z (hunmatched z hz) (hz.1 m).1 (hz.1 m).2
      linarith
    · have hs := hsep (hz.2 e)
      have he := (E e).dist_start_le hj
      have ht := dist_triangle (mark z) x (mark (exc e))
      rw [dist_comm x (mark (exc e))] at ht
      linarith
  · change (2 * (Fintype.card μ : ℝ) + (Fintype.card ε : ℝ)) * ρ +
        2 * P * (Fintype.card μ : ℝ) - 9 * P * (Fintype.card ε : ℝ) ≤
      (RealTree.lengthMeasure X Q).toReal
    calc
      _ = (∑ _ : μ, (2 * ρ + 2 * P)) + ∑ _ : ε, (ρ - 9 * P) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ (∑ m, (RealTree.lengthMeasure X (M m).carrier).toReal) +
          ∑ e, (RealTree.lengthMeasure X (E e).carrier).toReal := by
        exact add_le_add (Finset.sum_le_sum fun m _ => hmatchedReal m)
          (Finset.sum_le_sum fun e _ => hexcludedReal e)
      _ = (RealTree.lengthMeasure X Q).toReal := hsumReal.symm


/-- At least three tips provide a third index outside any prescribed pair. -/
theorem exists_third_of_three_le_card [Fintype ι] (hcard : 3 ≤ Fintype.card ι) (p q : ι) :
    ∃ z, z ≠ p ∧ z ≠ q := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset ι) ⊆ {p, q} := by
    intro z _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hz : z = p
    · exact Or.inl hz
    · exact Or.inr (h z hz)
  have hc := Finset.card_le_card hsub
  have hcPair : ({p, q} : Finset ι).card ≤ 2 := by
    calc
      ({p, q} : Finset ι).card ≤ ({q} : Finset ι).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  simp only [Finset.card_univ] at hc
  omega

/-- The full construction with the third tips chosen from the cardinality hypothesis. -/
theorem exists_isolatedMatchedAndExcluded_of_three_le_card
    [Fintype ι] [Fintype μ] {ε : Type*} [Fintype ε]
    (tree : TreeMetric X) (hHconv : ∀ a ∈ H, ∀ b ∈ H, segment a b ⊆ H)
    (hHfin : RealTree.lengthMeasure X H ≠ ⊤) (hmark : ∀ i, mark i ∈ H)
    (hP : 0 < P) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R + 3 * P / 2)
    (h7P : 7 * P ≤ R) (hcard : 3 ≤ Fintype.card ι)
    (p q : μ → ι) (exc other : ε → ι)
    (hsep : ∀ ⦃a b : ι⦄, a ≠ b → 2 * R < dist (mark a) (mark b))
    (hclose : ∀ m, dist (mark (p m)) (mark (q m)) ≤ 2 * ρ)
    (hpq : ∀ m, p m ≠ q m)
    (hpair : ∀ m n, m ≠ n →
      p m ≠ p n ∧ p m ≠ q n ∧ q m ≠ p n ∧ q m ≠ q n)
    (hnoPair : ∀ m z, z ≠ p m → z ≠ q m →
      2 * R + 100 * P < dist (mark z) (mark (p m)) ∨
        2 * R + 100 * P < dist (mark z) (mark (q m)))
    (hexc : Function.Injective exc)
    (hexcPair : ∀ e m, exc e ≠ p m ∧ exc e ≠ q m)
    (hother : ∀ e, exc e ≠ other e) :
    ∃ (third : μ → ι)
      (M : ∀ m, MatchedRegion (mark (p m)) (mark (q m)) (mark (third m)) P)
      (E : ∀ e, ExcludedSegment (mark (exc e)) (mark (other e)) (R - 7 * P)),
      assemblyCarrier M E ⊆ H ∧
      Pairwise (fun i j => Disjoint (assemblyPieces M E i) (assemblyPieces M E j)) ∧
      (∀ x, x ∈ assemblyCarrier M E → ∀ z, IsUnmatched p q exc z →
        R + 7 * P < dist (mark z) x) ∧
      RealTree.lengthMeasure X (assemblyCarrier M E) =
        ∑ j, RealTree.lengthMeasure X (assemblyPieces M E j) ∧
      (2 * (Fintype.card μ : ℝ) + (Fintype.card ε : ℝ)) * ρ +
          2 * P * (Fintype.card μ : ℝ) - 9 * P * (Fintype.card ε : ℝ) ≤
        (RealTree.lengthMeasure X (assemblyCarrier M E)).toReal := by
  classical
  choose third hthirdp hthirdq using fun m => exists_third_of_three_le_card hcard (p m) (q m)
  obtain ⟨M, E, hsub, hdis, hfar, hlen, htotal⟩ :=
    exists_isolatedMatchedAndExcluded tree hHconv hHfin hmark hP hR hρ hρR h7P
      p q third exc other (eligible := Set.univ) (fun _ => Set.mem_univ _)
      (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
      hsep hclose hpq hthirdp hthirdq hpair (fun m z _ => hnoPair m z) hexc hexcPair hother
  exact ⟨third, M, E, hsub, hdis, hfar, hlen, htotal⟩

end Burning.IsolatedMatchedRegions

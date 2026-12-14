/-
Coverage of one retained triple, following §7.6.

The large ball is centred in the connector of the three terminal sites.  A
branch without a small ball is covered outright.  On every other branch, the
finite-span length of the part left uncovered by the large ball is bounded by
its effective width.  The last theorem makes the effective-width calculation
for a finite hull with a length-balanced split.
-/
module

public import Burning.SeparatedCase
public import Burning.TripleRadii
public import Burning.TwoBallTree

public section

namespace Burning
namespace TriplePrivateCover

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

namespace CappedTerminalSites

open Burning.CappedTerminalSites

variable {mark : Fin 3 → X} {R : ℝ} (d : CappedTerminalSites mark R)

omit [MeasurableSpace X] [BorelSpace X] in
/-- A large ball reaching a terminal mark covers its entire assigned private
piece.  This also applies when the centre is the site at the end of the stem. -/
theorem privateTree_subset_largeBall (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {x : X} (hx : x ∈ d.connector) {r : ℝ} {i : Fin 3}
    (hheight : ∀ z ∈ d.privateTree tree ambient i,
      dist (d.site i) z ≤ d.stemLength i)
    (hreach : dist x (mark i) ≤ r) :
    d.privateTree tree ambient i ⊆ closedBall x r := by
  have hxC : x ∈ d.connectorWithGrafts tree ambient := by
    have hxF := d.connector_subset tree hx
    exact ⟨hF hxF, by rwa [markedTreeProjection_eq_of_mem tree mark hxF]⟩
  intro z hz
  have hpath := d.dist_privateTree_to_connectorWithGrafts tree hsep hz hxC
  have hmark := d.connector_gate tree hsep i x hx
  rw [mem_closedBall, hpath]
  change dist (mark i) x = d.stemLength i + dist (d.site i) x at hmark
  have hstem : dist (mark i) (d.site i) = d.stemLength i := rfl
  linarith [hheight z hz, dist_comm z (d.site i), dist_comm x (mark i),
    dist_comm x (d.site i)]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The source charge inequalities imply the pairwise radius-sum inequalities
for the auxiliary balls at the three terminal sites. -/
theorem threeArm_site_radius_sum (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {rshift : ℝ} (w : Fin 3 → Option ℝ)
    (hcriterion : ∀ i j, i ≠ j → dist (mark i) (mark j) ≤
      2 * R + TripleRadii.armCharge rshift (d.stemLength i) (w i) +
        TripleRadii.armCharge rshift (d.stemLength j) (w j))
    {i j : Fin 3} (hij : i ≠ j) :
    dist (d.site i) (d.site j) ≤
      TripleRadii.armRadius R rshift (d.stemLength i) (w i) +
        TripleRadii.armRadius R rshift (d.stemLength j) (w j) := by
  have hdist := d.site_distance_eq tree hsep hij
  have haux := TripleRadii.dist_sub_stems_le_armRadius_add (hcriterion i j hij)
  change dist (mark i) (mark j) - d.stemLength i - d.stemLength j ≤ _ at haux
  linarith

/-- The residual hull estimate for one arm.  `b` is the off-stem graft length;
consequently every finite subhull of the nonempty residual, not merely its
vertex set, has length at most `dist x (mark i) - r + 2 * b`. -/
theorem residual_lengthLE (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {x : X} (hx : x ∈ d.connector) {r : ℝ} (i : Fin 3) {b : ℝ} (hb : 0 ≤ b)
    (hheight : ∀ z ∈ d.privateTree tree ambient i,
      dist (d.site i) z ≤ d.stemLength i)
    (hOff : RealTree.lengthMeasure X
      (d.privateTree tree ambient i \ d.stem i) ≤ ENNReal.ofReal b)
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient) :
    LengthLE {z ∈ d.privateTree tree ambient i | r < dist x z}
      (dist x (mark i) - r + 2 * b) := by
  let path := segment x (d.site i)
  let privatePart := d.privateTree tree ambient i
  let U := path ∪ privatePart
  have hPathC : path ⊆ d.connectorWithGrafts tree ambient := by
    intro z hz
    have hzK := indexedTreeSpan_convex tree d.site x hx (d.site i)
      (indexedTreeSpan_mark_mem d.site i) hz
    have hzF := d.connector_subset tree hzK
    refine ⟨hF hzF, ?_⟩
    rwa [markedTreeProjection_eq_of_mem tree mark hzF]
  have hxC : x ∈ d.connectorWithGrafts tree ambient := hPathC (RealTree.left_mem_segment _ _)
  have hsiteP : d.site i ∈ privatePart :=
    d.stem_subset_privateTree tree hF i (RealTree.right_mem_segment _ _)
  have hmarkP : mark i ∈ privatePart :=
    d.stem_subset_privateTree tree hF i (RealTree.left_mem_segment _ _)
  have hpath (z : X) (hz : z ∈ privatePart) :
      dist x z = dist x (d.site i) + dist (d.site i) z := by
    have h := d.dist_privateTree_to_connectorWithGrafts tree hsep hz hxC
    linarith [dist_comm z x, dist_comm z (d.site i), dist_comm (d.site i) x]
  have hcross (a : X) (ha : a ∈ path) (b : X) (hb : b ∈ privatePart) :
      segment a b ⊆ U := by
    have hgate := d.dist_privateTree_to_connectorWithGrafts tree hsep hb (hPathC ha)
    have hbet : d.site i ∈ segment a b := by
      apply mem_segment_iff.mpr
      linarith [dist_comm a b, dist_comm a (d.site i), dist_comm (d.site i) b]
    rw [segment_eq_union_of_mem tree.1 hbet]
    exact union_subset
      ((segment_subset_of_endpoints_in_segment tree ha (RealTree.right_mem_segment _ _)).trans
        subset_union_left)
      ((d.privateTree_convex tree hA i _ hsiteP _ hb).trans subset_union_right)
  have hconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (segment_subset_of_endpoints_in_segment tree ha hb).trans subset_union_left
    · exact hcross _ ha _ hb
    · rw [RealTree.segment_comm]
      exact hcross _ hb _ ha
    · exact (d.privateTree_convex tree hA i a ha b hb).trans subset_union_right
  have hpathSite : d.site i ∈ segment x (mark i) :=
    mem_segment_iff.mpr (hpath _ hmarkP).symm
  have hpathParts := segment_eq_union_of_mem tree.1 hpathSite
  have hOut : U \ segment x (mark i) ⊆ privatePart \ d.stem i := by
    intro z hz
    rw [hpathParts] at hz
    have hzP := hz.1.resolve_left (fun h => hz.2 (Or.inl h))
    refine ⟨hzP, fun h => hz.2 (Or.inr ?_)⟩
    rwa [RealTree.segment_comm]
  have hdeep (z : X) (hz : z ∈ U) : dist x z ≤ dist x (mark i) := by
    rcases hz with hz | hz
    · have h := mem_segment_iff.mp hz
      have h' := hpath (mark i) hmarkP
      linarith [dist_nonneg (x := z) (y := d.site i),
        dist_nonneg (x := d.site i) (y := mark i)]
    · have h := hpath z hz
      have h' := hpath (mark i) hmarkP
      have hstem : dist (d.site i) (mark i) = d.stemLength i := dist_comm _ _
      linarith [hheight z hz]
  have hfull := lengthLE_points_above_depth tree hconv
    (Or.inl (RealTree.left_mem_segment _ _)) (Or.inr hmarkP) hdeep hb
    ((measure_mono hOut).trans hOff) (p := r)
  intro n v hv
  exact hfull n v (fun j => ⟨Or.inr (hv j).1, (hv j).2⟩)

/-- The single-triple cover criterion at a connecting centre.  `none` assigns
only the large ball of radius `r`; `some w` assigns a small residual whose
effective width is `w`. -/
theorem cover_of_connecting_centre (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {x : X} (hx : x ∈ d.connector) {r : ℝ}
    (hc : d.connectorWithGrafts tree ambient ⊆ closedBall x r)
    (b : Fin 3 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hOff : ∀ i, RealTree.lengthMeasure X
      (d.privateTree tree ambient i \ d.stem i) ≤ ENNReal.ofReal (b i))
    (hheight : ∀ i z, z ∈ d.privateTree tree ambient i →
      dist (d.site i) z ≤ d.stemLength i)
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (w : Fin 3 → Option ℝ)
    (hlarge : ∀ i, w i = none → dist x (mark i) ≤ r)
    (hsmall : ∀ i width, w i = some width → dist x (mark i) - r + 2 * b i ≤ width) :
    (∀ z ∈ d.connectorWithGrafts tree ambient, dist z x ≤ r) ∧
      (∀ i, w i = none → d.privateTree tree ambient i ⊆ closedBall x r) ∧
      ∀ i width, w i = some width →
        LengthLE {z ∈ d.privateTree tree ambient i | r < dist x z} width := by
  refine ⟨fun z hz => by simpa [dist_comm] using hc hz, ?_, ?_⟩
  · intro i hi
    exact privateTree_subset_largeBall d tree hF hsep hx (hheight i) (hlarge i hi)
  · intro i width hi n v hv
    exact (residual_lengthLE d tree hF hsep hx i (hb i) (hheight i) (hOff i) hA n v hv).trans
      (hsmall i width hi)

end CappedTerminalSites

/-- Two balls of widths `w` and `z` cover a finite hull of length at most
`w + z`, provided a split gives both sides length at most `(w + z) / 2`.
This is the balanced-split form of the effective-width increase in §7.6. -/
theorem finite_span_effective_width_of_split (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) {P Q : Set X}
    (hunion : RealTree.span sample = P ∪ Q)
    (hP : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, segment a b ⊆ Q)
    {w z : ℝ} (hz : 0 < z) (hw : 2 * z ≤ w)
    (hlength : spanLength sample ≤ w + z)
    (hplen : RealTree.lengthMeasure X P ≤ ENNReal.ofReal ((w + z) / 2))
    (hqlen : RealTree.lengthMeasure X Q ≤ ENNReal.ofReal ((w + z) / 2)) :
    ∃ c ∈ RealTree.span sample, ∃ d ∈ RealTree.span sample,
      RealTree.span sample ⊆ closedBall c (w / 2) ∪ closedBall d (z / 2) := by
  have hspan : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => infDist_nonneg
  have hwz : 0 ≤ (w + z) / 2 := by linarith
  obtain ⟨A, B, hB, _, heq, _, hhalf, _, hcover⟩ :=
    finite_span_two_ball_of_split tree sample hunion hP hQ hwz hplen hqlen
  have ht := TripleRadii.splitShift_radius_bounds hz hw hB heq hhalf hlength
  obtain ⟨c, hc, d, hd, hcd⟩ := hcover (TripleRadii.splitShift B z) ht.1 ht.2.1
  exact ⟨c, hc, d, hd, hcd.trans (union_subset_union
    (closedBall_subset_closedBall ht.2.2.1) (closedBall_subset_closedBall ht.2.2.2))⟩

end TriplePrivateCover
end Burning

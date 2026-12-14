module

public import Burning.Core
public import Burning.Geometry.BallTraces

public section

namespace Burning

open Set BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Every core leaf has a segment of the trimming length meeting the core only
at the leaf. -/
theorem exists_core_leaf_outward_segment (h : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a : ℝ} (ha : 0 ≤ a)
    {x : X} (hx : x ∈ leaves (core S a)) :
    ∃ tip ∈ S, dist x tip = a ∧
      ∀ y ∈ segment x tip, y ∈ core S a → y = x := by
  obtain ⟨hxc, hxleaf⟩ := hx
  obtain ⟨hxS, p, hpS, q, hqS, hpq, hp, hq⟩ := hxc
  have clearSide :
      (∀ y ∈ segment x p, y ∈ core S a → y = x) ∨
      (∀ y ∈ segment x q, y ∈ core S a → y = x) := by
    by_contra! hn
    obtain ⟨u, hu, huc, hux⟩ := hn.1
    obtain ⟨v, hv, hvc, hvx⟩ := hn.2
    have hu' := mem_segment_iff.mp hu
    have hv' := mem_segment_iff.mp hv
    have h₁ := dist_triangle p u q
    have h₂ := dist_triangle u v q
    have h₃ := dist_triangle u x v
    have huv : dist u x + dist x v = dist u v := by
      linarith [dist_comm u x, dist_comm p u, dist_comm p x]
    exact (hxleaf u huc v hvc huv).elim (fun h => hux h.symm) (fun h => hvx h.symm)
  obtain ⟨e, heS, he, hclear⟩ :
      ∃ e ∈ S, a ≤ dist x e ∧ ∀ y ∈ segment x e, y ∈ core S a → y = x := by
    rcases clearSide with hpclear | hqclear
    · exact ⟨p, hpS, by simpa only [dist_comm p x] using hp, hpclear⟩
    · exact ⟨q, hqS, hq, hqclear⟩
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x e).1
  have ht : a ∈ Icc 0 (dist x e) := ⟨ha, he⟩
  have htip : γ a ∈ segment x e := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨a, ht, rfl⟩
  refine ⟨γ a, hconv x hxS e heS htip, hγ.dist_left ht, fun y hy hyc => ?_⟩
  exact hclear y (segment_closed_under_segments h.1 (RealTree.left_mem_segment x e) htip hy) hyc

/-- An outward segment meeting a compact subtree only at its source stays
entirely in the projection fiber of the source. -/
theorem treeProjection_eq_source_of_outward (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {x z tip : X} (hx : x ∈ S)
    (hz : z ∈ segment x tip) (honly : ∀ w ∈ segment x tip, w ∈ S → w = x) :
    treeProjection h hS hne hconv z = x := by
  let q := treeProjection h hS hne hconv z
  have hq : q ∈ S := treeProjection_mem h hS hne hconv z
  have hqseg : q ∈ segment x z := by
    rw [segment_comm x z, mem_segment_iff]
    exact (dist_eq_dist_treeProjection_add_dist h hS hne hconv hx).symm
  exact honly _ (segment_closed_under_segments h.1 (RealTree.left_mem_segment x tip) hz hqseg) hq

/-- The selected outward segments of different leaves are disjoint. -/
theorem disjoint_core_leaf_outward (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a : ℝ}
    {x y tₓ tᵧ : X} (hxy : x ≠ y) (hx : x ∈ core S a) (hy : y ∈ core S a)
    (hₓ : ∀ w ∈ segment x tₓ, w ∈ core S a → w = x)
    (hᵧ : ∀ w ∈ segment y tᵧ, w ∈ core S a → w = y) :
    Disjoint (segment x tₓ) (segment y tᵧ) := by
  refine Set.disjoint_left.mpr fun w hwx hwy => ?_
  let hc := isCompact_core hS a
  let hne : (core S a).Nonempty := ⟨x, hx⟩
  let hcc := core_segment_closed h.1 a hconv
  have hpx := treeProjection_eq_source_of_outward h hc hne hcc hx hwx hₓ
  have hpy := treeProjection_eq_source_of_outward h hc hne hcc hy hwy hᵧ
  exact hxy (hpx.symm.trans hpy)

/-- If an outside point of a segment projects to a point of the subtree,
at least one of the endpoints has that same projection. -/
theorem projection_eq_one_endpoint_of_mem_segment (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a b w : X}
    (hw : w ∈ segment a b) (hwS : w ∉ S) :
    treeProjection h hS hne hconv a = treeProjection h hS hne hconv w ∨
      treeProjection h hS hne hconv b = treeProjection h hS hne hconv w := by
  let gate := treeProjection h hS hne hconv
  let p := gate w
  have hp : p ∈ S := treeProjection_mem h hS hne hconv w
  have hwp : 0 < dist w p := dist_pos.mpr fun hwp => hwS (hwp.symm ▸ hp)
  have hthrough (e : X) (he : gate e ≠ p) : p ∈ segment w e := by
    let q := gate e
    have hq : q ∈ S := treeProjection_mem h hS hne hconv e
    have hpwq : p ∈ segment w q := mem_segment_iff.mpr
      (dist_eq_dist_treeProjection_add_dist h hS hne hconv hq).symm
    rcases segment_subset_union_segments h.1 w q e hpwq with hleft | hright
    · exact hleft
    · have hright' := mem_segment_iff.mp hright
      have hgate : dist e p = dist e q + dist q p :=
        dist_eq_dist_treeProjection_add_dist h hS hne hconv hp
      exfalso
      apply he
      apply dist_eq_zero.mp
      linarith [dist_comm p q]
  by_contra! hne'
  have hwa := mem_segment_iff.mp (hthrough a hne'.1)
  have hwb := mem_segment_iff.mp (hthrough b hne'.2)
  have hab := mem_segment_iff.mp hw
  linarith [dist_triangle a p b, dist_comm a w, dist_comm a p]

end Burning

module

public import Burning.Descendants
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- Points in the direction of `y` as seen from `x` inside `S`. -/
def treeDirection (S : Set X) (x y : X) : Set X :=
  S ∩ {z | 0 < gromovProduct x y z}

private theorem gromov_min_le_of_fourPoint (h : RealTree.FourPoint X) (r x y z : X) :
    min (gromovProduct r x y) (gromovProduct r y z) ≤ gromovProduct r x z := by
  have hf := h x z r y
  rw [dist_comm x r, dist_comm z y, dist_comm z r, le_max_iff] at hf
  rcases hf with hf | hf
  · apply (min_le_right _ _).trans
    rw [gromovProduct_eq, gromovProduct_eq]
    linarith
  · apply (min_le_left _ _).trans
    rw [gromovProduct_eq, gromovProduct_eq]
    linarith

theorem same_direction_trans (h : RealTree.FourPoint X) {x y z w : X}
    (hyz : 0 < gromovProduct x y z) (hzw : 0 < gromovProduct x z w) :
    0 < gromovProduct x y w :=
  (lt_min hyz hzw).trans_le (gromov_min_le_of_fourPoint h x y z w)

private theorem mem_segment_iff_le_gromovProduct (h4 : RealTree.FourPoint X)
    {x y z p : X} (hp : p ∈ segment x y) :
    p ∈ segment x z ↔ dist x p ≤ gromovProduct x y z := by
  rw [mem_segment_iff] at hp ⊢
  rw [gromovProduct_eq]
  constructor
  · intro h
    linarith [dist_triangle y p z, dist_comm y p]
  · intro h
    have hf := h4 x y p z
    rw [dist_comm y p] at hf
    have hm : dist x p + dist y z ≤ dist x z + dist p y := by linarith
    rw [max_eq_right hm] at hf
    linarith [dist_triangle x p z]

theorem subsegment_right {a b c p : X} (hb : b ∈ segment a c) (hp : p ∈ segment b c) :
    p ∈ segment a c := by
  rw [mem_segment_iff] at hb hp ⊢
  linarith [dist_triangle a b p, dist_triangle a p c]

theorem subsegment_left {a b c p : X} (hb : b ∈ segment a c) (hp : p ∈ segment b c) :
    b ∈ segment a p := by
  rw [mem_segment_iff] at hb hp ⊢
  linarith [dist_triangle a b p, dist_triangle a p c]

theorem ancestor_of_same_direction (h4 : RealTree.FourPoint X) {r x y z : X}
    (hxy : x ∈ segment r y) (hyz : 0 < gromovProduct x y z) :
    x ∈ segment r z := by
  have hy : gromovProduct x r y = 0 := RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hxy
  have hf := gromov_min_le_of_fourPoint h4 x r z y
  rw [hy, min_le_iff, gromovProduct_comm x z y] at hf
  exact RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr
    (le_antisymm (hf.resolve_right (not_le_of_gt hyz)) (gromovProduct_nonneg ..))

variable [CompactSpace X] [MeasurableSpace X]

/-- Every direction from a deepest point of descendant mass at least `b`, going
away from the root, has mass at most `b`. -/
theorem measure_treeDirection_le_of_deepest (h : TreeMetric X)
    (μ : Measure X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {r x y : X} (hx : x ∈ S) (hy : y ∈ S) (hyx : y ≠ x) (hxy : x ∈ segment r y)
    {b : ℝ≥0∞}
    (hmax : ∀ p ∈ S, dist r x < dist r p → μ (descendants S r p) < b) :
    μ (treeDirection S x y) ≤ b := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x y).1
  have hd : 0 < dist x y := dist_pos.mpr hyx.symm
  let t (n : ℕ) := dist x y / ((n : ℝ) + 1)
  let p (n : ℕ) := γ (t n)
  have ht_pos (n : ℕ) : 0 < t n := div_pos hd (by positivity)
  have ht_mem (n : ℕ) : t n ∈ Icc 0 (dist x y) := by
    refine ⟨(ht_pos n).le, div_le_self hd.le ?_⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ht_anti : Antitone t := by
    intro n m hnm
    apply div_le_div_of_nonneg_left hd.le (by positivity)
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact add_le_add hnm' le_rfl
  have hp_dist (n : ℕ) : dist x (p n) = t n := hγ.dist_left (ht_mem n)
  have hp_seg (n : ℕ) : p n ∈ segment x y := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨t n, ht_mem n, rfl⟩
  have hpS (n : ℕ) : p n ∈ S := hconv x hx y hy (hp_seg n)
  have hx_seg (n : ℕ) : x ∈ segment r (p n) := subsegment_left hxy (hp_seg n)
  have hp_anti {n m : ℕ} (hnm : n ≤ m) : p m ∈ segment r (p n) := by
    apply subsegment_right (hx_seg n)
    change dist x (p m) + dist (γ (t m)) (γ (t n)) = dist x (p n)
    rw [hp_dist m, hp_dist n, hγ.2.2 _ (ht_mem m) _ (ht_mem n),
      abs_of_nonpos (sub_nonpos.mpr (ht_anti hnm))]
    ring
  have hp_union : treeDirection S x y = ⋃ n, descendants S r (p n) := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨hzS, hz : 0 < gromovProduct x y z⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / gromovProduct x y z)
      have htd : t n ≤ gromovProduct x y z := by
        have hn' := (div_lt_iff₀ hz).mp hn
        apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
        linarith only [hn', hz]
      have hpxz : p n ∈ segment x z := (mem_segment_iff_le_gromovProduct h.1 (hp_seg n)).mpr
        ((hp_dist n).trans_le htd)
      exact ⟨n, hzS, subsegment_right (ancestor_of_same_direction h.1 hxy hz) hpxz⟩
    · rintro ⟨n, hzS, hz⟩
      have hpxz : p n ∈ segment x z := mem_segment_trans_right (hx_seg n) hz
      have hle := (mem_segment_iff_le_gromovProduct h.1 (hp_seg n)).mp hpxz
      exact ⟨hzS, ((ht_pos n).trans_eq (hp_dist n).symm).trans_le hle⟩
  rw [hp_union, Monotone.measure_iUnion (fun n m hnm => descendants_antitone_along (hp_anti hnm))]
  refine iSup_le fun n => (hmax _ (hpS n) ?_).le
  have hxpn := mem_segment_iff.mp (hx_seg n)
  rw [← hxpn, hp_dist n]
  linarith [ht_pos n]

end Burning

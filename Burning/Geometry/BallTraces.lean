module

public import Burning.FiniteGeometry

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- Every side of a real-tree triangle is contained in the union of the other sides. -/
theorem segment_subset_union_segments (h4 : RealTree.FourPoint X) (a b c : X) :
    segment a b ⊆ segment a c ∪ segment c b := by
  intro p hp
  rw [mem_segment_iff] at hp
  have h := h4 a b p c
  rw [dist_comm b c, dist_comm b p] at h
  rcases le_max_iff.mp h with h | h
  · right
    rw [mem_segment_iff, dist_comm c p]
    exact le_antisymm (by linarith) (by linarith [dist_triangle c p b, dist_comm p c])
  · left
    rw [mem_segment_iff]
    exact le_antisymm (by linarith) (dist_triangle a p c)

/-- A point closer to the first endpoint belongs to the prefix ending at a farther point. -/
theorem mem_prefix_segment {o x a b : X} (h4 : RealTree.FourPoint X)
    (ha : a ∈ segment o x) (hb : b ∈ segment o x) (hab : dist o a ≤ dist o b) :
    a ∈ segment o b := by
  have ha' : a ∈ segment x o := by rwa [segment_comm]
  have hb' : b ∈ segment x o := by rwa [segment_comm]
  have hdepth : dist x b ≤ dist x a := by
    rw [mem_segment_iff] at ha hb
    rw [dist_comm x a, dist_comm x b]
    linarith
  rw [segment_comm]
  exact mem_segment_of_dist_le h4 hb' ha' hdepth

/-- Metric intervals in a real tree are segment-closed. -/
theorem segment_closed_under_segments (h4 : RealTree.FourPoint X) {o x a b : X}
    (ha : a ∈ segment o x) (hb : b ∈ segment o x) : segment a b ⊆ segment o x := by
  have ordered {u v : X} (hu : u ∈ segment o x) (hv : v ∈ segment o x)
      (huv : dist o u ≤ dist o v) : segment u v ⊆ segment o x := by
    have hu' := mem_segment_iff.mp (mem_prefix_segment h4 hu hv huv)
    have hv' := mem_segment_iff.mp hv
    intro q hq
    rw [mem_segment_iff] at hq ⊢
    exact le_antisymm
      (by linarith [dist_triangle o u q, dist_triangle q v x])
      (dist_triangle o q x)
  rcases le_total (dist o a) (dist o b) with h | h
  · exact ordered ha hb h
  · rw [segment_comm a b]
    exact ordered hb ha h

/-- Points of the finite demand set covered by a particular closed ball. -/
noncomputable def closedBallTrace (D : Finset X) (c : X) (r : ℝ) : Finset X := by
  classical
  exact D.filter (· ∈ closedBall c r)

theorem mem_closedBallTrace {D : Finset X} {c x : X} {r : ℝ} :
    x ∈ closedBallTrace D c r ↔ x ∈ D ∧ x ∈ closedBall c r := by
  classical
  exact Finset.mem_filter

variable [CompactSpace X]

/-- Moving a ball centre to the root-to-demand arc and reducing the radius by the
distance moved leaves its trace on shallower demands unchanged. -/
theorem exists_projected_closedBall_trace (h : TreeMetric X) {D : Set X} {o x c : X} {r : ℝ}
    (hdeep : ∀ y ∈ D, dist o y ≤ dist o x) (hxc : dist c x ≤ r) :
    ∃ a : X, a ∈ segment o x ∧ dist a x ≤ r - dist c a ∧
      D ∩ closedBall c r = D ∩ closedBall a (r - dist c a) := by
  have hcompact : IsCompact (segment o x) := (RealTree.isClosed_segment _ _).isCompact
  have hne : (segment o x).Nonempty := ⟨o, RealTree.left_mem_segment _ _⟩
  have hconv : ∀ a ∈ segment o x, ∀ b ∈ segment o x, segment a b ⊆ segment o x :=
    fun _ ha _ hb ↦ segment_closed_under_segments h.1 ha hb
  obtain ⟨a, ⟨ha, haGate⟩, _⟩ := exists_unique_gate h hcompact hne hconv c
  have hax := haGate x (RealTree.right_mem_segment o x)
  have hao : a ∈ segment o c := by
    rw [segment_comm]
    exact mem_segment_iff.mpr (haGate o (RealTree.left_mem_segment o x)).symm
  have hrad : dist a x ≤ r - dist c a := by linarith
  refine ⟨a, ha, hrad, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_closedBall]
  constructor
  · rintro ⟨hy, hyc⟩
    refine ⟨hy, ?_⟩
    rw [dist_comm y a]
    by_cases hay : a ∈ segment o y
    · have hdepth := hdeep y hy
      rw [mem_segment_iff] at ha hay
      linarith
    · have hac_y := segment_subset_union_segments h.1 o c y hao
      rw [segment_comm y c] at hac_y
      have hac_y := mem_segment_iff.mp (hac_y.resolve_left hay)
      linarith [dist_comm a y, dist_comm y c]
  · rintro ⟨hy, hya⟩
    refine ⟨hy, ?_⟩
    linarith [dist_triangle y a c, dist_comm a c]

/-- Two closed balls containing a deepest demand have nested traces on the demands. -/
theorem deepest_closedBall_traces_nested (h : TreeMetric X) {D : Set X} {o x c d : X}
    {r s : ℝ} (hdeep : ∀ y ∈ D, dist o y ≤ dist o x)
    (hxc : x ∈ closedBall c r) (hxd : x ∈ closedBall d s) :
    D ∩ closedBall c r ⊆ D ∩ closedBall d s ∨
      D ∩ closedBall d s ⊆ D ∩ closedBall c r := by
  obtain ⟨a, ha, har, htracea⟩ := exists_projected_closedBall_trace h hdeep
    (by simpa only [mem_closedBall, dist_comm x c] using hxc)
  obtain ⟨b, hb, hbs, htraceb⟩ := exists_projected_closedBall_trace h hdeep
    (by simpa only [mem_closedBall, dist_comm x d] using hxd)
  rw [htracea, htraceb]
  have ordered {a b : X} {R S : ℝ} (ha : a ∈ segment o x) (hb : b ∈ segment o x)
      (hab : dist o a ≤ dist o b) (haR : dist a x ≤ R) :
      D ∩ closedBall a R ⊆ D ∩ closedBall b S ∨
        D ∩ closedBall b S ⊆ D ∩ closedBall a R := by
    by_cases hR : R + dist a b ≤ S
    · left
      rintro y ⟨hy, hya⟩
      exact ⟨hy, mem_closedBall.mpr
        (by linarith [dist_triangle y a b, mem_closedBall.mp hya])⟩
    · right
      rintro y ⟨hy, hyb⟩
      refine ⟨hy, mem_closedBall.mpr ?_⟩
      have hyb := mem_closedBall.mp hyb
      by_cases hay : a ∈ segment o y
      · have hy' := hdeep y hy
        rw [mem_segment_iff] at hay ha
        rw [dist_comm y a]
        linarith
      · have haob := mem_prefix_segment h.1 ha hb hab
        have hbay := (segment_subset_union_segments h.1 o b y) haob
        rw [segment_comm y b] at hbay
        have hby := mem_segment_iff.mp (hbay.resolve_left hay)
        linarith [dist_comm b a, dist_comm b y, dist_comm a y]
  rcases le_total (dist o a) (dist o b) with h | h
  · exact ordered ha hb h har
  · exact (ordered hb ha h hbs).symm

omit [CompactSpace X] in
/-- Finite demands can be listed once each in order of decreasing depth. -/
theorem exists_decreasing_depth_list (o : X) (D : Finset X) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ D) ∧
      l.Pairwise (fun x y ↦ dist o y ≤ dist o x) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hn : D.Nonempty
    · obtain ⟨x, hx, hdeep⟩ := D.exists_max_image (dist o) hn
      obtain ⟨l, hnodup, hmem, hpair⟩ := ih (D.erase x) (Finset.erase_ssubset hx)
      refine ⟨x :: l, List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_, List.pairwise_cons.mpr ⟨?_, hpair⟩⟩
      · exact fun hxl ↦ Finset.ne_of_mem_erase ((hmem x).mp hxl) rfl
      · intro y
        by_cases hy : y = x
        · subst y
          simp [hx]
        · simp [List.mem_cons, hy, hmem]
      · intro y hy
        exact hdeep y (Finset.mem_of_mem_erase ((hmem y).mp hy))
    · have hD : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst D
      exact ⟨[], by simp⟩

/-- In a compact subtree a set fits in a ball centred in the subtree exactly when its
diameter is at most twice the radius. -/
theorem exists_subtree_closedBall_iff_diam (h : TreeMetric X) {S D : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hDS : D ⊆ S) {r : ℝ} (hr : 0 ≤ r) :
    (∃ c ∈ S, D ⊆ closedBall c r) ↔ diam D ≤ 2 * r := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact diam_le_of_subset_closedBall hr hc
  · intro hdiam
    by_cases hD : D.Nonempty
    · have hdiam' (a : X) (ha : a ∈ D) (b : X) (hb : b ∈ D) :
          dist a b ≤ 2 * r :=
        (dist_le_diam_of_mem (hS.isBounded.subset hDS) ha hb).trans hdiam
      obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le h hD hdiam'
      let p := treeProjection h hS hne hconv c
      have hp : p ∈ S := treeProjection_mem h hS hne hconv c
      refine ⟨p, hp, fun q hq ↦ ?_⟩
      have hcp : dist c q = dist c p + dist p q :=
        dist_eq_dist_treeProjection_add_dist h hS hne hconv (hDS hq)
      have hcq := mem_closedBall.mp (hc hq)
      rw [mem_closedBall]
      linarith [dist_nonneg (x := c) (y := p), dist_comm c q, dist_comm p q]
    · obtain ⟨c, hc⟩ := hne
      exact ⟨c, hc, fun q hq ↦ False.elim (hD ⟨q, hq⟩)⟩

end Burning

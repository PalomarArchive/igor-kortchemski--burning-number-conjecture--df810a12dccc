/-
Deepest-demand greedy equal-radius covers of finite nets in real trees.
-/
module

public import Burning.Descendants
public import Burning.TreeDirections
public import Burning.Geometry.BallTraces

public section

namespace Burning.GreedyBallPacking

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- A radius-`r` cover of finite demands, together with its strictly `2 * r`-separated
marks.  Each centre lies at distance at most `r` from its mark on the root-to-mark arc. -/
structure DeepestCover (S : Set X) (o : X) (D : Finset X) (r : ℝ) where
  marks : Finset X
  centres : X → X
  marks_subset : marks ⊆ D
  centres_mem : ∀ x ∈ marks, centres x ∈ S
  centres_segment : ∀ x ∈ marks, centres x ∈ segment o x
  dist_centres_le : ∀ x ∈ marks, dist (centres x) x ≤ r
  separated : (marks : Set X).Pairwise (fun x y ↦ 2 * r < dist x y)
  cover : ∀ x ∈ D, ∃ m ∈ marks, dist x (centres m) ≤ r

/-- A largest finite strict `2 * r`-separated subset of the demands. -/
@[expose] def IsMaximumPacking (D P : Finset X) (r : ℝ) : Prop :=
  P ⊆ D ∧ (P : Set X).Pairwise (fun x y ↦ 2 * r < dist x y) ∧
    ∀ Q : Finset X, Q ⊆ D →
      (Q : Set X).Pairwise (fun x y ↦ 2 * r < dist x y) → Q.card ≤ P.card

private theorem dist_centre_le_of_depth {o x y c : X} {r : ℝ}
    (h4 : RealTree.FourPoint X) (hc : c ∈ segment o x)
    (hcx : dist c x = min r (dist o x))
    (hdeep : dist o y ≤ dist o x) (hxy : dist x y ≤ 2 * r) : dist y c ≤ r := by
  have hcxle : dist c x ≤ r := by rw [hcx]; exact min_le_left _ _
  by_cases hcy : c ∈ segment o y
  · have hc' := mem_segment_iff.mp hc
    have hcy' := mem_segment_iff.mp hcy
    rw [dist_comm y c]
    linarith
  · have hcyx : c ∈ segment y x := by
      exact ((segment_subset_union_segments h4 o x y) hc).resolve_left hcy
    by_cases hrx : r ≤ dist o x
    · have hcxr : dist c x = r := by rw [hcx, min_eq_left hrx]
      have hcxy : c ∈ segment x y := by rwa [segment_comm] at hcyx
      have hsplit := mem_segment_iff.mp hcxy
      rw [dist_comm x c, hcxr] at hsplit
      rw [dist_comm y c]
      linarith
    · have hxr : dist o x ≤ r := le_of_not_ge hrx
      have hcx' : dist c x = dist o x := by rw [hcx, min_eq_right hxr]
      have hc' := mem_segment_iff.mp hc
      have hco : c = o := by
        have hzero : dist o c = 0 := by linarith
        exact (dist_eq_zero.mp hzero).symm
      exfalso
      apply hcy
      rw [hco]
      exact RealTree.left_mem_segment _ _

private theorem exists_centre_on_root_segment [CompactSpace X] (h : TreeMetric X)
    {o x : X} {r : ℝ} (hr : 0 ≤ r) :
    ∃ c ∈ segment o x, dist c x = min r (dist o x) := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x o).1
  have ht : min r (dist o x) ∈ Icc 0 (dist x o) := by
    rw [dist_comm]
    exact ⟨le_min hr dist_nonneg, min_le_right _ _⟩
  refine ⟨γ (min r (dist o x)), ?_, by simpa only [dist_comm] using hγ.dist_left ht⟩
  · rw [segment_comm, RealTree.segment_eq_image h.1 hγ]
    exact ⟨min r (dist o x), ht, rfl⟩

private theorem exists_deepestCover_aux [CompactSpace X] (h : TreeMetric X)
    {S : Set X} (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {o : X} (ho : o ∈ S) {r : ℝ} (hr : 0 ≤ r) (D : Finset X) (hDS : (D : Set X) ⊆ S) :
    Nonempty (DeepestCover S o D r) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hn : D.Nonempty
    · obtain ⟨x, hxD, hdeep⟩ := D.exists_max_image (dist o) hn
      obtain ⟨c, hcseg, hcx⟩ := exists_centre_on_root_segment h (o := o) (x := x) hr
      have hcxc : dist x c ≤ r := by
        rw [dist_comm, hcx]
        exact min_le_left _ _
      have hcS : c ∈ S := hSconv o ho x (hDS hxD) hcseg
      let D' := D.filter (fun y ↦ r < dist y c)
      have hD'sub : D' ⊆ D := Finset.filter_subset _ _
      have hxD' : x ∉ D' := by
        simp [D', not_lt.mpr hcxc]
      have hD'ss : D' ⊂ D := Finset.filter_ssubset.mpr ⟨x, hxD, not_lt.mpr hcxc⟩
      obtain ⟨C'⟩ := ih D' hD'ss (fun y hy ↦ hDS (hD'sub hy))
      have hxM : x ∉ C'.marks := fun hx ↦ hxD' (C'.marks_subset hx)
      let centres := Function.update C'.centres x c
      have hnew_sep {y : X} (hy : y ∈ C'.marks) : 2 * r < dist x y := by
        have hyD' := C'.marks_subset hy
        have hyD := hD'sub hyD'
        have hyfar : r < dist y c := (Finset.mem_filter.mp hyD').2
        by_contra! hxy
        have hyc := dist_centre_le_of_depth h.1 hcseg hcx (hdeep y hyD) hxy
        exact (not_lt_of_ge hyc) hyfar
      refine ⟨{
        marks := insert x C'.marks
        centres := centres
        marks_subset := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hxD
          · exact hD'sub (C'.marks_subset hy)
        centres_mem := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · simpa [centres] using hcS
          · have hyx : y ≠ x := fun he ↦ hxM (he ▸ hy)
            simpa [centres, hyx] using C'.centres_mem y hy
        centres_segment := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · simpa [centres] using hcseg
          · have hyx : y ≠ x := fun he ↦ hxM (he ▸ hy)
            simpa [centres, hyx] using C'.centres_segment y hy
        dist_centres_le := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · simpa [centres] using (show dist c y ≤ r from by rw [hcx]; exact min_le_left _ _)
          · have hyx : y ≠ x := fun he ↦ hxM (he ▸ hy)
            simpa [centres, hyx] using C'.dist_centres_le y hy
        separated := by
          rw [Finset.coe_insert]
          refine C'.separated.insert fun y hy _ ↦ ⟨hnew_sep hy, ?_⟩
          simpa only [dist_comm] using hnew_sep hy
        cover := by
          intro y hy
          by_cases hyc : r < dist y c
          · have hyD' : y ∈ D' := Finset.mem_filter.mpr ⟨hy, hyc⟩
            obtain ⟨m, hm, hmc⟩ := C'.cover y hyD'
            have hmx : m ≠ x := fun he ↦ hxM (he ▸ hm)
            exact ⟨m, Finset.mem_insert_of_mem hm, by simpa [centres, hmx] using hmc⟩
          · exact ⟨x, Finset.mem_insert_self _ _, by simpa [centres] using le_of_not_gt hyc⟩
      }⟩
    · have hD : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst D
      exact ⟨{
        marks := ∅
        centres := fun _ ↦ o
        marks_subset := by simp
        centres_mem := by simp
        centres_segment := by simp
        dist_centres_le := by simp
        separated := by simp
        cover := by simp
      }⟩

/-- The deepest-demand greedy construction in a nonempty convex compact subtree. -/
theorem exists_deepestCover [CompactSpace X] (h : TreeMetric X)
    {S : Set X} (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {o : X} (ho : o ∈ S) {r : ℝ} (hr : 0 ≤ r) (D : Finset X) (hDS : (D : Set X) ⊆ S) :
    Nonempty (DeepestCover S o D r) :=
  exists_deepestCover_aux h hSconv ho hr D hDS

/-- A maximum strict packing reindexes a deepest greedy cover.  Every greedy ball
contains exactly one point of the maximum packing. -/
theorem maximum_packing_reindexes [CompactSpace X] {S : Set X} {o : X} {D : Finset X}
    {r : ℝ} (C : DeepestCover S o D r) {P : Finset X} (hP : IsMaximumPacking D P r) :
    P.card = C.marks.card ∧
      (∃ e : P ≃ C.marks, ∀ p : P, dist (p : X) (C.centres (e p : X)) ≤ r) ∧
      ∀ z ∈ C.marks, ∃! p, p ∈ P ∧ p ∈ closedBall (C.centres z) r := by
  classical
  obtain ⟨hPD, hPsep, hPmax⟩ := hP
  have hMC : C.marks.card ≤ P.card := hPmax C.marks C.marks_subset C.separated
  choose! m hmM hmc using fun p (hp : p ∈ P) ↦ C.cover p (hPD hp)
  have hmap : Set.MapsTo m (P : Set X) (C.marks : Set X) := fun p hp ↦ hmM p hp
  have hinj : Set.InjOn m (P : Set X) := by
    intro p hp q hq he
    by_contra hpq
    have hsep := hPsep hp hq hpq
    have hp' := hmc p hp
    have hq' := hmc q hq
    rw [he] at hp'
    linarith [dist_triangle p (C.centres (m q)) q, dist_comm q (C.centres (m q))]
  have hPM : P.card ≤ C.marks.card := Finset.card_le_card_of_injOn m hmap hinj
  have hcard : P.card = C.marks.card := le_antisymm hPM hMC
  have hsurj : Set.SurjOn m (P : Set X) (C.marks : Set X) :=
    Finset.surjOn_of_injOn_of_card_le m hmap hinj hMC
  let f : P → C.marks := fun p ↦ ⟨m p, hmM p p.property⟩
  have hfinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    exact hinj p.property q.property (congrArg Subtype.val he)
  have hfc : Fintype.card P = Fintype.card C.marks := by simpa using hcard
  let e : P ≃ C.marks := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfc⟩)
  refine ⟨hcard, ⟨e, fun p ↦ by simpa [e, f] using hmc p p.property⟩, ?_⟩
  intro z hz
  obtain ⟨p, hp, hpm⟩ := hsurj hz
  have hpball : p ∈ closedBall (C.centres z) r := by
    rw [mem_closedBall, ← hpm]
    exact hmc p hp
  refine ⟨p, ⟨hp, hpball⟩, ?_⟩
  intro q hq
  by_contra hqp
  have hsep := hPsep hq.1 hp hqp
  have hp' := mem_closedBall.mp hpball
  have hq' := mem_closedBall.mp hq.2
  linarith [dist_triangle q (C.centres z) p, dist_comm p (C.centres z)]

/-- Increasing a greedy radius by the netting tolerance covers the whole subtree. -/
theorem exists_deepestCover_cover_of_net [CompactSpace X] (h : TreeMetric X)
    {S : Set X} (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {o : X} (ho : o ∈ S) {r δ : ℝ} (hr : 0 ≤ r) (D : Finset X)
    (hDS : (D : Set X) ⊆ S) (hnet : ∀ x ∈ S, ∃ d ∈ D, dist x d ≤ δ) :
    ∃ C : DeepestCover S o D r, ∀ x ∈ S, ∃ m ∈ C.marks, dist x (C.centres m) ≤ r + δ := by
  let C := Classical.choice (exists_deepestCover h hSconv ho hr D hDS)
  refine ⟨C, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hxd⟩ := hnet x hx
  obtain ⟨m, hm, hdm⟩ := C.cover d hd
  exact ⟨m, hm, by linarith [dist_triangle x d (C.centres m)]⟩

end Burning.GreedyBallPacking

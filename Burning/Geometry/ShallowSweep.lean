module

public import Burning.SweepOverlap
public import Burning.Geometry.WalkCovers

public section

namespace Burning

open Set Metric BGW.ContinuumTrees

variable {X ι : Type*} [MetricSpace X] [Fintype ι]

/-- A diameter is parametrized by displacement from its left endpoint.
Each graft is specified by its attachment, its set of points and its height. -/
structure ShallowDiameter (S : Set X) (D H : ℝ) extends ShallowSweepFamily ι H where
  line : ℝ → X
  graft : ι → Set X
  line_mem : ∀ t ∈ Icc 0 D, line t ∈ S
  line_dist : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (line s) (line t) = |s - t|
  point_mem : ∀ i, graft i ⊆ S
  location : ∀ i, position i ∈ Icc 0 D
  through_dist : ∀ i x, x ∈ graft i → ∀ t ∈ Icc 0 D,
    dist x (line t) = dist x (line (position i)) + |position i - t|
  radius_le : ∀ i x, x ∈ graft i → dist x (line (position i)) ≤ height i

namespace ShallowDiameter

variable {S : Set X} {D H : ℝ} (A : ShallowDiameter (ι := ι) S D H)

/-- The interval between the current frontiers, with the grafts still in play. -/
@[expose] def remainder (s : Finset ι) (c d : ℝ) : Set X :=
  A.line '' Icc c d ∪ ⋃ i ∈ s, A.graft i

/-- A ball at the midpoint covers any graft whose padded coordinate lies
in the ball's diameter interval. -/
theorem graft_subset_ball {c u : ℝ} (hc : 0 ≤ c) (hu : u ≤ D) (hcu : c ≤ u)
    {i : ι} (hleft : c ≤ A.toShallowSweepFamily.leftEndpoint i)
    (hright : A.toShallowSweepFamily.rightEndpoint i ≤ u) :
    A.graft i ⊆ closedBall (A.line ((c + u) / 2)) ((u - c) / 2) := by
  intro x hx
  have hmid : (c + u) / 2 ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  rw [mem_closedBall, A.through_dist i x hx _ hmid]
  have hdist := A.radius_le i x hx
  dsimp only [ShallowSweepFamily.leftEndpoint] at hleft
  dsimp only [ShallowSweepFamily.rightEndpoint] at hright
  have habs : |A.position i - (c + u) / 2| ≤ (u - c) / 2 - A.height i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- A sweep ball covers the departing interval and every graft removed by
that step. The new remainder starts at the corrected endpoint. -/
theorem remainder_subset_step {s : Finset ι} {c d w : ℝ} (hH : 0 ≤ H)
    (hc : 0 ≤ c) (hd : d ≤ D) (hw : 0 ≤ w) (hfit : c + w ≤ d)
    (hleft : ∀ i ∈ s, c ≤ A.toShallowSweepFamily.leftEndpoint i) :
    let F := A.toShallowSweepFamily
    let u := c + w
    let c' := F.correctedEndpoint s u
    A.line ((c + u) / 2) ∈ S ∧
      A.remainder s c d ⊆ closedBall (A.line ((c + u) / 2)) (w / 2) ∪
        A.remainder (F.missed s u) c' d := by
  dsimp only
  let u := c + w
  let F := A.toShallowSweepFamily
  have hcu : c ≤ u := by linarith
  have hu : u ≤ D := hfit.trans hd
  have hmid : (c + u) / 2 ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  have hstep := F.sweep_step hw hH hleft
  dsimp only at hstep
  refine ⟨A.line_mem _ hmid, ?_⟩
  intro x hx
  rcases hx with ⟨t, ht, rfl⟩ | hgraft
  · by_cases ht' : t ≤ u
    · left
      rw [mem_closedBall, A.line_dist t ⟨hc.trans ht.1, ht.2.trans hd⟩ _ hmid, abs_le]
      constructor <;> dsimp only [u] at * <;> linarith [ht.1]
    · exact Or.inr (Or.inl ⟨t, ⟨hstep.2.1.trans (le_of_not_ge ht'), ht.2⟩, rfl⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hgraft
    obtain ⟨his, hxg⟩ := mem_iUnion.mp hi
    by_cases hright : F.rightEndpoint i ≤ u
    · left
      have heq : (u - c) / 2 = w / 2 := by dsimp only [u]; ring
      rw [← heq]
      exact A.graft_subset_ball hc hu hcu (hleft i his) hright hxg
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨F.mem_missed.mpr ⟨his, lt_of_not_ge hright⟩, hxg⟩⟩))

/-- If every remaining graft has its padded coordinate in the current
interval, the entire remainder fits in one ball of that interval's width. -/
theorem remainder_subset_ball {s : Finset ι} {c d w : ℝ} (hc : 0 ≤ c) (hd : d ≤ D)
    (hcd : c ≤ d) (hw : d - c ≤ w)
    (hleft : ∀ i ∈ s, c ≤ A.toShallowSweepFamily.leftEndpoint i)
    (hright : ∀ i ∈ s, A.toShallowSweepFamily.rightEndpoint i ≤ d) :
    ∃ z ∈ S, A.remainder s c d ⊆ closedBall z (w / 2) := by
  have hmid : (c + d) / 2 ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  refine ⟨_, A.line_mem _ hmid, (show A.remainder s c d ⊆
    closedBall (A.line ((c + d) / 2)) ((d - c) / 2) from ?_).trans
    (closedBall_subset_closedBall (by linarith))⟩
  rintro x (⟨t, ht, rfl⟩ | hgraft)
  · rw [mem_closedBall, A.line_dist t ⟨hc.trans ht.1, ht.2.trans hd⟩ _ hmid, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hgraft
    obtain ⟨his, hxg⟩ := mem_iUnion.mp hi
    exact A.graft_subset_ball hc hd hcd (hleft i his) (hright i his) hxg

/-- Reversing the diameter allows the same left-to-right argument to be used
for a sweep started at the other end. -/
@[expose] def reverse : ShallowDiameter (ι := ι) S D H where
  position i := D - A.position i
  height := A.height
  height_nonneg := A.height_nonneg
  height_le := A.height_le
  line t := A.line (D - t)
  graft := A.graft
  line_mem _ ht := A.line_mem _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  line_dist s hs t ht := by
    rw [A.line_dist _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ _
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, show D - s - (D - t) = -(s - t) by ring,
      abs_neg]
  point_mem := A.point_mem
  location i := ⟨sub_nonneg.mpr (A.location i).2, sub_le_self _ (A.location i).1⟩
  through_dist i x hx t ht := by
    rw [A.through_dist i x hx _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩,
      sub_sub_cancel, show D - A.position i - t = -(A.position i - (D - t)) by ring,
      abs_neg]
  radius_le i x hx := by simpa only [sub_sub_cancel] using A.radius_le i x hx

@[simp] theorem reverse_leftEndpoint (i : ι) :
    A.reverse.toShallowSweepFamily.leftEndpoint i = D - A.toShallowSweepFamily.rightEndpoint i := by
  change D - A.position i - A.height i = D - (A.position i + A.height i)
  ring

@[simp] theorem reverse_rightEndpoint (i : ι) :
    A.reverse.toShallowSweepFamily.rightEndpoint i = D - A.toShallowSweepFamily.leftEndpoint i := by
  change D - A.position i + A.height i = D - (A.position i - A.height i)
  ring

@[simp] theorem reverse_remainder (s : Finset ι) (c d : ℝ) :
    A.reverse.remainder s (D - d) (D - c) = A.remainder s c d := by
  unfold remainder
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨D - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨D - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
      change A.line (D - (D - t)) = A.line t
      rw [sub_sub_cancel]⟩

end ShallowDiameter

end Burning

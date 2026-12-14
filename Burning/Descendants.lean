module

public import Burning.TreeBridge
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- Points of `S` whose root path passes through `x`. -/
def descendants (S : Set X) (r x : X) : Set X := S ∩ {y | x ∈ segment r y}

theorem mem_descendants {S : Set X} {r x y : X} :
    y ∈ descendants S r x ↔ y ∈ S ∧ x ∈ segment r y := Iff.rfl

theorem descendants_subset {S : Set X} {r x : X} : descendants S r x ⊆ S := inter_subset_left

@[simp]
theorem descendants_root (S : Set X) (r : X) : descendants S r r = S := by
  ext y
  simp [descendants]

theorem isClosed_descendants {S : Set X} (hS : IsClosed S) (r x : X) :
    IsClosed (descendants S r x) :=
  hS.inter (isClosed_eq (continuous_const.add (continuous_const.dist continuous_id))
    (continuous_const.dist continuous_id))

theorem mem_segment_trans_left {a b c d : X} (h₁ : b ∈ segment a c) (h₂ : c ∈ segment a d) :
    b ∈ segment a d := by
  rw [mem_segment_iff] at h₁ h₂ ⊢
  linarith [dist_triangle b c d, dist_triangle a b d]

theorem mem_segment_trans_right {a b c d : X} (h₁ : b ∈ segment a c) (h₂ : c ∈ segment a d) :
    c ∈ segment b d := by
  rw [mem_segment_iff] at h₁ h₂ ⊢
  linarith [dist_triangle b c d, dist_triangle a b d]

theorem descendants_antitone_along {S : Set X} {r x y : X} (hxy : x ∈ segment r y) :
    descendants S r y ⊆ descendants S r x :=
  fun _ hz => ⟨hz.1, mem_segment_trans_left hxy hz.2⟩

variable [CompactSpace X] [MeasurableSpace X]

private theorem isClosed_descendants_superlevel_outerRegular (μ : Measure X) [μ.OuterRegular]
    {S : Set X} (hS : IsClosed S) (r : X) (b : ℝ≥0∞) :
    IsClosed {x | b ≤ μ (descendants S r x)} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxlt : μ (descendants S r x) < b := lt_of_not_ge hx
  obtain ⟨U, hU, hUopen, hUμ⟩ := (descendants S r x).exists_isOpen_lt_of_lt b hxlt
  let F : Set (X × X) := {p | p.2 ∈ S \ U ∧ p.1 ∈ segment r p.2}
  have hF : IsClosed F := by
    refine ((hS.inter hUopen.isClosed_compl).preimage continuous_snd).inter (isClosed_eq ?_ ?_)
    · exact (continuous_const.dist continuous_fst).add (continuous_fst.dist continuous_snd)
    · exact continuous_const.dist continuous_snd
  let V := (Prod.fst '' F)ᶜ
  have hV : IsOpen V := (isClosedMap_fst_of_compactSpace F hF).isOpen_compl
  have hxV : x ∈ V := by
    rintro ⟨⟨w, z⟩, ⟨hzU, hseg⟩, h⟩
    change w = x at h
    subst w
    exact hzU.2 (hU ⟨hzU.1, hseg⟩)
  apply Filter.mem_of_superset (hV.mem_nhds hxV)
  intro w hw
  change ¬ b ≤ μ (descendants S r w)
  apply not_le.mpr
  apply lt_of_le_of_lt (measure_mono ?_) hUμ
  intro z hz
  by_contra hzU
  exact hw (mem_image_of_mem Prod.fst (show (w,z) ∈ F from ⟨⟨hz.1, hzU⟩, hz.2⟩))

variable [BorelSpace X]

/-- The measure of the closed descendant subtree is upper semicontinuous in its root. -/
theorem isClosed_descendants_superlevel (μ : Measure X) {S : Set X} (hS : IsClosed S)
    (hfinite : μ S ≠ ∞) (r : X) (b : ℝ≥0∞) :
    IsClosed {x | b ≤ μ (descendants S r x)} := by
  let ν := μ.restrict S
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hfinite.lt_top⟩
  have he (x : X) : ν (descendants S r x) = μ (descendants S r x) := by
    rw [Measure.restrict_apply (isClosed_descendants hS r x).measurableSet,
      inter_eq_left.mpr descendants_subset]
  simpa only [he] using isClosed_descendants_superlevel_outerRegular ν hS r b

/-- Among points whose descendant subtrees have mass at least `b`, a deepest point exists. -/
theorem exists_deepest_descendants (μ : Measure X) {S : Set X} (hS : IsCompact S)
    (hfinite : μ S ≠ ∞) {r : X} (hr : r ∈ S) {b : ℝ≥0∞} (hb : b ≤ μ S) :
    ∃ x ∈ S, b ≤ μ (descendants S r x) ∧
      ∀ y ∈ S, b ≤ μ (descendants S r y) → dist r y ≤ dist r x := by
  have hc := hS.inter_right (isClosed_descendants_superlevel μ hS.isClosed hfinite r b)
  have hn : (S ∩ {y | b ≤ μ (descendants S r y)}).Nonempty :=
    ⟨r, hr, by simpa using hb⟩
  obtain ⟨x, ⟨hxS, hxb⟩, hmax⟩ := hc.exists_isMaxOn hn
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨x, hxS, hxb, fun y hy hyb => hmax ⟨hy, hyb⟩⟩

end Burning

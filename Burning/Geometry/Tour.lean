module

public import Burning.Geometry.Edges
public import BGW.ContinuumTrees.Coding
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment IsSegment mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- A closed walk through the given set in the specified amount of time,
parametrized so that distance is bounded by elapsed time. -/
structure TimedTreeTour (S : Set X) (duration : ℝ) (root : X) where
  walk : ℝ → X
  nonneg : 0 ≤ duration
  start : walk 0 = root
  finish : walk duration = root
  unitSpeed : LipschitzWith 1 walk
  image : walk '' Icc 0 duration = S

private theorem unitSpeed_iff_ordered {f : ℝ → X} :
    LipschitzWith 1 f ↔ ∀ (s t : ℝ), s ≤ t → dist (f s) (f t) ≤ t - s := by
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h s t hst
    simpa [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] using h s t
  · intro h s t
    rcases le_total s t with hst | hts
    · simpa [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] using h s t hst
    · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts), dist_comm (f t) (f s)] using h t s hts

private theorem unitSpeed_shift {f : ℝ → X} (hf : LipschitzWith 1 f) (c : ℝ) :
    LipschitzWith 1 (fun t => f (t + c)) := by
  refine unitSpeed_iff_ordered.mpr fun s t hst => ?_
  have h := unitSpeed_iff_ordered.mp hf (s + c) (t + c) (by linarith)
  linarith

private noncomputable def glueWalk (f g : ℝ → X) (t : ℝ) : ℝ → X :=
  fun s => if s ≤ t then f s else g s

omit [MetricSpace X] in
private theorem glueWalk_left {f g : ℝ → X} {s t : ℝ} (h : s ≤ t) :
    glueWalk f g t s = f s := by simp [glueWalk, h]

omit [MetricSpace X] in
private theorem glueWalk_right {f g : ℝ → X} {s t : ℝ}
    (hfg : f t = g t) (h : t ≤ s) : glueWalk f g t s = g s := by
  rcases h.eq_or_lt with rfl | h
  · simp [glueWalk, hfg]
  · simp [glueWalk, h.not_ge]

private theorem glueWalk_unitSpeed {f g : ℝ → X} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) (t : ℝ) (hfg : f t = g t) :
    LipschitzWith 1 (glueWalk f g t) := by
  refine unitSpeed_iff_ordered.mpr fun s u hsu => ?_
  by_cases hu : u ≤ t
  · rw [glueWalk_left (hsu.trans hu), glueWalk_left hu]
    exact unitSpeed_iff_ordered.mp hf s u hsu
  · have htu := le_of_lt (lt_of_not_ge hu)
    rw [glueWalk_right hfg htu]
    by_cases hs : s ≤ t
    · rw [glueWalk_left hs]
      calc
        _ ≤ dist (f s) (f t) + dist (g t) (g u) := by simpa only [hfg] using dist_triangle (f s) (f t) (g u)
        _ ≤ (t - s) + (u - t) :=
          add_le_add (unitSpeed_iff_ordered.mp hf _ _ hs) (unitSpeed_iff_ordered.mp hg _ _ htu)
        _ = _ := by ring
    · rw [glueWalk_right hfg (le_of_lt (lt_of_not_ge hs))]
      exact unitSpeed_iff_ordered.mp hg s u hsu

private noncomputable def tent (d : ℝ) (t : ℝ) : ℝ :=
  max (min t (2 * d - t)) 0

private theorem tent_unitSpeed (d : ℝ) : LipschitzWith 1 (tent d) := by
  have reflect : LipschitzWith 1 (fun t : ℝ => 2 * d - t) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have heq : 2 * d - s - (2 * d - t) = t - s := by ring
    rw [Real.dist_eq, Real.dist_eq, heq, abs_sub_comm t s]
    simp
  change LipschitzWith 1 (fun t : ℝ => max (min t (2 * d - t)) 0)
  simpa only [id, max_self] using (LipschitzWith.id.min reflect).max_const 0

private theorem tent_mem {d : ℝ} (hd : 0 ≤ d) (t : ℝ) : tent d t ∈ Icc 0 d := by
  refine ⟨le_max_right _ _, max_le ?_ hd⟩
  rcases le_total t d with ht | ht
  · exact (min_le_left _ _).trans ht
  · exact (min_le_right _ _).trans (by linarith)

private theorem tent_eq_of_first_half {d t : ℝ} (ht : t ∈ Icc 0 d) : tent d t = t := by
  rw [tent, min_eq_left (by linarith [ht.2]), max_eq_left ht.1]

private theorem tent_zero {d : ℝ} (hd : 0 ≤ d) : tent d 0 = 0 :=
  tent_eq_of_first_half ⟨le_rfl, hd⟩

private theorem tent_end {d : ℝ} (hd : 0 ≤ d) : tent d (2 * d) = 0 := by
  rw [tent, sub_self, min_eq_right (by linarith), max_self]

private theorem tent_eq_of_reflected_time {d r : ℝ} (hr : r ∈ Icc 0 d) :
    tent d (2 * d - r) = r := by
  have hr' : 2 * d - (2 * d - r) = r := by ring
  rw [tent, hr', min_eq_right (by linarith [hr.2]), max_eq_left hr.1]

private theorem segment_tent_unitSpeed {p z : X} {γ : ℝ → X} (hg : IsSegment p z γ) :
    LipschitzWith 1 (γ ∘ tent (dist p z)) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Function.comp_apply, Function.comp_apply,
    hg.2.2 _ (tent_mem dist_nonneg _) _ (tent_mem dist_nonneg _), ← Real.dist_eq]
  exact (tent_unitSpeed (dist p z)).dist_le_mul s t

private theorem segment_mem_of_time {p z : X} {γ : ℝ → X} (hg : IsSegment p z γ)
    {t : ℝ} (ht : t ∈ Icc 0 (dist p z)) : γ t ∈ segment p z := by
  rw [mem_segment_iff, hg.dist_left ht, hg.dist_right ht]
  ring

namespace TimedTreeTour

/-- The distances in a depth-first traversal are encoded by the height
above the root and its minimum between the two visits. -/
def HasContourFormula {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
    ∃ u ∈ Icc s t, (∀ v ∈ Icc s t, dist root (w.walk u) ≤ dist root (w.walk v)) ∧
      dist (w.walk s) (w.walk t) =
        dist root (w.walk s) + dist root (w.walk t) - 2 * dist root (w.walk u)

theorem mem_image {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root)
    {t : ℝ} (ht : t ∈ Icc 0 T) : w.walk t ∈ S := by
  exact (congrArg (fun A : Set X => w.walk t ∈ A) w.image).mp (mem_image_of_mem _ ht)

theorem visit {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root)
    {z : X} (hz : z ∈ S) : ∃ t ∈ Icc 0 T, w.walk t = z := by
  rwa [← w.image] at hz

theorem dist_le_elapsed {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root)
    {s t : ℝ} (hst : s ≤ t) : dist (w.walk s) (w.walk t) ≤ t - s :=
  unitSpeed_iff_ordered.mp w.unitSpeed s t hst

theorem dist_le_elapsed_wrap {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root)
    {s t : ℝ} (hs : s ≤ T) (ht : 0 ≤ t) : dist (w.walk s) (w.walk t) ≤ T - s + t := by
  have hleft := w.dist_le_elapsed hs
  have hright := w.dist_le_elapsed ht
  rw [w.finish] at hleft
  rw [w.start, sub_zero] at hright
  exact (dist_triangle _ root _).trans (add_le_add hleft hright)

/-- The distances between successive visits sum to at most the elapsed time. -/
theorem sum_visit_gaps_le {S : Set X} {T : ℝ} {root : X} (w : TimedTreeTour S T root)
    {n : ℕ} (time : Fin (n + 1) → ℝ) (hmono : Monotone time) :
    ∑ i : Fin n, dist (w.walk (time i.castSucc)) (w.walk (time i.succ)) ≤
      time (Fin.last n) - time 0 := by
  have hsumFirst := Fin.sum_univ_succ time
  have hsumLast := Fin.sum_univ_castSucc time
  calc
    _ ≤ ∑ i : Fin n, (time i.succ - time i.castSucc) :=
      Finset.sum_le_sum fun i _ => w.dist_le_elapsed (hmono (by
        exact Fin.le_def.mpr (Nat.le_succ i.val)))
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      linarith

/-- In a closed traversal the distances in a cyclic list of visits
sum to at most the tour duration. -/
theorem sum_visit_gaps_with_wrap_le {S : Set X} {T : ℝ} {root : X}
    (w : TimedTreeTour S T root) {n : ℕ} (time : Fin (n + 1) → ℝ)
    (hmono : Monotone time) (hstart : 0 ≤ time 0) (hend : time (Fin.last n) ≤ T) :
    (∑ i : Fin n, dist (w.walk (time i.castSucc)) (w.walk (time i.succ))) +
      dist (w.walk (time (Fin.last n))) (w.walk (time 0)) ≤ T := by
  have h := add_le_add (w.sum_visit_gaps_le time hmono) (w.dist_le_elapsed_wrap hend hstart)
  linarith

private theorem insert_detour_data {S : Set X} {T τ : ℝ} {root z : X} (w : TimedTreeTour S T root)
    (hτ : τ ∈ Icc 0 T) (tree : RealTree.FourPoint X)
    {γ : ℝ → X} (hg : IsSegment (w.walk τ) z γ) :
    let d := dist (w.walk τ) z
    ∃ out : TimedTreeTour (S ∪ segment (w.walk τ) z) (T + 2 * d) root,
      (∀ t ≤ τ, out.walk t = w.walk t) ∧
      (∀ t ∈ Icc τ (τ + 2 * d), out.walk t = γ (tent d (t - τ))) ∧
      (∀ t ≥ τ + 2 * d, out.walk t = w.walk (t - 2 * d)) ∧
      ∀ a ≤ τ, out.walk '' Icc a (T + 2 * d) =
        w.walk '' Icc a T ∪ segment (w.walk τ) z := by
  let d := dist (w.walk τ) z
  have hd : 0 ≤ d := dist_nonneg
  let detour (t : ℝ) := γ (tent d (t - τ))
  let resume (t : ℝ) := w.walk (t - 2 * d)
  let firstPart := glueWalk w.walk detour τ
  let out := glueWalk firstPart resume (τ + 2 * d)
  have hleft : w.walk τ = detour τ := by
    dsimp only [detour]
    rw [sub_self, tent_zero hd, hg.1]
  have hright : detour (τ + 2 * d) = resume (τ + 2 * d) := by
    dsimp only [detour, resume]
    rw [add_sub_cancel_left, tent_end hd, hg.1, add_sub_cancel_right]
  have hseam : firstPart (τ + 2 * d) = resume (τ + 2 * d) :=
    (glueWalk_right hleft (by linarith)).trans hright
  have hprefix (t : ℝ) (ht : t ≤ τ) : out t = w.walk t := by
    exact (show out t = firstPart t from glueWalk_left (by linarith)).trans (glueWalk_left ht)
  have hmiddle (t : ℝ) (h₁ : τ ≤ t) (h₂ : t ≤ τ + 2 * d) : out t = detour t := by
    exact (glueWalk_left h₂).trans (glueWalk_right hleft h₁)
  have hresume (t : ℝ) (ht : τ + 2 * d ≤ t) : out t = w.walk (t - 2 * d) :=
    glueWalk_right hseam ht
  have hdetour : LipschitzWith 1 detour := by
    convert unitSpeed_shift (segment_tent_unitSpeed hg) (-τ) using 1
    ext t
    simp [detour, sub_eq_add_neg, d]
  have hresumeSpeed : LipschitzWith 1 resume := by
    simpa only [resume, sub_eq_add_neg] using unitSpeed_shift w.unitSpeed (-(2 * d))
  have himageFrom (a : ℝ) (ha : a ≤ τ) : out '' Icc a (T + 2 * d) =
      w.walk '' Icc a T ∪ segment (w.walk τ) z := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h₁ : t ≤ τ
      · rw [hprefix _ h₁]
        exact Or.inl (mem_image_of_mem _ ⟨ht.1, h₁.trans hτ.2⟩)
      · by_cases h₂ : t ≤ τ + 2 * d
        · rw [hmiddle _ (le_of_lt (lt_of_not_ge h₁)) h₂]
          exact Or.inr (segment_mem_of_time hg (tent_mem hd _))
        · rw [hresume _ (le_of_lt (lt_of_not_ge h₂))]
          exact Or.inl (mem_image_of_mem _ ⟨by linarith, by linarith [ht.2]⟩)
    · rintro (⟨t, ht, rfl⟩ | hx)
      · by_cases h₁ : t ≤ τ
        · exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, hprefix _ h₁⟩
        · refine ⟨t + 2 * d, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          rw [hresume _ (by linarith), add_sub_cancel_right]
      · have hx' := mem_segment_iff.mp hx
        let r := dist (w.walk τ) x
        have hr : r ∈ Icc 0 d := ⟨dist_nonneg, by linarith [dist_nonneg (x := x) (y := z)]⟩
        refine ⟨τ + r, ⟨by linarith [hr.1], by linarith [hτ.2, hr.2]⟩, ?_⟩
        rw [hmiddle _ (by linarith [hr.1]) (by linarith [hr.2]), show detour (τ + r) = γ r by
          simp [detour, tent_eq_of_first_half hr]]
        exact RealTree.eq_of_dist_add_dist tree hg hx'
  refine ⟨⟨out, by linarith [w.nonneg], (hprefix _ hτ.1).trans w.start, ?_,
    glueWalk_unitSpeed (glueWalk_unitSpeed w.unitSpeed hdetour τ hleft) hresumeSpeed _ hseam,
    (himageFrom _ hτ.1).trans (congrArg (· ∪ segment (w.walk τ) z) w.image)⟩,
    hprefix, fun t ht => hmiddle t ht.1 ht.2, hresume, himageFrom⟩
  rw [hresume _ (by linarith [hτ.2]), add_sub_cancel_right]
  exact w.finish

/-- Insert an out-and-back segment at a visit to its first endpoint. -/
theorem insert_detour {S : Set X} {T τ : ℝ} {root z : X} (w : TimedTreeTour S T root)
    (hτ : τ ∈ Icc 0 T) (tree : RealTree.FourPoint X)
    {γ : ℝ → X} (hg : IsSegment (w.walk τ) z γ) :
    Nonempty (TimedTreeTour (S ∪ segment (w.walk τ) z) (T + 2 * dist (w.walk τ) z) root) := by
  obtain ⟨out, _⟩ := w.insert_detour_data hτ tree hg
  exact ⟨out⟩

private theorem segment_out_and_back {a b : X} (tree : RealTree.FourPoint X)
    {γ : ℝ → X} (hg : IsSegment a b γ) :
    ∃ w : TimedTreeTour (segment a b) (2 * dist a b) a,
      IsSegment a b w.walk ∧ w.walk '' Icc (dist a b) (2 * dist a b) = segment a b := by
  let d := dist a b
  have hd : 0 ≤ d := dist_nonneg
  let out := γ ∘ tent d
  have hfirst : IsSegment a b out := by
    refine ⟨?_, ?_, fun s hs t ht => ?_⟩
    · change γ (tent d 0) = a
      rw [tent_zero hd, hg.1]
    · change γ (tent d d) = b
      rw [tent_eq_of_first_half ⟨hd, le_rfl⟩, hg.2.1]
    · change dist (γ (tent d s)) (γ (tent d t)) = _
      rw [tent_eq_of_first_half hs, tent_eq_of_first_half ht]
      exact hg.2.2 _ hs _ ht
  have rangeSub : Set.range out ⊆ segment a b := by
    rintro _ ⟨t, rfl⟩
    exact segment_mem_of_time hg (tent_mem hd _)
  have htail : out '' Icc d (2 * d) = segment a b := by
    apply Subset.antisymm ((image_subset_range _ _).trans rangeSub)
    intro x hx
    let r := dist a x
    have hsum := mem_segment_iff.mp hx
    have hr : r ∈ Icc 0 d := ⟨dist_nonneg, by linarith [dist_nonneg (x := x) (y := b)]⟩
    refine ⟨2 * d - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
    change γ (tent d (2 * d - r)) = x
    rw [tent_eq_of_reflected_time hr]
    exact RealTree.eq_of_dist_add_dist tree hg hsum
  have himage : out '' Icc 0 (2 * d) = segment a b :=
    Subset.antisymm ((image_subset_range _ _).trans rangeSub)
      (htail ▸ image_mono (Icc_subset_Icc_left hd))
  refine ⟨⟨out, by linarith, hfirst.1, ?_, segment_tent_unitSpeed hg, himage⟩, hfirst, htail⟩
  change γ (tent d (2 * d)) = a
  rw [tent_end hd, hg.1]

private theorem detour_contour {S : Set X} {T τ : ℝ} {root z : X}
    (w : TimedTreeTour S T root) (hτ : τ ∈ Icc 0 T) (hw : w.HasContourFormula)
    {γ : ℝ → X} (hg : IsSegment (w.walk τ) z γ)
    (hgate : ∀ q ∈ S, dist q z = dist q (w.walk τ) + dist (w.walk τ) z)
    (out : TimedTreeTour (S ∪ segment (w.walk τ) z) (T + 2 * dist (w.walk τ) z) root)
    (hbefore : ∀ t ≤ τ, out.walk t = w.walk t)
    (hmiddle : ∀ t ∈ Icc τ (τ + 2 * dist (w.walk τ) z),
      out.walk t = γ (tent (dist (w.walk τ) z) (t - τ)))
    (hafter : ∀ t ≥ τ + 2 * dist (w.walk τ) z,
      out.walk t = w.walk (t - 2 * dist (w.walk τ) z)) :
    out.HasContourFormula := by
  let d := dist (w.walk τ) z
  have hd : 0 ≤ d := dist_nonneg
  let D := τ + 2 * d
  let oldTime (r : ℝ) := min r (max τ (r - 2 * d))
  let extra (r : ℝ) := tent d (r - τ)
  let oldHeight (r : ℝ) := dist root (w.walk r)
  let newHeight (r : ℝ) := dist root (out.walk r)
  have hbefore' (r : ℝ) (hr : r ≤ τ) : oldTime r = r :=
    min_eq_left (hr.trans (le_max_left _ _))
  have hmiddle' (r : ℝ) (hr : r ∈ Icc τ D) : oldTime r = τ := by
    change min r (max τ (r - 2 * d)) = τ
    rw [max_eq_left (by linarith [hr.2]), min_eq_right hr.1]
  have hafter' (r : ℝ) (hr : D ≤ r) : oldTime r = r - 2 * d := by
    change min r (max τ (r - 2 * d)) = _
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  have hmono : Monotone oldTime := fun _ _ hab =>
    min_le_min hab (max_le_max le_rfl (sub_le_sub_right hab _))
  have hdomain {r : ℝ} (hr : r ∈ Icc 0 (T + 2 * d)) : oldTime r ∈ Icc 0 T := by
    have h₀ := hmono hr.1
    rw [hbefore' _ hτ.1] at h₀
    have h₁ := hmono hr.2
    have hEnd : oldTime (T + 2 * d) = T := by
      rw [hafter' _ (by linarith [hτ.2]), add_sub_cancel_right]
    exact ⟨h₀, h₁.trans_eq hEnd⟩
  have hebefore (r : ℝ) (hr : r ≤ τ) : extra r = 0 := by
    change max (min (r - τ) (2 * d - (r - τ))) 0 = 0
    exact max_eq_right ((min_le_left _ _).trans (sub_nonpos.mpr hr))
  have heafter (r : ℝ) (hr : D ≤ r) : extra r = 0 := by
    change max (min (r - τ) (2 * d - (r - τ))) 0 = 0
    exact max_eq_right ((min_le_right _ _).trans (by linarith))
  have hgated (q : X) (hq : q ∈ S) {r : ℝ} (hr : r ∈ Icc 0 d) :
      dist q (γ r) = dist q (w.walk τ) + r := by
    have h₁ := dist_triangle q (w.walk τ) (γ r)
    rw [hg.dist_left hr] at h₁
    have h₂ := dist_triangle q (γ r) z
    rw [hg.dist_right hr, hgate q hq] at h₂
    exact le_antisymm h₁ (by linarith)
  have hheight (r : ℝ) : newHeight r = oldHeight (oldTime r) + extra r := by
    change dist root (out.walk r) = dist root (w.walk (oldTime r)) + extra r
    by_cases h₁ : r ≤ τ
    · rw [hbefore _ h₁, hbefore' _ h₁, hebefore _ h₁, add_zero]
    · by_cases h₂ : D ≤ r
      · rw [hafter _ h₂, hafter' _ h₂, heafter _ h₂, add_zero]
      · have hr' : r ∈ Icc τ D := ⟨by linarith, by linarith⟩
        rw [hmiddle _ hr', hmiddle' _ hr']
        exact hgated _ (w.start ▸ w.mem_image ⟨le_rfl, w.nonneg⟩) (tent_mem hd _)
  have hnonmiddle (r : ℝ) (hr : r ∉ Icc τ D) :
      out.walk r = w.walk (oldTime r) ∧ extra r = 0 := by
    by_cases h₁ : r ≤ τ
    · exact ⟨(hbefore _ h₁).trans (congrArg w.walk (hbefore' _ h₁).symm), hebefore _ h₁⟩
    · have h₂ : D ≤ r := by by_contra! h₂; exact hr ⟨by linarith, h₂.le⟩
      exact ⟨(hafter _ h₂).trans (congrArg w.walk (hafter' _ h₂).symm), heafter _ h₂⟩
  intro s hs t ht hst
  by_cases hm : s ∈ Icc τ D ∧ t ∈ Icc τ D
  · have hmin (v : ℝ) (hv : v ∈ Icc s t) : min (extra s) (extra t) ≤ extra v := by
      change _ ≤ max (min (v - τ) (2 * d - (v - τ))) 0
      refine (le_min ?_ ?_).trans (le_max_left _ _)
      · have h₁ : extra s ≤ s - τ := by
          exact max_le (min_le_left _ _) (sub_nonneg.mpr hm.1.1)
        exact (min_le_left _ _).trans (h₁.trans (sub_le_sub_right hv.1 _))
      · have h₂ : extra t ≤ 2 * d - (t - τ) := by
          exact max_le (min_le_right _ _) (by linarith [hm.2.2])
        exact (min_le_right _ _).trans (h₂.trans (by linarith [hv.2]))
    have hmidHeight (r : ℝ) (hr : r ∈ Icc s t) : newHeight r = oldHeight τ + extra r := by
      rw [hheight, hmiddle' _ ⟨hm.1.1.trans hr.1, hr.2.trans hm.2.2⟩]
    have hmet : dist (out.walk s) (out.walk t) = |extra s - extra t| := by
      rw [hmiddle _ hm.1, hmiddle _ hm.2]
      exact hg.2.2 _ (tent_mem hd _) _ (tent_mem hd _)
    have hs' : s ∈ Icc s t := ⟨le_rfl, hst⟩
    have ht' : t ∈ Icc s t := ⟨hst, le_rfl⟩
    rcases le_total (extra s) (extra t) with h | h
    · refine ⟨s, hs', ?_, ?_⟩
      · intro v hv
        change newHeight s ≤ newHeight v
        rw [hmidHeight _ hs', hmidHeight _ hv]
        exact add_le_add_right (by simpa only [min_eq_left h] using hmin v hv) _
      · change _ = newHeight s + newHeight t - 2 * newHeight s
        rw [hmet, abs_of_nonpos (sub_nonpos.mpr h), hmidHeight _ hs', hmidHeight _ ht']
        ring
    · refine ⟨t, ht', ?_, ?_⟩
      · intro v hv
        change newHeight t ≤ newHeight v
        rw [hmidHeight _ ht', hmidHeight _ hv]
        exact add_le_add_right (by simpa only [min_eq_right h] using hmin v hv) _
      · change _ = newHeight s + newHeight t - 2 * newHeight t
        rw [hmet, abs_of_nonneg (sub_nonneg.mpr h), hmidHeight _ hs', hmidHeight _ ht']
        ring
  · obtain ⟨u, hu, hleast, hmet⟩ := hw (oldTime s) (hdomain hs) (oldTime t) (hdomain ht) (hmono hst)
    have htime_le (r : ℝ) : oldTime r ≤ r := min_le_left _ _
    have hmid_lower (r : ℝ) (hr : τ ≤ r) : τ ≤ oldTime r := le_min hr (le_max_left _ _)
    have hmid_upper (r : ℝ) (hr : r ≤ D) : oldTime r ≤ τ :=
      (min_le_right _ _).trans (max_le le_rfl (by linarith))
    have hlift : ∃ v ∈ Icc s t, oldTime v = u ∧ extra v = 0 := by
      rcases lt_trichotomy u τ with hu₁ | heq | hu₂
      · have hs' : s ≤ τ := by
          by_contra! hh
          exact ((hmid_lower s hh.le).trans hu.1).not_gt hu₁
        have hsu := hu.1
        rw [hbefore' _ hs'] at hsu
        exact ⟨u, ⟨hsu, hu.2.trans (htime_le t)⟩, hbefore' _ hu₁.le, hebefore _ hu₁.le⟩
      · have hsu : oldTime s ≤ τ := hu.1.trans_eq heq
        have hut : τ ≤ oldTime t := heq.symm.trans_le hu.2
        by_cases hs' : s ≤ τ
        · exact ⟨τ, ⟨hs', hut.trans (htime_le t)⟩,
            (hbefore' _ le_rfl).trans heq.symm, hebefore _ le_rfl⟩
        · have ht' : D ≤ t := by
            by_contra! hh
            exact hm ⟨⟨by linarith, hst.trans hh.le⟩, ⟨by linarith, hh.le⟩⟩
          have hs'' : s ≤ D := by
            by_contra! hh
            have h := hsu
            rw [hafter' _ hh.le] at h
            linarith
          refine ⟨D, ⟨hs'', ht'⟩, ?_, heafter _ le_rfl⟩
          rw [hafter' _ le_rfl]
          simp [D, ← heq]
      · have ht' : D ≤ t := by
          by_contra! hh
          exact (hu.2.trans (hmid_upper t hh.le)).not_gt hu₂
        have hut := hu.2
        rw [hafter' _ ht'] at hut
        have hlate : D ≤ u + 2 * d := by linarith
        have hsu : s ≤ u + 2 * d := by
          by_cases hsd : s ≤ D
          · exact hsd.trans hlate
          · have h := hu.1
            rw [hafter' _ (by linarith)] at h
            linarith
        refine ⟨u + 2 * d, ⟨hsu, by linarith⟩, ?_, heafter _ hlate⟩
        rw [hafter' _ hlate, add_sub_cancel_right]
    obtain ⟨v, hv, hva, hve⟩ := hlift
    have hdist : dist (out.walk s) (out.walk t) =
        dist (w.walk (oldTime s)) (w.walk (oldTime t)) + extra s + extra t := by
      by_cases hms : s ∈ Icc τ D
      · have hmt : t ∉ Icc τ D := fun h => hm ⟨hms, h⟩
        obtain ⟨hw', he'⟩ := hnonmiddle t hmt
        rw [hmiddle _ hms, hmiddle' _ hms, hw', he', add_zero,
          dist_comm (γ _) (w.walk (oldTime t)), dist_comm (w.walk τ) (w.walk (oldTime t))]
        exact hgated _ (w.mem_image (hdomain ht)) (tent_mem hd _)
      · obtain ⟨hw', he'⟩ := hnonmiddle s hms
        by_cases hmt : t ∈ Icc τ D
        · rw [hmiddle _ hmt, hmiddle' _ hmt, hw', he', add_zero]
          exact hgated _ (w.mem_image (hdomain hs)) (tent_mem hd _)
        · obtain ⟨hw'', he''⟩ := hnonmiddle t hmt
          rw [hw', hw'', he', he'', add_zero, add_zero]
    refine ⟨v, hv, ?_, ?_⟩
    · intro r hr
      change newHeight v ≤ newHeight r
      rw [hheight v, hheight r, hva, hve, add_zero]
      exact (hleast _ ⟨hmono hr.1, hmono hr.2⟩).trans
        (le_add_of_nonneg_right (tent_mem hd _).1)
    · change _ = newHeight s + newHeight t - 2 * newHeight v
      rw [hdist, hheight s, hheight t, hheight v, hva, hve, add_zero, hmet]
      dsimp only [oldHeight]
      ring

/-- Rebase a closed tour at any of its visits, without changing its duration
or visited set. -/
theorem rotate {S : Set X} {T τ : ℝ} {root : X} (w : TimedTreeTour S T root)
    (hτ : τ ∈ Icc 0 T) : Nonempty (TimedTreeTour S T (w.walk τ)) := by
  let cut := T - τ
  let before (t : ℝ) := w.walk (t + τ)
  let after (t : ℝ) := w.walk (t - cut)
  let out := glueWalk before after cut
  have hcut : 0 ≤ cut := sub_nonneg.mpr hτ.2
  have hcutT : cut ≤ T := by dsimp only [cut]; linarith [hτ.1]
  have htime : cut + τ = T := sub_add_cancel T τ
  have htime' : T - cut = τ := sub_sub_cancel T τ
  have hseam : before cut = after cut := by
    change w.walk (cut + τ) = w.walk (cut - cut)
    rw [htime, sub_self, w.finish, w.start]
  have hw₁ : LipschitzWith 1 before := unitSpeed_shift w.unitSpeed τ
  have hw₂ : LipschitzWith 1 after := by
    simpa only [after, sub_eq_add_neg] using unitSpeed_shift w.unitSpeed (-cut)
  have hearly (t : ℝ) (ht : t ≤ cut) : out t = w.walk (t + τ) := glueWalk_left ht
  have hlate (t : ℝ) (ht : cut ≤ t) : out t = w.walk (t - cut) := glueWalk_right hseam ht
  refine ⟨⟨out, w.nonneg, ?_, ?_, glueWalk_unitSpeed hw₁ hw₂ cut hseam, ?_⟩⟩
  · rw [hearly _ hcut, zero_add]
  · rw [hlate _ hcutT, htime']
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t ≤ cut
      · rw [hearly _ h]
        exact w.mem_image ⟨by linarith [ht.1, hτ.1], by linarith⟩
      · have h' := le_of_lt (lt_of_not_ge h)
        rw [hlate _ h']
        exact w.mem_image ⟨sub_nonneg.mpr h', by linarith [ht.2]⟩
    · intro hx
      obtain ⟨t, ht, rfl⟩ := w.visit hx
      by_cases h : τ ≤ t
      · refine ⟨t - τ, ⟨sub_nonneg.mpr h, by linarith [ht.2]⟩, ?_⟩
        rw [hearly _ (by linarith [ht.2]), sub_add_cancel]
      · refine ⟨cut + t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        rw [hlate _ (by linarith [ht.1]), add_sub_cancel_left]

/-- Follow any time interval of a walk and return along the same route.
The image is exactly the image over that interval. -/
theorem retrace {walk : ℝ → X} (hw : LipschitzWith 1 walk) {a b : ℝ} (hab : a ≤ b) :
    Nonempty (TimedTreeTour (walk '' Icc a b) (2 * (b - a)) (walk a)) := by
  let d := b - a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  let out (t : ℝ) := walk (tent d t + a)
  have hunit : LipschitzWith 1 out := by
    change LipschitzWith 1 ((fun t => walk (t + a)) ∘ tent d)
    simpa only [one_mul] using (unitSpeed_shift hw a).comp (tent_unitSpeed d)
  refine ⟨⟨out, by linarith, by simp [out, tent_zero hd], ?_, hunit, ?_⟩⟩
  · change walk (tent d (2 * d) + a) = walk a
    rw [tent_end hd, zero_add]
  · ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      have ht := tent_mem hd t
      exact ⟨tent d t + a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      dsimp only [out]
      rw [tent_eq_of_first_half (show t - a ∈ Icc 0 d from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩), sub_add_cancel]

end TimedTreeTour

private theorem span_one (x : Fin 1 → X) : span x = {x 0} := by
  ext q
  constructor
  · intro hq
    change q ∈ RealTree.span x at hq
    simp only [RealTree.span, mem_iUnion] at hq
    obtain ⟨i, j, hq⟩ := hq
    rw [Fin.eq_zero i, Fin.eq_zero j, mem_segment_iff, dist_self] at hq
    exact mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm
      (by linarith [dist_nonneg (x := x 0) (y := q)]) dist_nonneg))
  · intro hq
    rw [mem_singleton_iff.mp hq]
    exact RealTree.sample_mem_span x 0

private theorem spanLength_succ {n : ℕ} (x : Fin (n + 2) → X) :
    spanLength x = spanLength (Fin.init x) +
      infDist (x (Fin.last (n + 1))) (span (Fin.init x)) := by
  unfold spanLength
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem eq_of_mem_segment_self {a q : X} (h : q ∈ segment a a) : q = a := by
  have hh := mem_segment_iff.mp h
  rw [dist_self] at hh
  exact dist_eq_zero.mp (le_antisymm (by linarith [dist_nonneg (x := a) (y := q)]) dist_nonneg)

private theorem span_two (x : Fin 2 → X) : span x = segment (x 0) (x 1) := by
  change RealTree.span x = _
  ext q
  constructor
  · intro hq
    simp only [RealTree.span, mem_iUnion] at hq
    obtain ⟨i, j, hq⟩ := hq
    fin_cases i <;> fin_cases j
    · rw [show q = x 0 from eq_of_mem_segment_self hq]
      exact RealTree.left_mem_segment _ _
    · exact hq
    · rwa [RealTree.segment_comm] at hq
    · rw [show q = x 1 from eq_of_mem_segment_self hq]
      exact RealTree.right_mem_segment _ _
  · intro hq
    exact mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 hq)

private theorem spanLength_two (x : Fin 2 → X) : spanLength x = dist (x 0) (x 1) := by
  have hz : spanLength (Fin.init x) = 0 := by simp [spanLength]
  rw [spanLength_succ, hz, zero_add, span_one, infDist_singleton]
  exact dist_comm _ _

variable [CompactSpace X]

/-- A finite span has a closed unit-speed traversal from its first sample
of duration exactly twice its skeletal length. The rooted heights encode
distances by their minima between visits. -/
theorem span_timedTreeTour_contour (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) :
    ∃ w : TimedTreeTour (span x) (2 * spanLength x) (x 0), w.HasContourFormula := by
  induction n with
  | zero =>
    have hlen : spanLength x = 0 := by simp [spanLength]
    rw [span_one x, hlen, mul_zero]
    let w : TimedTreeTour {x 0} 0 (x 0) :=
      ⟨fun _ => x 0, le_rfl, rfl, rfl, LipschitzWith.const' _, by simp⟩
    refine ⟨w, fun s _ t _ hst => ⟨s, ⟨le_rfl, hst⟩, ?_, ?_⟩⟩
    · intros
      exact le_rfl
    · simp [w]
  | succ n ih =>
    let g := fun a b => ((treeMetric_iff X).mp tree a b).1
    let z := x (Fin.last (n + 1))
    let p := RealTree.spanProjection tree.1 g (Fin.init x) z
    have hp : p ∈ span (Fin.init x) := RealTree.spanProjection_mem tree.1 g _ _
    have hsplit : span x = span (Fin.init x) ∪ segment p z := (span_eq_union_last_segment tree x).1
    have hlen : spanLength x = spanLength (Fin.init x) + dist p z := by
      rw [spanLength_succ]
      change spanLength (Fin.init x) + infDist z (RealTree.span (Fin.init x)) = _
      rw [← RealTree.dist_spanProjection tree.1 g, dist_comm z]
    obtain ⟨w, hw⟩ := ih (Fin.init x)
    obtain ⟨τ, hτ, heq⟩ := w.visit hp
    obtain ⟨γ, hg⟩ := g (w.walk τ) z
    have hgate (q : X) (hq : q ∈ span (Fin.init x)) :
        dist q z = dist q (w.walk τ) + dist (w.walk τ) z := by
      have h := RealTree.dist_eq_dist_spanProjection_add_dist tree.1 g (Fin.init x) z hq
      change dist z q = dist z p + dist p q at h
      rwa [heq, dist_comm q z, dist_comm q p, dist_comm p z, add_comm]
    rw [hsplit, hlen, mul_add, ← heq]
    obtain ⟨out, hbefore, hmiddle, hafter, _⟩ := w.insert_detour_data hτ tree.1 hg
    exact ⟨out, TimedTreeTour.detour_contour w hτ hw hg hgate out hbefore hmiddle hafter⟩

/-- A unit-speed traversal of the whole span in twice its skeletal length. -/
theorem span_timedTreeTour (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) :
    Nonempty (TimedTreeTour (span x) (2 * spanLength x) (x 0)) := by
  obtain ⟨w, _⟩ := span_timedTreeTour_contour tree x
  exact ⟨w⟩

/-- The starting point of the traversal can be any point of the span,
including an interior point of an edge. -/
theorem span_timedTreeTour_from (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {root : X} (hroot : root ∈ span x) :
    Nonempty (TimedTreeTour (span x) (2 * spanLength x) root) := by
  obtain ⟨w⟩ := span_timedTreeTour tree x
  obtain ⟨τ, hτ, hr⟩ := w.visit hroot
  exact hr ▸ w.rotate hτ

/-- A tour whose initial portion follows the geodesic from the first to
the second sample before making its first detour. The return portion
still visits every point of the span. -/
theorem span_timedTreeTour_first_segment (tree : TreeMetric X) {n : ℕ}
    (x : Fin (n + 2) → X) :
    ∃ w : TimedTreeTour (span x) (2 * spanLength x) (x 0),
      IsSegment (x 0) (x 1) w.walk ∧
      w.walk '' Icc (dist (x 0) (x 1)) (2 * spanLength x) = span x := by
  let g := fun a b => ((treeMetric_iff X).mp tree a b).1
  induction n with
  | zero =>
    obtain ⟨γ, hg⟩ := g (x 0) (x 1)
    rw [span_two, spanLength_two]
    exact TimedTreeTour.segment_out_and_back tree.1 hg
  | succ n ih =>
    let z := x (Fin.last (n + 2))
    let p := RealTree.spanProjection tree.1 g (Fin.init x) z
    let D := dist (x 0) (x 1)
    have hp : p ∈ span (Fin.init x) := RealTree.spanProjection_mem tree.1 g _ _
    have hsplit : span x = span (Fin.init x) ∪ segment p z := (span_eq_union_last_segment tree x).1
    have hlen : spanLength x = spanLength (Fin.init x) + dist p z := by
      rw [spanLength_succ]
      change spanLength (Fin.init x) + infDist z (RealTree.span (Fin.init x)) = _
      rw [← RealTree.dist_spanProjection tree.1 g, dist_comm z]
    obtain ⟨w, hwseg, hwtail⟩ := ih (Fin.init x)
    change IsSegment (x 0) (x 1) w.walk at hwseg
    change w.walk '' Icc D (2 * spanLength (Fin.init x)) = _ at hwtail
    obtain ⟨τ, hτ, heq⟩ : p ∈ w.walk '' Icc D (2 * spanLength (Fin.init x)) := by rwa [hwtail]
    have hτ' : τ ∈ Icc 0 (2 * spanLength (Fin.init x)) := ⟨dist_nonneg.trans hτ.1, hτ.2⟩
    obtain ⟨γ, hg⟩ := g (w.walk τ) z
    obtain ⟨out, hearly, _, _, htail⟩ := w.insert_detour_data hτ' tree.1 hg
    rw [hsplit, hlen, mul_add, ← heq]
    refine ⟨out, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (hearly _ hτ'.1).trans hwseg.1
    · exact (hearly _ hτ.1).trans hwseg.2.1
    · intro s hs t ht
      rw [hearly _ (hs.2.trans hτ.1), hearly _ (ht.2.trans hτ.1)]
      exact hwseg.2.2 _ hs _ ht
    · rw [htail _ hτ.1, hwtail]

/-- In a real tree, a finite span containing two given points has a tour
starting at the first and initially following their geodesic. -/
theorem span_timedTreeTour_via (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {a b : X} (ha : a ∈ span x) (hb : b ∈ span x) :
    ∃ w : TimedTreeTour (span x) (2 * spanLength x) a,
      IsSegment a b w.walk ∧ w.walk '' Icc (dist a b) (2 * spanLength x) = span x := by
  let firstTwo : Fin (n + 2) → X := Fin.cons b x
  let y : Fin (n + 3) → X := Fin.cons a firstTwo
  let g := fun a b => ((treeMetric_iff X).mp tree a b).1
  have hyn (i : Fin (n + 3)) : y i ∈ span x := by
    refine Fin.cases ha (fun j => ?_) i
    simp only [y, firstTwo, Fin.cons_succ]
    exact Fin.cases hb (fun k => RealTree.sample_mem_span x k) j
  have hspan : span y = span x := by
    change RealTree.span y = RealTree.span x
    apply Subset.antisymm
    · intro q hq
      simp only [RealTree.span, mem_iUnion] at hq
      obtain ⟨i, j, hq⟩ := hq
      exact RealTree.segment_subset_span tree.1 g x (hyn i) (hyn j) hq
    · intro q hq
      simp only [RealTree.span, mem_iUnion] at hq ⊢
      obtain ⟨i, j, hq⟩ := hq
      exact ⟨i.succ.succ, j.succ.succ, hq⟩
  have hlen : spanLength y = spanLength x := by
    have h := (lengthLE_span_iff tree y (spanLength y)).mpr le_rfl
    have h' := (lengthLE_span_iff tree x (spanLength x)).mpr le_rfl
    rw [hspan] at h
    rw [← hspan] at h'
    exact le_antisymm ((lengthLE_span_iff tree y _).mp h') ((lengthLE_span_iff tree x _).mp h)
  rw [← hspan, ← hlen]
  exact span_timedTreeTour_first_segment tree y

omit [CompactSpace X] in
/-- Pad a depth-first tour at the root and normalize time to the unit interval.
The padding duration gives a Lipschitz bound on the height, and the coded
distances agree with the distances of the visited points. -/
theorem TimedTreeTour.normalized_contour {S : Set X} {T : ℝ} {root : X}
    (w : TimedTreeTour S T root) (hw : w.HasContourFormula) {cap : NNReal} (hcap : T ≤ (cap : ℝ)) :
    ∃ (height : C(unitInterval, ℝ)) (path : C(unitInterval, X)),
      LipschitzWith cap height ∧ (∀ t, 0 ≤ height t) ∧ height 0 = 0 ∧ height 1 = 0 ∧
      Set.range path = S ∧ ∀ s t, Coding.codingDist height s t = dist (path s) (path t) := by
  let time (s : ℝ) := min ((cap : ℝ) * s) T
  have hlip₀ : LipschitzWith cap (fun s : ℝ => (cap : ℝ) * s) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    simp only [abs_of_nonneg (show (0 : ℝ) ≤ cap from cap.property), le_refl]
  have hlip : LipschitzWith cap time := hlip₀.min_const T
  have hmono : Monotone time := fun _ _ hst =>
    min_le_min (mul_le_mul_of_nonneg_left hst cap.property) le_rfl
  have htime₀ : time 0 = 0 := by simp [time, w.nonneg]
  have htime₁ : time 1 = T := by simp [time, hcap]
  have hdom (s : unitInterval) : time s.val ∈ Icc 0 T :=
    ⟨le_min (mul_nonneg cap.property s.property.1) w.nonneg, min_le_right _ _⟩
  have htimeLip : LipschitzWith cap (time ∘ (Subtype.val : unitInterval → ℝ)) := by
    simpa only [mul_one] using hlip.comp isometry_subtype_coe.lipschitzWith
  let points (s : unitInterval) := w.walk (time s.val)
  have hpLip : LipschitzWith cap points := by
    change LipschitzWith cap (w.walk ∘ (time ∘ (Subtype.val : unitInterval → ℝ)))
    simpa only [one_mul] using w.unitSpeed.comp htimeLip
  let path : C(unitInterval, X) := ⟨points, hpLip.continuous⟩
  let height : C(unitInterval, ℝ) :=
    ⟨fun s => dist root (path s), continuous_const.dist path.continuous⟩
  have hhLip : LipschitzWith cap height := by
    change LipschitzWith cap (dist root ∘ points)
    simpa only [one_mul] using (LipschitzWith.dist_right root).comp hpLip
  refine ⟨height, path, hhLip, fun _ => dist_nonneg, ?_, ?_, ?_, ?_⟩
  · change dist root (w.walk (time 0)) = 0
    rw [htime₀, w.start, dist_self]
  · change dist root (w.walk (time 1)) = 0
    rw [htime₁, w.finish, dist_self]
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact w.mem_image (hdom t)
    · intro hx
      obtain ⟨r, hr, heq⟩ := w.visit hx
      have hr' : r ∈ Icc (time 0) (time 1) := by rwa [htime₀, htime₁]
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc zero_le_one hlip.continuous.continuousOn hr'
      refine ⟨⟨s, hs⟩, ?_⟩
      change w.walk (time s) = x
      rwa [hs']
  · have ordered (s t : unitInterval) (hst : s ≤ t) :
        Coding.codingDist height s t = dist (path s) (path t) := by
      obtain ⟨r, hr, hmin, hdist⟩ := hw (time s.val) (hdom s) (time t.val) (hdom t) (hmono hst)
      obtain ⟨u, hu, heq⟩ := intermediate_value_Icc (show s.val ≤ t.val from hst)
        hlip.continuous.continuousOn hr
      let uI : unitInterval := ⟨u, ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩⟩
      have huI : uI ∈ uIcc s t := by
        rw [uIcc_of_le hst]
        exact hu
      have hminEq : Coding.intervalMin height s t = height uI := by
        refine le_antisymm (Coding.intervalMin_le height s t huI) (Coding.le_intervalMin height s t ?_)
        intro v hv
        rw [uIcc_of_le hst] at hv
        change dist root (w.walk (time u)) ≤ dist root (w.walk (time v.val))
        rw [heq]
        exact hmin _ ⟨hmono hv.1, hmono hv.2⟩
      rw [Coding.codingDist, hminEq]
      change dist root (w.walk (time s.val)) + dist root (w.walk (time t.val)) -
        2 * dist root (w.walk (time u)) = dist (w.walk (time s.val)) (w.walk (time t.val))
      rw [heq]
      exact hdist.symm
    intro s t
    rcases le_total s t with hst | hts
    · exact ordered s t hst
    · rw [Coding.codingDist_comm, dist_comm]
      exact ordered t s hts

/-- Every finite span with double length bounded by a fixed duration has a
normalized contour with that uniform Lipschitz bound. -/
theorem span_normalized_contour (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {cap : NNReal} (hcap : 2 * spanLength x ≤ (cap : ℝ)) :
    ∃ (height : C(unitInterval, ℝ)) (path : C(unitInterval, X)),
      LipschitzWith cap height ∧ (∀ t, 0 ≤ height t) ∧ height 0 = 0 ∧ height 1 = 0 ∧
      Set.range path = span x ∧ ∀ s t, Coding.codingDist height s t = dist (path s) (path t) := by
  obtain ⟨w, hw⟩ := span_timedTreeTour_contour tree x
  exact w.normalized_contour hw hcap

private theorem spaced_times_card_mul_le {ι : Type*} [Fintype ι]
    {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) (time : ι → ℝ)
    (hinterval : ∀ i, a ≤ time i ∧ time i + d ≤ b)
    (hsep : ∀ i j, i ≠ j → d ≤ |time i - time j|) :
    (Fintype.card ι : ℝ) * d ≤ b - a := by
  let box (i : ι) := Set.Ioc (time i) (time i + d)
  have hdis : Pairwise (fun i j => Disjoint (box i) (box j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have h := hsep i j hij
    rcases le_total (time i) (time j) with hh | hh
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hh)] at h
      linarith [hi.2, hj.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
      linarith [hi.1, hj.2]
  have hsub : (⋃ i, box i) ⊆ Icc a b := by
    intro t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    exact ⟨(hinterval i).1.trans hi.1.le, hi.2.trans (hinterval i).2⟩
  have hsum : (∑ _ : ι, ENNReal.ofReal d) ≤ ENNReal.ofReal (b - a) := calc
    _ = ∑ i, MeasureTheory.volume (box i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [box, Real.volume_Ioc]
    _ = MeasureTheory.volume (⋃ i, box i) := by
      rw [MeasureTheory.measure_iUnion hdis (fun _ => measurableSet_Ioc), tsum_fintype]
    _ ≤ MeasureTheory.volume (Icc a b) := MeasureTheory.measure_mono hsub
    _ = _ := Real.volume_Icc
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hd)] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hsum

private theorem card_subtype_ne_real {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Fintype.card {j : ι // j ≠ i} : ℝ) = (Fintype.card ι : ℝ) - 1 := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.cast_sub hcard, Nat.cast_one]

/-- Begin at the root and visit a prescribed first mark. The outward and
return distances and all the gaps between marks fit in twice the length.
When there are at least two marks the first and last ones are distinct. -/
theorem span_tour_rooted_gap_bound (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    {ι : Type*} [Fintype ι] (mark : ι → X) (hmark : ∀ i, mark i ∈ span sample)
    {root : X} (hroot : root ∈ span sample) (first : ι) {gap : ℝ} (hgap : 0 < gap)
    (hsep : ∀ i j, i ≠ j → gap ≤ dist (mark i) (mark j)) :
    ∃ last : ι, (1 < Fintype.card ι → first ≠ last) ∧
      dist root (mark first) + dist root (mark last) +
        ((Fintype.card ι : ℝ) - 1) * gap ≤ 2 * spanLength sample := by
  classical
  obtain ⟨tour, hout, htail⟩ := span_timedTreeTour_via tree sample hroot (hmark first)
  let a := dist root (mark first)
  let T := 2 * spanLength sample
  have htail' : ∀ i, mark i ∈ tour.walk '' Icc a T := by
    intro i
    rw [htail]
    exact hmark i
  have haT : a ≤ T := by
    obtain ⟨t, ht, _⟩ := htail' first
    exact ht.1.trans ht.2
  have htime (i : ι) : ∃ t ∈ Icc a T, tour.walk t = mark i ∧ (i = first → t = a) := by
    by_cases h : i = first
    · exact ⟨a, ⟨le_rfl, haT⟩, hout.2.1.trans (congrArg mark h).symm, fun _ => rfl⟩
    · obtain ⟨t, ht, hr⟩ := htail' i
      exact ⟨t, ht, hr, fun hh => (h hh).elim⟩
  choose time hdomain hvisit hfirst using htime
  have hspacing (i j : ι) (hij : i ≠ j) : gap ≤ |time i - time j| := by
    have h := tour.unitSpeed.dist_le_mul (time i) (time j)
    rw [hvisit, hvisit, Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact (hsep i j hij).trans h
  obtain ⟨last, _, hlast⟩ := (Finset.univ : Finset ι).exists_max_image time
    ⟨first, Finset.mem_univ _⟩
  have hlastMax (i : ι) : time i ≤ time last := hlast _ (Finset.mem_univ _)
  have hne (hone : 1 < Fintype.card ι) : first ≠ last := by
    intro h
    have : Nontrivial ι := ⟨Fintype.one_lt_card_iff.mp hone⟩
    obtain ⟨i, hi⟩ := exists_ne first
    have hle := hlastMax i
    rw [← h, hfirst first rfl] at hle
    have heq : time i = a := le_antisymm hle (hdomain i).1
    have hbad := hspacing i first hi
    rw [heq, hfirst first rfl, sub_self, abs_zero] at hbad
    linarith
  have hbound := spaced_times_card_mul_le (hdomain last).1 hgap.le
    (fun i : {i : ι // i ≠ last} => time i.val)
    (fun i => ⟨(hdomain i.val).1, by
      have h := hspacing i.val last i.property
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hlastMax i.val))] at h
      linarith⟩)
    (fun i j hij => hspacing i.val j.val (fun h => hij (Subtype.ext h)))
  rw [card_subtype_ne_real last] at hbound
  have hreturn := tour.dist_le_elapsed (hdomain last).2
  rw [hvisit last, tour.finish, dist_comm (mark last) root] at hreturn
  exact ⟨last, hne, by linarith⟩

/-- Force the distance of a prescribed pair into the traversal budget,
with all remaining cyclic gaps bounded below by the separation. -/
theorem span_tour_prescribed_pair_gap_bound (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) {ι : Type*} [Fintype ι] (mark : ι → X)
    (hmark : ∀ i, mark i ∈ span sample) {gap : ℝ} (hgap : 0 < gap)
    (hsep : ∀ i j, i ≠ j → gap ≤ dist (mark i) (mark j))
    {i j : ι} (hij : i ≠ j) :
    dist (mark i) (mark j) + ((Fintype.card ι : ℝ) - 1) * gap ≤ 2 * spanLength sample := by
  classical
  let rest := fun a : {a : ι // a ≠ i} => mark a.val
  obtain ⟨last, _, h⟩ := span_tour_rooted_gap_bound tree sample rest
    (fun a => hmark a.val) (hmark i) ⟨j, hij.symm⟩ hgap
    (fun a b hab => hsep a.val b.val (fun h => hab (Subtype.ext h)))
  have hr := hsep i last.val (last.property.symm)
  rw [card_subtype_ne_real i] at h
  dsimp only [rest] at h
  nlinarith

end Burning

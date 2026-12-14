/-
Local normalization of finite ball covers on a finite real-tree span.

Lists, rather than sets, index balls throughout.  Consequently all radii are
retained with multiplicity and tail monotonicity follows from `List.Sublist`.
-/
module

public import Burning.Geometry.WalkCovers
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

namespace Burning.CoverNormalization

open Set Metric BGW.ContinuumTrees
open scoped BigOperators

universe u

/-- A ball specified by its centre and radius. -/
structure CoverBall (X : Type u) where
  centre : X
  radius : ℝ

/-- The number of radii at least `q`, with duplicate radii counted separately. -/
noncomputable def radiusTail {X : Type u} (q : ℝ) (balls : List (CoverBall X)) : ℕ :=
  (balls.map CoverBall.radius).countP fun s => decide (q ≤ s)

private theorem exists_chosen_radiusSum_lt {X : Type u} {balls : List (CoverBall X)}
    {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : ∀ b ∈ balls, b.radius ≤ r)
    (htotal : ℓ ≤ (balls.map CoverBall.radius).sum) :
    ∃ chosen : List (CoverBall X), chosen <+: balls ∧
      ℓ ≤ (chosen.map CoverBall.radius).sum ∧
      (chosen.map CoverBall.radius).sum < ℓ + r := by
  induction balls generalizing ℓ with
  | nil => simp only [List.map_nil, List.sum_nil, not_le.mpr hℓ] at htotal
  | cons a balls ih =>
    by_cases ha : ℓ ≤ a.radius
    · refine ⟨[a], by simp, ?_, ?_⟩
      · simpa using ha
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith [hr a (by simp)]
    · have htail : ℓ - a.radius ≤ (balls.map CoverBall.radius).sum := by
        simp only [List.map_cons, List.sum_cons] at htotal
        linarith
      obtain ⟨chosen, hchosen, hlower, hupper⟩ :=
        ih (ℓ := ℓ - a.radius) (by linarith) (fun b hb => hr b (by simp [hb])) htail
      refine ⟨a :: chosen, List.cons_prefix_cons.mpr ⟨rfl, hchosen⟩, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · simp only [List.map_cons, List.sum_cons] at hupper ⊢
        linarith

private theorem recenter_cover_of_sum_ge {X : Type u} [MetricSpace X] [CompactSpace X]
    (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    {demands : Set X} (hdemands : demands ⊆ span sample)
    (selected : List (CoverBall X)) (hne : selected ≠ [])
    (hr : ∀ b ∈ selected, 0 ≤ b.radius)
    (hsum : spanLength sample ≤ (selected.map CoverBall.radius).sum) :
    ∃ out : List (CoverBall X), out.map CoverBall.radius = selected.map CoverBall.radius ∧
      (∀ b ∈ out, b.centre ∈ span sample) ∧
      ∀ x ∈ demands, ∃ b ∈ out, dist b.centre x ≤ b.radius := by
  classical
  obtain ⟨tour⟩ := span_timedTreeTour tree sample
  let radius : Fin selected.length → ℝ := fun i => (selected.get i).radius
  have hlength : 0 < selected.length := by
    cases selected with
    | nil => exact (hne rfl).elim
    | cons => simp
  let _ : Nonempty (Fin selected.length) := ⟨⟨0, hlength⟩⟩
  have hspan : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => infDist_nonneg
  have hsumList : (∑ i, radius i) = (selected.map CoverBall.radius).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map selected CoverBall.radius)
  have htime : 2 * spanLength sample ≤ ∑ i, 2 * radius i := by
    calc
      2 * spanLength sample ≤ 2 * (selected.map CoverBall.radius).sum :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = ∑ i, 2 * radius i := by rw [← hsumList, Finset.mul_sum]
  obtain ⟨time, htime_mem, htime_cover⟩ := exists_time_centres_of_sum_widths
    (mul_nonneg (by norm_num) hspan) radius (fun i => hr _ (List.get_mem selected i)) htime
  let out : List (CoverBall X) := List.ofFn fun i =>
    ⟨tour.walk (time i), radius i⟩
  have houtRadius : out.map CoverBall.radius = selected.map CoverBall.radius := by
    simp only [out, List.map_ofFn]
    exact List.ofFn_getElem_eq_map selected CoverBall.radius
  refine ⟨out, houtRadius, ?_, ?_⟩
  · intro b hb
    simp only [out, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    exact tour.image.subset ⟨time i, htime_mem i, rfl⟩
  · intro x hx
    have hx' : x ∈ tour.walk '' Icc 0 (2 * spanLength sample) := by
      rw [tour.image]
      exact hdemands hx
    obtain ⟨t, ht, rfl⟩ := hx'
    obtain ⟨i, hi⟩ := htime_cover t ht
    refine ⟨⟨tour.walk (time i), radius i⟩, ?_, ?_⟩
    · simp only [out, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hdist := tour.unitSpeed.dist_le_mul (time i) t
    change dist (tour.walk (time i)) (tour.walk t) ≤ radius i
    exact (by simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hdist :
      dist (tour.walk (time i)) (tour.walk t) ≤ |time i - t|).trans hi

/-- Normalize a cover on a positive-length finite span.  The selected balls
form a prefix, the new centres lie on a tour of duration `2 * spanLength sample`,
and every radius tail decreases. -/
private theorem exists_normalized_radius_sublist_of_pos {X : Type u} [MetricSpace X] [CompactSpace X]
    (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    (hpos : 0 < spanLength sample) {demands : Set X} (hdemands : demands ⊆ span sample)
    (balls : List (CoverBall X)) {r : ℝ} (hr0 : 0 < r)
    (hcentre : ∀ b ∈ balls, b.centre ∈ span sample)
    (hr : ∀ b ∈ balls, 0 < b.radius ∧ b.radius ≤ r)
    (hcover : ∀ x ∈ demands, ∃ b ∈ balls, dist b.centre x ≤ b.radius) :
    ∃ out : List (CoverBall X),
      (∀ b ∈ out, b.centre ∈ span sample) ∧
      (∀ b ∈ out, 0 < b.radius ∧ b.radius ≤ r) ∧
      (∀ x ∈ demands, ∃ b ∈ out, dist b.centre x ≤ b.radius) ∧
      (out.map CoverBall.radius).sum < spanLength sample + r ∧
      (out.map CoverBall.radius).Sublist (balls.map CoverBall.radius) := by
  classical
  by_cases hsmall : (balls.map CoverBall.radius).sum < spanLength sample + r
  · exact ⟨balls, hcentre, hr, hcover, hsmall, List.Sublist.refl _⟩
  · have htotal' : spanLength sample + r ≤ (balls.map CoverBall.radius).sum :=
      le_of_not_gt hsmall
    have hℓr : spanLength sample ≤ spanLength sample + r := by
      simpa only [zero_add, add_comm r (spanLength sample)] using add_le_add_left hr0.le (spanLength sample)
    have htotal : spanLength sample ≤ (balls.map CoverBall.radius).sum := hℓr.trans htotal'
    obtain ⟨chosen, hchosen, hlower, hupper⟩ := exists_chosen_radiusSum_lt hpos
      (fun b hb => (hr b hb).2) htotal
    have hne : chosen ≠ [] := by
      intro hnil
      subst chosen
      simp only [List.map_nil, List.sum_nil] at hlower
      linarith
    obtain ⟨out, houtRadius, houtCentre, houtCover⟩ := recenter_cover_of_sum_ge
      tree sample hdemands chosen hne
      (fun b hb => (hr b (hchosen.sublist.subset hb)).1.le) hlower
    refine ⟨out, houtCentre, ?_, houtCover, ?_, ?_⟩
    · intro b hb
      have hbRadius : b.radius ∈ chosen.map CoverBall.radius := by
        rw [← houtRadius]
        exact List.mem_map_of_mem hb
      obtain ⟨a, ha, hradius⟩ := List.mem_map.mp hbRadius
      have ha' := hr a (hchosen.sublist.subset ha)
      simpa only [← hradius] using ha'
    · rw [houtRadius]
      exact hupper
    · rw [houtRadius]
      exact hchosen.sublist.map CoverBall.radius

/-- Local cover normalization, including zero-length spans and empty demand
sets.  In the point-piece case one recentered ball is enough; consequently the
final radius sum is at most `spanLength sample + r`. -/
theorem exists_normalized_radius_sublist {X : Type u} [MetricSpace X] [CompactSpace X]
    (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    {demands : Set X} (hdemands : demands ⊆ span sample)
    (balls : List (CoverBall X)) {r : ℝ} (hr0 : 0 < r)
    (hcentre : ∀ b ∈ balls, b.centre ∈ span sample)
    (hr : ∀ b ∈ balls, 0 < b.radius ∧ b.radius ≤ r)
    (hcover : ∀ x ∈ demands, ∃ b ∈ balls, dist b.centre x ≤ b.radius) :
    ∃ out : List (CoverBall X),
      (∀ b ∈ out, b.centre ∈ span sample) ∧
      (∀ b ∈ out, 0 < b.radius ∧ b.radius ≤ r) ∧
      (∀ x ∈ demands, ∃ b ∈ out, dist b.centre x ≤ b.radius) ∧
      (out.map CoverBall.radius).sum ≤ spanLength sample + r ∧
      (out.map CoverBall.radius).Sublist (balls.map CoverBall.radius) := by
  classical
  by_cases hpos : 0 < spanLength sample
  · obtain ⟨out, houtCentre, houtRadii, houtCover, hsum, htail⟩ :=
      exists_normalized_radius_sublist_of_pos tree sample hpos hdemands balls hr0 hcentre hr hcover
    exact ⟨out, houtCentre, houtRadii, houtCover, hsum.le, htail⟩
  by_cases hsmall : (balls.map CoverBall.radius).sum < spanLength sample + r
  · exact ⟨balls, hcentre, hr, hcover, hsmall.le, List.Sublist.refl _⟩
  by_cases hd : demands.Nonempty
  · obtain ⟨x, hx⟩ := hd
    obtain ⟨b, hb, _⟩ := hcover x hx
    have hspan : spanLength sample = 0 := le_antisymm (le_of_not_gt hpos)
      (Finset.sum_nonneg fun _ _ => infDist_nonneg)
    obtain ⟨out, houtRadius, houtCentre, houtCover⟩ := recenter_cover_of_sum_ge
      tree sample hdemands [b] (by simp) (fun a ha => by
        simp only [List.mem_singleton] at ha
        subst a
        exact (hr b hb).1.le) (by simpa [hspan] using (hr b hb).1.le)
    refine ⟨out, houtCentre, ?_, houtCover, ?_, ?_⟩
    · intro a ha
      have haRadius : a.radius ∈ [b].map CoverBall.radius := by
        rw [← houtRadius]
        exact List.mem_map_of_mem ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at haRadius
      rw [haRadius]
      exact hr b hb
    · calc
        (out.map CoverBall.radius).sum = b.radius := by rw [houtRadius]; simp
        _ ≤ spanLength sample + r := by rw [hspan, zero_add]; exact (hr b hb).2
    · rw [houtRadius]
      exact (List.singleton_sublist.mpr hb).map CoverBall.radius
  · refine ⟨[], by simp, by simp, ?_, ?_, by simp⟩
    · intro x hx
      exact (hd ⟨x, hx⟩).elim
    · simp only [List.map_nil, List.sum_nil]
      have hspan : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => infDist_nonneg
      linarith
/-- Normalize a cover on a positive-length finite span.  The selected balls
form a prefix, the new centres lie on a tour of duration `2 * spanLength sample`,
and every radius tail decreases. -/
theorem exists_normalized_cover_of_pos {X : Type u} [MetricSpace X] [CompactSpace X]
    (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    (hpos : 0 < spanLength sample) {demands : Set X} (hdemands : demands ⊆ span sample)
    (balls : List (CoverBall X)) {r : ℝ} (hr0 : 0 < r)
    (hcentre : ∀ b ∈ balls, b.centre ∈ span sample)
    (hr : ∀ b ∈ balls, 0 < b.radius ∧ b.radius ≤ r)
    (hcover : ∀ x ∈ demands, ∃ b ∈ balls, dist b.centre x ≤ b.radius) :
    ∃ out : List (CoverBall X),
      (∀ b ∈ out, b.centre ∈ span sample) ∧
      (∀ b ∈ out, 0 < b.radius ∧ b.radius ≤ r) ∧
      (∀ x ∈ demands, ∃ b ∈ out, dist b.centre x ≤ b.radius) ∧
      (out.map CoverBall.radius).sum < spanLength sample + r ∧
      ∀ q, radiusTail q out ≤ radiusTail q balls := by
  obtain ⟨out, hc, hr', hd, hs, hsub⟩ :=
    exists_normalized_radius_sublist_of_pos tree sample hpos hdemands balls hr0 hcentre hr hcover
  exact ⟨out, hc, hr', hd, hs, fun q => hsub.countP_le (p := fun s => decide (q ≤ s))⟩

/-- Local cover normalization, including zero-length spans and empty demand
sets.  In the point-piece case one recentered ball is enough; consequently the
final radius sum is at most `spanLength sample + r`. -/
theorem exists_normalized_cover {X : Type u} [MetricSpace X] [CompactSpace X]
    (tree : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    {demands : Set X} (hdemands : demands ⊆ span sample)
    (balls : List (CoverBall X)) {r : ℝ} (hr0 : 0 < r)
    (hcentre : ∀ b ∈ balls, b.centre ∈ span sample)
    (hr : ∀ b ∈ balls, 0 < b.radius ∧ b.radius ≤ r)
    (hcover : ∀ x ∈ demands, ∃ b ∈ balls, dist b.centre x ≤ b.radius) :
    ∃ out : List (CoverBall X),
      (∀ b ∈ out, b.centre ∈ span sample) ∧
      (∀ b ∈ out, 0 < b.radius ∧ b.radius ≤ r) ∧
      (∀ x ∈ demands, ∃ b ∈ out, dist b.centre x ≤ b.radius) ∧
      (out.map CoverBall.radius).sum ≤ spanLength sample + r ∧
      ∀ q, radiusTail q out ≤ radiusTail q balls := by
  obtain ⟨out, hc, hr', hd, hs, hsub⟩ :=
    exists_normalized_radius_sublist tree sample hdemands balls hr0 hcentre hr hcover
  exact ⟨out, hc, hr', hd, hs, fun q => hsub.countP_le (p := fun s => decide (q ≤ s))⟩


end Burning.CoverNormalization

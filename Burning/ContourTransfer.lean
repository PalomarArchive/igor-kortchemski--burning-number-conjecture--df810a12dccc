module

public import Burning.ContourSpanLimits
public import Mathlib.Topology.MetricSpace.Bounded

public section

namespace Burning

open Set Filter Metric BGW.ContinuumTrees
open scoped Topology

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]

/-- At common contour times, distances converge uniformly in both times. -/
theorem eventually_contour_distortion_lt
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s t,
      |dist (points i s) (points i t) -
        dist (Coding.projection g s) (Coding.projection g t)| < ε := by
  have hclose : ∀ᶠ i in atTop, dist (height i) g < ε / 4 :=
    Metric.tendsto_nhds.mp hh (ε / 4) (by linarith)
  filter_upwards [hclose] with i hi s t
  rw [← hmetric, Coding.dist_projection]
  have h := Coding.abs_codingDist_sub_le_norm (height i) g s t
  rw [dist_eq_norm] at hi
  exact h.trans_lt (by linarith)

/-- A finite family of distinct unit-star tips transfers to the same
contour times in all sufficiently late approximating pieces. -/
theorem exists_eventually_separated_mark_times
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g))
    {q : ℕ} (tip : Fin q → Coding.Space g)
    (htip : ∀ i j, i ≠ j → dist (tip i) (tip j) = 2)
    {d : ℝ} (hd : 0 < d) (hd₂ : d < 2) :
    ∃ time : Fin q → unitInterval, (∀ i, Coding.projection g (time i) = tip i) ∧
      ∀ᶠ n in atTop, Function.Injective (fun i => points n (time i)) ∧
        ∀ i j, i ≠ j → d ≤ dist (points n (time i)) (points n (time j)) := by
  choose time htime using fun i => Coding.projection_surjective g (tip i)
  refine ⟨time, htime, ?_⟩
  have hε : 0 < 2 - d := sub_pos.mpr hd₂
  filter_upwards [eventually_contour_distortion_lt height points hmetric hh hε] with n hn
  have sep (i j : Fin q) (hij : i ≠ j) : d ≤ dist (points n (time i)) (points n (time j)) := by
    have h := hn (time i) (time j)
    rw [htime, htime, htip i j hij, abs_lt] at h
    linarith
  refine ⟨fun i j heq => ?_, sep⟩
  by_contra hne
  have h := sep i j hne
  change points n (time i) = points n (time j) at heq
  rw [heq, dist_self] at h
  linarith

/-- If the limit is a unit star with `q` tips and the input pieces'
lengths tend to `q`, the marked set has the required count and separation. -/
theorem eventually_contour_star_marks
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g))
    {q : ℕ} (hq : 0 < q) (tip : Fin q → Coding.Space g)
    (htip : ∀ i j, i ≠ j → dist (tip i) (tip j) = 2)
    (length : ℕ → ℝ) (hL : Tendsto length atTop (𝓝 (q : ℝ)))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ n in atTop, ∃ marks : Finset (X n),
      (marks : Set (X n)) ⊆ Set.range (points n) ∧
      ((1 - ε / 4) * length n ≤ (marks.card : ℝ)) ∧
      (marks : Set (X n)).Pairwise (fun a b => 2 - ε / 2 ≤ dist a b) := by
  classical
  obtain ⟨time, _, hmarks⟩ := exists_eventually_separated_mark_times height points hmetric hh
    tip htip (d := 2 - ε / 2) (by linarith) (by linarith)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : (1 - ε / 4) * (q : ℝ) < q := by nlinarith
  have hevent : ∀ᶠ n in atTop, (1 - ε / 4) * length n < (q : ℝ) :=
    (tendsto_order.mp (hL.const_mul (1 - ε / 4))).2 _ hc
  filter_upwards [hmarks, hevent] with n hn hnL
  let mark (i : Fin q) := points n (time i)
  let marks := Finset.univ.image mark
  have hcard : marks.card = q := by
    change (Finset.univ.image mark).card = q
    rw [Finset.card_image_of_injective _ (show Function.Injective mark from hn.1),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨marks, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨time i, rfl⟩
  · rw [hcard]
    exact hnL.le
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hn.2 i j (fun h => hab (congrArg mark h))

/-- Uniform errors between the two time-indexed distance functions bound
the difference between the diameters of the images. -/
theorem abs_diam_range_sub_le_of_contour_distortion
    {Ω Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {p : Ω → Y} {q : Ω → Z}
    (hp : Bornology.IsBounded (Set.range p)) (hq : Bornology.IsBounded (Set.range q))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ ε) :
    |Metric.diam (Set.range p) - Metric.diam (Set.range q)| ≤ ε := by
  have hab : Metric.diam (Set.range p) ≤ Metric.diam (Set.range q) + ε := by
    apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg hε)
    rintro a ⟨s, rfl⟩ b ⟨t, rfl⟩
    have hq' := Metric.dist_le_diam_of_mem hq (Set.mem_range_self s) (Set.mem_range_self t)
    linarith [(abs_le.mp (h s t)).2]
  have hba : Metric.diam (Set.range q) ≤ Metric.diam (Set.range p) + ε := by
    apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg hε)
    rintro a ⟨s, rfl⟩ b ⟨t, rfl⟩
    have hp' := Metric.dist_le_diam_of_mem hp (Set.mem_range_self s) (Set.mem_range_self t)
    linarith [(abs_le.mp (h s t)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The diameters of the actual finite pieces converge to that of the
compact limit coded tree. -/
theorem tendsto_diam_of_contour_limit
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g)) :
    Tendsto (fun i => Metric.diam (Set.range (points i))) atTop
      (𝓝 (Metric.diam (Set.univ : Set (Coding.Space g)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [eventually_contour_distortion_lt height points hmetric hh hhalf] with i hi
  have hp := (isCompact_range (points i).continuous).isBounded
  have hq := (isCompact_range (Coding.continuous_projection g)).isBounded
  have h := abs_diam_range_sub_le_of_contour_distortion hp hq hhalf.le fun s t => (hi s t).le
  rw [Set.range_eq_univ.mpr (Coding.projection_surjective g)] at h
  rw [Real.dist_eq]
  exact h.trans_lt (by linarith)

/-- When the limit coded tree is isometric to the interval of length `L`,
the diameters of the finite pieces tend to `L`. -/
theorem tendsto_diam_of_contour_interval_limit
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g)) {L : ℝ} (hL : 0 ≤ L)
    (interval : Set.Icc (0 : ℝ) L → Coding.Space g) (hiso : Isometry interval)
    (honto : Function.Surjective interval) :
    Tendsto (fun i => Metric.diam (Set.range (points i))) atTop (𝓝 L) := by
  have hdiam : Metric.diam (Set.univ : Set (Coding.Space g)) = L := by
    calc
      _ = Metric.diam (Set.range interval) := by rw [Set.range_eq_univ.mpr honto]
      _ = Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) L)) := hiso.diam_range
      _ = Metric.diam (Set.Icc (0 : ℝ) L) := by
        simpa only [Subtype.range_coe] using
          (isometry_subtype_coe : Isometry (Subtype.val : Set.Icc (0 : ℝ) L → ℝ)).diam_range.symm
      _ = L := by simpa only [sub_zero] using Real.diam_Icc hL
  simpa only [hdiam] using tendsto_diam_of_contour_limit height points hmetric hh

/-- If every sequence of selected pieces from unbounded ranks has a
good member, eventually all pieces are good. -/
theorem eventually_all_pieces_of_subsequence {I : ℕ → Type*}
    (good : (n : ℕ) → I n → Prop)
    (hseq : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : (i : ℕ) → I (φ i),
      ∃ i, good (φ i) (p i)) :
    ∀ᶠ n in atTop, ∀ p, good n p := by
  classical
  by_contra h
  have hfreq : ∃ᶠ n in atTop, ∃ p, ¬ good n p := by
    simpa only [Filter.Frequently, not_exists, not_not] using h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  choose p hp using hbad
  obtain ⟨i, hi⟩ := hseq φ hφ p
  exact hp i hi

/-- A sequence of pieces realized at common contour times, with convergent
height functions and lengths. -/
structure ContourPieceLimit (piece : ∀ i, Set (X i)) (length : ℕ → ℝ) where
  height : ℕ → C(unitInterval, ℝ)
  points : ∀ i, C(unitInterval, X i)
  limitHeight : C(unitInterval, ℝ)
  limitLength : ℝ
  image : ∀ i, Set.range (points i) = piece i
  metric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t)
  height_converges : Tendsto height atTop (𝓝 limitHeight)
  length_converges : Tendsto length atTop (𝓝 limitLength)

/-- If every sequence of typical pieces has a subsequential interval
limit of its limiting length, the diameter deficits tend uniformly to zero. -/
theorem eventually_typical_interval_deficit
    {I : ℕ → Type*} {Y : (n : ℕ) → I n → Type*}
    [∀ n j, MetricSpace (Y n j)]
    (piece : ∀ n j, Set (Y n j)) (length : ∀ n, I n → ℝ)
    (hextract : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : (i : ℕ) → I (φ i),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ c : ContourPieceLimit (fun i => piece (φ (ψ i)) (p (ψ i)))
          (fun i => length (φ (ψ i)) (p (ψ i))),
        0 ≤ c.limitLength ∧
        ∃ e : Set.Icc (0 : ℝ) c.limitLength → Coding.Space c.limitHeight,
          Isometry e ∧ Function.Surjective e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, length n j - Metric.diam (piece n j) < ε := by
  apply eventually_all_pieces_of_subsequence
  intro φ hφ p
  obtain ⟨ψ, _, c, hL, e, hiso, honto⟩ := hextract φ hφ p
  have hdiam := tendsto_diam_of_contour_interval_limit c.height c.points c.metric
    c.height_converges hL e hiso honto
  simp_rw [c.image] at hdiam
  have hdefect := c.length_converges.sub hdiam
  rw [sub_self] at hdefect
  obtain ⟨i, hi⟩ := ((tendsto_order.mp hdefect).2 _ hε).exists
  exact ⟨ψ i, hi⟩

/-- If every sequence of typical pieces has a subsequential unit-star
limit of its limiting length, eventually every typical piece has
the required number of separated marks. -/
theorem eventually_typical_star_marks
    {I : ℕ → Type*} {Y : (n : ℕ) → I n → Type*}
    [∀ n j, MetricSpace (Y n j)]
    (piece : ∀ n j, Set (Y n j)) (length : ∀ n, I n → ℝ)
    (hextract : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : (i : ℕ) → I (φ i),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ c : ContourPieceLimit (fun i => piece (φ (ψ i)) (p (ψ i)))
          (fun i => length (φ (ψ i)) (p (ψ i))),
        ∃ q : ℕ, 0 < q ∧ c.limitLength = (q : ℝ) ∧
        ∃ tip : Fin q → Coding.Space c.limitHeight,
          ∀ i j, i ≠ j → dist (tip i) (tip j) = 2)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ n in atTop, ∀ j, ∃ marks : Finset (Y n j),
      (marks : Set (Y n j)) ⊆ piece n j ∧
      (1 - ε / 4) * length n j ≤ (marks.card : ℝ) ∧
      (marks : Set (Y n j)).Pairwise (fun a b => 2 - ε / 2 ≤ dist a b) := by
  apply eventually_all_pieces_of_subsequence
  intro φ hφ p
  obtain ⟨ψ, _, c, q, hq, hL, tip, htip⟩ := hextract φ hφ p
  have hlength := c.length_converges
  rw [hL] at hlength
  have hmarks := eventually_contour_star_marks c.height c.points c.metric
    c.height_converges hq tip htip _ hlength hε hε₁
  obtain ⟨i, marks, hs, hc, hp⟩ := hmarks.exists
  exact ⟨ψ i, marks, hs.trans (c.image i).subset, hc, hp⟩

end Burning

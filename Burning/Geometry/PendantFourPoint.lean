module

public import Burning.Geometry.PendantExtension

@[expose] public section

namespace Burning.PendantExtension

universe u v

variable {X : Type u} {ι : Type v} [MetricSpace X]

private def foot (base : ι → X) (ell : ι → ℝ) : Carrier base ell → X
  | Sum.inl x => x
  | Sum.inr ⟨i, _⟩ => base i

private def height (base : ι → X) (ell : ι → ℝ) : Carrier base ell → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨_, s⟩ => s.1

private def sameArm (base : ι → X) (ell : ι → ℝ) : Carrier base ell → Carrier base ell → Prop
  | Sum.inl _, _ => False
  | _, Sum.inl _ => False
  | Sum.inr ⟨i, _⟩, Sum.inr ⟨j, _⟩ => i = j

omit [MetricSpace X] in
private theorem sameArm_comm {base : ι → X} {ell : ι → ℝ} {z w : Carrier base ell}
    (h : sameArm base ell z w) : sameArm base ell w z := by
  rcases z with x | ⟨i, s⟩ <;> rcases w with y | ⟨j, t⟩ <;> simp_all [sameArm]

omit [MetricSpace X] in
private theorem not_sameArm_comm {base : ι → X} {ell : ι → ℝ} {z w : Carrier base ell}
    (h : ¬sameArm base ell z w) : ¬sameArm base ell w z := by
  exact fun h' => h (sameArm_comm h')

omit [MetricSpace X] in
private theorem sameArm_trans {base : ι → X} {ell : ι → ℝ} {z v w : Carrier base ell}
    (hzv : sameArm base ell z v) (hvw : sameArm base ell v w) : sameArm base ell z w := by
  rcases z with x | ⟨i, s⟩ <;> rcases v with y | ⟨j, t⟩ <;>
    rcases w with q | ⟨k, u⟩ <;> simp_all [sameArm]

private theorem rawDist_sameArm {base : ι → X} {ell : ι → ℝ} {z w : Carrier base ell}
    (h : sameArm base ell z w) :
    rawDist base ell z w = |height base ell z - height base ell w| := by
  rcases z with x | ⟨i, s⟩ <;> rcases w with y | ⟨j, t⟩ <;> simp_all [sameArm, rawDist, height]

private theorem rawDist_not_sameArm {base : ι → X} {ell : ι → ℝ} {z w : Carrier base ell}
    (h : ¬sameArm base ell z w) :
    rawDist base ell z w = dist (foot base ell z) (foot base ell w) +
      height base ell z + height base ell w := by
  rcases z with x | ⟨i, s⟩ <;> rcases w with y | ⟨j, t⟩ <;>
    simp_all [sameArm, rawDist, foot, height]

omit [MetricSpace X] in
private theorem height_nonneg (base : ι → X) (ell : ι → ℝ) (z : Carrier base ell) :
    0 ≤ height base ell z := by
  rcases z with x | ⟨i, s⟩
  · exact le_rfl
  · exact s.2.1.le

private theorem rawDist_le_radial (base : ι → X) (ell : ι → ℝ) (z w : Carrier base ell) :
    rawDist base ell z w ≤ dist (foot base ell z) (foot base ell w) +
      height base ell z + height base ell w := by
  by_cases h : sameArm base ell z w
  · rw [rawDist_sameArm h]
    have habs := abs_sub (height base ell z) (height base ell w)
    rw [abs_of_nonneg (height_nonneg base ell z), abs_of_nonneg (height_nonneg base ell w)] at habs
    linarith [dist_nonneg (x := foot base ell z) (y := foot base ell w)]
  · rw [rawDist_not_sameArm h]

omit [MetricSpace X] in
private theorem foot_eq_of_sameArm {base : ι → X} {ell : ι → ℝ} {z w : Carrier base ell}
    (h : sameArm base ell z w) : foot base ell z = foot base ell w := by
  rcases z with x | ⟨i, s⟩ <;> rcases w with y | ⟨j, t⟩ <;> simp_all [sameArm, foot]

private theorem fourPoint_of_not_sameArm
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X) (base : ι → X) (ell : ι → ℝ)
    (x y z w : Carrier base ell)
    (hxy : ¬sameArm base ell x y) (hzw : ¬sameArm base ell z w)
    (hxz : ¬sameArm base ell x z) (hyw : ¬sameArm base ell y w)
    (hxw : ¬sameArm base ell x w) (hyz : ¬sameArm base ell y z) :
    rawDist base ell x y + rawDist base ell z w ≤
      max (rawDist base ell x z + rawDist base ell y w)
        (rawDist base ell x w + rawDist base ell y z) := by
  rw [rawDist_not_sameArm hxy, rawDist_not_sameArm hzw, rawDist_not_sameArm hxz,
    rawDist_not_sameArm hyw, rawDist_not_sameArm hxw, rawDist_not_sameArm hyz]
  have hbase := h4 (foot base ell x) (foot base ell y) (foot base ell z) (foot base ell w)
  rcases le_total (dist (foot base ell x) (foot base ell z) + dist (foot base ell y) (foot base ell w))
      (dist (foot base ell x) (foot base ell w) + dist (foot base ell y) (foot base ell z)) with hm | hm
  · rw [max_eq_right hm] at hbase
    linarith [le_max_right
      (dist (foot base ell x) (foot base ell z) + height base ell x + height base ell z +
        (dist (foot base ell y) (foot base ell w) + height base ell y + height base ell w))
      (dist (foot base ell x) (foot base ell w) + height base ell x + height base ell w +
        (dist (foot base ell y) (foot base ell z) + height base ell y + height base ell z))]
  · rw [max_eq_left hm] at hbase
    linarith [le_max_left
      (dist (foot base ell x) (foot base ell z) + height base ell x + height base ell z +
        (dist (foot base ell y) (foot base ell w) + height base ell y + height base ell w))
      (dist (foot base ell x) (foot base ell w) + height base ell x + height base ell w +
        (dist (foot base ell y) (foot base ell z) + height base ell y + height base ell z))]

private theorem fourPoint_of_commonArm
    (base : ι → X) (ell : ι → ℝ) (x y z w : Carrier base ell)
    (hxy : sameArm base ell x y)
    (hxz : ¬sameArm base ell x z) (hyw : ¬sameArm base ell y w) :
    rawDist base ell x y + rawDist base ell z w ≤
      max (rawDist base ell x z + rawDist base ell y w)
        (rawDist base ell x w + rawDist base ell y z) := by
  have hfoot := foot_eq_of_sameArm hxy
  have habs := abs_sub (height base ell x) (height base ell y)
  rw [abs_of_nonneg (height_nonneg base ell x), abs_of_nonneg (height_nonneg base ell y)] at habs
  have hdist := rawDist_le_radial base ell z w
  have htri := dist_triangle (foot base ell z) (foot base ell x) (foot base ell w)
  rw [hfoot] at htri
  have hcomm : dist (foot base ell x) (foot base ell z) =
      dist (foot base ell z) (foot base ell y) := by
    rw [dist_comm, hfoot]
  calc
    rawDist base ell x y + rawDist base ell z w =
        |height base ell x - height base ell y| + rawDist base ell z w := by
      rw [rawDist_sameArm hxy]
    _ ≤ dist (foot base ell x) (foot base ell z) + height base ell x + height base ell z +
        (dist (foot base ell y) (foot base ell w) + height base ell y + height base ell w) := by
      linarith
    _ = rawDist base ell x z + rawDist base ell y w := by
      rw [rawDist_not_sameArm hxz, rawDist_not_sameArm hyw]

    _ ≤ max (rawDist base ell x z + rawDist base ell y w)
        (rawDist base ell x w + rawDist base ell y z) := le_max_left _ _

private theorem crossed_sums_eq_of_commonArm
    (base : ι → X) (ell : ι → ℝ) (x y z w : Carrier base ell)
    (hxy : sameArm base ell x y)
    (hxz : ¬sameArm base ell x z) (hyw : ¬sameArm base ell y w)
    (hxw : ¬sameArm base ell x w) (hyz : ¬sameArm base ell y z) :
    rawDist base ell x z + rawDist base ell y w =
      rawDist base ell x w + rawDist base ell y z := by
  have hfoot := foot_eq_of_sameArm hxy
  rw [rawDist_not_sameArm hxz, rawDist_not_sameArm hyw,
    rawDist_not_sameArm hxw, rawDist_not_sameArm hyz]
  rw [← hfoot]
  ring

private noncomputable def lineCoord (base : ι → X) (ell : ι → ℝ)
    (a z : Carrier base ell) : ℝ := by
  classical
  exact if sameArm base ell a z then height base ell z
    else -(dist (foot base ell a) (foot base ell z) + height base ell z)

private theorem rawDist_eq_lineCoord_of_both (base : ι → X) (ell : ι → ℝ)
    {a z w : Carrier base ell} (haz : sameArm base ell a z) (haw : sameArm base ell a w) :
    rawDist base ell z w = dist (lineCoord base ell a z) (lineCoord base ell a w) := by
  have hzw : sameArm base ell z w := sameArm_trans (sameArm_comm haz) haw
  rw [rawDist_sameArm hzw]
  simp [lineCoord, haz, haw, Real.dist_eq]

private theorem rawDist_eq_lineCoord_of_left (base : ι → X) (ell : ι → ℝ)
    {a z w : Carrier base ell} (haz : sameArm base ell a z) (haw : ¬sameArm base ell a w) :
    rawDist base ell z w = dist (lineCoord base ell a z) (lineCoord base ell a w) := by
  have hzw : ¬sameArm base ell z w := fun h => haw (sameArm_trans haz h)
  have hfoot := foot_eq_of_sameArm haz
  rw [rawDist_not_sameArm hzw]
  simp only [lineCoord, haz, ↓reduceIte, haw, Real.dist_eq]
  rw [← hfoot]
  have hn : 0 ≤ height base ell z +
      (dist (foot base ell a) (foot base ell w) + height base ell w) :=
    add_nonneg (height_nonneg base ell z)
      (add_nonneg dist_nonneg (height_nonneg base ell w))
  rw [show height base ell z -
      -(dist (foot base ell a) (foot base ell w) + height base ell w) =
      height base ell z + (dist (foot base ell a) (foot base ell w) + height base ell w) by ring,
    abs_of_nonneg hn]
  ring

private theorem rawDist_eq_lineCoord (base : ι → X) (ell : ι → ℝ)
    {a z w : Carrier base ell} (h : sameArm base ell a z ∨ sameArm base ell a w) :
    rawDist base ell z w = dist (lineCoord base ell a z) (lineCoord base ell a w) := by
  rcases h with haz | haw
  · by_cases haw' : sameArm base ell a w
    · exact rawDist_eq_lineCoord_of_both base ell haz haw'
    · exact rawDist_eq_lineCoord_of_left base ell haz haw'
  · by_cases haz' : sameArm base ell a z
    · exact rawDist_eq_lineCoord_of_both base ell haz' haw
    · rw [rawDist_comm, dist_comm]
      exact rawDist_eq_lineCoord_of_left base ell haw haz'

private theorem fourPoint_real : BGW.ContinuumTrees.RealTree.FourPoint ℝ := by
  intro x y z w
  simp only [Real.dist_eq]
  rcases le_total (|x - z| + |y - w|) (|x - w| + |y - z|) with hm | hm
  · rw [max_eq_right hm]
    rcases abs_cases (x - y) with h1 | h1 <;> rcases abs_cases (z - w) with h2 | h2 <;>
      rcases abs_cases (x - w) with h3 | h3 <;> rcases abs_cases (y - z) with h4 | h4 <;>
      rcases abs_cases (x - z) with h5 | h5 <;> rcases abs_cases (y - w) with h6 | h6 <;>
      simp only [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1] at * <;>
      linarith
  · rw [max_eq_left hm]
    rcases abs_cases (x - y) with h1 | h1 <;> rcases abs_cases (z - w) with h2 | h2 <;>
      rcases abs_cases (x - z) with h3 | h3 <;> rcases abs_cases (y - w) with h4 | h4 <;>
      rcases abs_cases (x - w) with h5 | h5 <;> rcases abs_cases (y - z) with h6 | h6 <;>
      simp only [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1] at * <;>
      linarith

private theorem fourPoint_of_lineCoords
    (base : ι → X) (ell : ι → ℝ) (a x y z w : Carrier base ell)
    (hxy : sameArm base ell a x ∨ sameArm base ell a y)
    (hzw : sameArm base ell a z ∨ sameArm base ell a w)
    (hxz : sameArm base ell a x ∨ sameArm base ell a z)
    (hyw : sameArm base ell a y ∨ sameArm base ell a w)
    (hxw : sameArm base ell a x ∨ sameArm base ell a w)
    (hyz : sameArm base ell a y ∨ sameArm base ell a z) :
    rawDist base ell x y + rawDist base ell z w ≤
      max (rawDist base ell x z + rawDist base ell y w)
        (rawDist base ell x w + rawDist base ell y z) := by
  have h := fourPoint_real (lineCoord base ell a x) (lineCoord base ell a y)
    (lineCoord base ell a z) (lineCoord base ell a w)
  rw [rawDist_eq_lineCoord base ell (a := a) (z := x) (w := y) hxy,
    rawDist_eq_lineCoord base ell (a := a) (z := z) (w := w) hzw,
    rawDist_eq_lineCoord base ell (a := a) (z := x) (w := z) hxz,
    rawDist_eq_lineCoord base ell (a := a) (z := y) (w := w) hyw,
    rawDist_eq_lineCoord base ell (a := a) (z := x) (w := w) hxw,
    rawDist_eq_lineCoord base ell (a := a) (z := y) (w := z) hyz]
  exact h

private theorem fourPoint_aux
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X) (base : ι → X) (ell : ι → ℝ)
    (x y z w : Carrier base ell) :
    rawDist base ell x y + rawDist base ell z w ≤
      max (rawDist base ell x z + rawDist base ell y w)
        (rawDist base ell x w + rawDist base ell y z) := by
  by_cases h01 : sameArm base ell x y
  · by_cases h02 : sameArm base ell x z
    · have hxx : sameArm base ell x x := sameArm_trans h01 (sameArm_comm h01)
      exact fourPoint_of_lineCoords base ell x x y z w (Or.inl hxx) (Or.inl h02)
        (Or.inl hxx) (Or.inl h01) (Or.inl hxx) (Or.inl h01)
    · by_cases h03 : sameArm base ell x w
      · have hxx : sameArm base ell x x := sameArm_trans h01 (sameArm_comm h01)
        exact fourPoint_of_lineCoords base ell x x y z w (Or.inl hxx) (Or.inr h03)
          (Or.inl hxx) (Or.inl h01) (Or.inl hxx) (Or.inl h01)
      · exact fourPoint_of_commonArm base ell x y z w h01 h02 (fun hyw => h03 (sameArm_trans h01 hyw))
  · by_cases h02 : sameArm base ell x z
    · by_cases h03 : sameArm base ell x w
      · have hxx : sameArm base ell x x := sameArm_trans h02 (sameArm_comm h02)
        exact fourPoint_of_lineCoords base ell x x y z w (Or.inl hxx) (Or.inl h02)
          (Or.inl hxx) (Or.inr h03) (Or.inl hxx) (Or.inr h02)
      · have hzw : ¬sameArm base ell z w := fun hzw => h03 (sameArm_trans h02 hzw)
        have hzy : ¬sameArm base ell z y := fun hzy => h01 (sameArm_trans h02 hzy)
        have heq := crossed_sums_eq_of_commonArm base ell x z y w h02 h01 hzw h03 hzy
        have heq' : rawDist base ell x y + rawDist base ell z w =
            rawDist base ell x w + rawDist base ell y z := by
          simpa only [rawDist_comm base ell z w, rawDist_comm base ell z y] using heq
        rw [heq']
        exact le_max_right _ _
    · by_cases h03 : sameArm base ell x w
      · have hwz : ¬sameArm base ell w z := fun hwz => h02 (sameArm_trans h03 hwz)
        have hwy : ¬sameArm base ell w y := fun hwy => h01 (sameArm_trans h03 hwy)
        have heq := crossed_sums_eq_of_commonArm base ell x w y z h03 h01 hwz h02 hwy
        have heq' : rawDist base ell x y + rawDist base ell z w =
            rawDist base ell x z + rawDist base ell y w := by
          simpa only [rawDist_comm base ell z w, rawDist_comm base ell w y] using heq
        rw [heq']
        exact le_max_left _ _
      · by_cases h12 : sameArm base ell y z
        · by_cases h13 : sameArm base ell y w
          · have hyy : sameArm base ell y y := sameArm_trans h12 (sameArm_comm h12)
            exact fourPoint_of_lineCoords base ell y x y z w (Or.inr hyy) (Or.inl h12)
              (Or.inr h12) (Or.inl hyy) (Or.inr h13) (Or.inl hyy)
          · have hyx : ¬sameArm base ell y x := not_sameArm_comm h01
            have hzw : ¬sameArm base ell z w := fun hzw => h13 (sameArm_trans h12 hzw)
            have hzx : ¬sameArm base ell z x := not_sameArm_comm h02
            have heq := crossed_sums_eq_of_commonArm base ell y z x w h12 hyx hzw h13 hzx
            have heq' : rawDist base ell x y + rawDist base ell z w =
                rawDist base ell x z + rawDist base ell y w := by
              simpa only [rawDist_comm base ell x y, rawDist_comm base ell y w,
                rawDist_comm base ell z x, add_comm] using heq
            rw [heq']
            exact le_max_left _ _
        · by_cases h13 : sameArm base ell y w
          · have hyx : ¬sameArm base ell y x := not_sameArm_comm h01
            have hwz : ¬sameArm base ell w z := fun hwz => h12 (sameArm_trans h13 hwz)
            have hwx : ¬sameArm base ell w x := not_sameArm_comm h03
            have heq := crossed_sums_eq_of_commonArm base ell y w x z h13 hyx hwz h12 hwx
            have heq' : rawDist base ell x y + rawDist base ell z w =
                rawDist base ell x w + rawDist base ell y z := by
              calc
                _ = rawDist base ell y x + rawDist base ell w z := by
                  rw [rawDist_comm base ell x y, rawDist_comm base ell z w]
                _ = rawDist base ell y z + rawDist base ell w x := heq
                _ = _ := by rw [rawDist_comm base ell y z, rawDist_comm base ell w x, add_comm]
            rw [heq']
            exact le_max_right _ _
          · by_cases h23 : sameArm base ell z w
            · have h := fourPoint_of_commonArm base ell z w x y h23
                (not_sameArm_comm h02) (not_sameArm_comm h13)
              simpa only [rawDist_comm, add_comm] using h
            · exact fourPoint_of_not_sameArm h4 base ell x y z w h01 h23 h02 h13 h03 h12

/-- Attaching disjoint pendant intervals to a four-point metric space preserves four-point. -/
theorem fourPoint (h4 : BGW.ContinuumTrees.RealTree.FourPoint X) (base : ι → X) (ell : ι → ℝ) :
    @BGW.ContinuumTrees.RealTree.FourPoint (Carrier base ell) (metricSpace base ell) := by
  intro x y z w
  exact fourPoint_aux h4 base ell x y z w

end Burning.PendantExtension

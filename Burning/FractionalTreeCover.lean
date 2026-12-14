module

public import Burning.Geometry.BallTraceIntegrality
public import Burning.RoundMixture
public import Burning.Widths

public section

namespace Burning

open Finset Metric
open scoped BigOperators

namespace FractionalTreeCover

variable {X I : Type*} [MetricSpace X] {B : I → Type*} [∀ i, Fintype (B i)]

/-- Fractional feasibility supplies an available column for every demanded point. -/
private theorem exists_available_column
    {i : I} (D : Finset X) (c : B i → X) (r u : B i → ℝ)
    (hcover : ∀ x ∈ D, 1 ≤ ∑ b, if dist x (c b) ≤ r b then u b else 0)
    {x : X} (hx : x ∈ D) : ∃ b, dist x (c b) ≤ r b := by
  classical
  by_contra! h
  have hzero : (∑ b, if dist x (c b) ≤ r b then u b else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    simp [h b]
  have hone := hcover x hx
  rw [hzero] at hone
  norm_num at hone

/-- A greedy fallback cover uses at most one column per demand. -/
private theorem exists_fallback_cover
    {i : I} (D : Finset X) (c : B i → X) (r u : B i → ℝ)
    (hcover : ∀ x ∈ D, 1 ≤ ∑ b, if dist x (c b) ≤ r b then u b else 0) :
    ∃ F : Finset (B i), F.card ≤ D.card ∧
      ∀ x ∈ D, ∃ b ∈ F, x ∈ closedBall (c b) (r b) := by
  classical
  have available (x : D) : ∃ b, dist x.1 (c b) ≤ r b :=
    exists_available_column D c r u hcover x.2
  choose column hcolumn using available
  let F : Finset (B i) := Finset.univ.image column
  refine ⟨F, (Finset.card_image_le.trans_eq ?_), ?_⟩
  · simp
  · intro x hx
    let y : D := ⟨x, hx⟩
    exact ⟨column y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, hcolumn y⟩

/-- Expand a weighted cover's tail cardinality column by column. -/
private lemma weighted_tail_card_eq_sum {A : Type*} [Fintype A] [DecidableEq A]
    (F : Finset A) (p : A → Prop) [DecidablePred p] (w : ℝ) :
    w * ((F.filter p).card : ℝ) =
      ∑ a, if p a then w * TraceIntegrality.coverIncidence F a else 0 := by
  classical
  calc
    w * ((F.filter p).card : ℝ) = ∑ a ∈ F.filter p, w := by simp [mul_comm]
    _ = ∑ a, if p a then w * TraceIntegrality.coverIncidence F a else 0 := by
      rw [Finset.sum_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · apply Finset.sum_congr rfl
        intro a ha
        by_cases hp : p a <;> simp [TraceIntegrality.coverIncidence, hp, ha]
      · intro a _ ha
        simp [TraceIntegrality.coverIncidence, ha]

end FractionalTreeCover

/-- Round all per-piece fractional metric covers simultaneously. For every bin
`q`, the integral number of selected columns in bins above `q` is bounded by
its fractional counterpart plus at most one fallback-cardinality loss per bin. -/
theorem exists_integral_column_covers_tail_bound
    {X I Bin : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype I] [Fintype Bin] [LinearOrder Bin]
    {B : I → Type*} [∀ i, Fintype (B i)]
    (h : TreeMetric X) (origin : I → X) (D : I → Finset X)
    (c : (i : I) → B i → X) (bin : (i : I) → B i → Bin) (radius : Bin → ℝ)
    (u : (i : I) → B i → ℝ) (hu : ∀ i b, 0 ≤ u i b)
    (hcover : ∀ i x, x ∈ D i →
      1 ≤ ∑ b, if dist x (c i b) ≤ radius (bin i b) then u i b else 0)
    (C : ℕ) (hC : ∀ i, (D i).card ≤ C) :
    ∃ F : (i : I) → Finset (B i),
      (∀ i x, x ∈ D i → ∃ b ∈ F i, x ∈ closedBall (c i b) (radius (bin i b))) ∧
      ∀ q : Bin,
        ((∑ i, ((F i).filter fun b => q ≤ bin i b).card : ℕ) : ℝ) ≤
          (∑ i, ∑ b, if q ≤ bin i b then u i b else 0) +
            (Fintype.card Bin : ℝ) * C := by
  classical
  have mixture (i : I) := exists_closedBall_cover_mixture h (origin i) (D i)
    (c i) (fun b => radius (bin i b)) (u i) (hu i) (hcover i)
  choose support weights hsupport hweights hunit hdom using mixture
  have fallback_exists (i : I) := FractionalTreeCover.exists_fallback_cover
    (D i) (c i) (fun b => radius (bin i b)) (u i) (hcover i)
  choose fallback hfallback_card hfallback_cover using fallback_exists
  let integral (i : I) (v : {v // v ∈ support i}) : Finset (B i) :=
    Classical.choose (hsupport i v.1 v.2)
  have hintegral (i : I) (v : {v // v ∈ support i}) :
      v.1 = TraceIntegrality.coverIncidence (integral i v) ∧
      ∀ x ∈ D i, ∃ b ∈ integral i v,
        x ∈ closedBall (c i b) (radius (bin i b)) :=
    Classical.choose_spec (hsupport i v.1 v.2)
  let J (i : I) := Option {v // v ∈ support i}
  let w (i : I) (j : J i) : ℝ := match j with
    | none => 0
    | some v => weights i v.1
  let selected (i : I) (j : J i) : Finset (B i) := match j with
    | none => fallback i
    | some v => integral i v
  let cost (i : I) (j : J i) (q : Bin) : ℝ :=
    (((selected i j).filter fun b => q ≤ bin i b).card : ℝ)
  have hw (i : I) (j : J i) : 0 ≤ w i j := by
    cases j with
    | none => exact le_rfl
    | some v => exact hweights i v.1 v.2
  have hwunit (i : I) : (∑ j, w i j) = 1 := by
    change (∑ j : Option {v // v ∈ support i},
      (match j with | none => 0 | some v => weights i v.1)) = 1
    rw [Fintype.sum_option]
    change 0 + (∑ v : {v // v ∈ support i}, weights i v.1) = 1
    rw [zero_add, Finset.univ_eq_attach (support i), Finset.sum_attach]
    exact hunit i
  have hcost (i : I) (j : J i) (q : Bin) : 0 ≤ cost i j q := by
    exact Nat.cast_nonneg _
  have hfall (i : I) (q : Bin) : cost i none q ≤ (C : ℝ) := by
    dsimp only [cost, selected]
    have hle : ((fallback i).filter fun b => q ≤ bin i b).card ≤ C :=
      (Finset.card_filter_le _ _).trans ((hfallback_card i).trans (hC i))
    exact_mod_cast hle
  obtain ⟨choice, hchoice⟩ := exists_selection_of_mixture w hw hwunit
    (fun _ => none) cost hcost (C : ℝ) (Nat.cast_nonneg C) hfall
  let F (i : I) := selected i (choice i)
  refine ⟨F, ?_, ?_⟩
  · intro i x hx
    dsimp only [F]
    cases hchoice_i : choice i with
    | none =>
        change ∃ b ∈ fallback i, x ∈ closedBall (c i b) (radius (bin i b))
        exact hfallback_cover i x hx
    | some v =>
        change ∃ b ∈ integral i v, x ∈ closedBall (c i b) (radius (bin i b))
        exact (hintegral i v).2 x hx
  · intro q
    have hmixed (i : I) :
        (∑ j, w i j * cost i j q) ≤
          ∑ b, if q ≤ bin i b then u i b else 0 := by
      change (∑ j : Option {v // v ∈ support i}, w i j * cost i j q) ≤ _
      rw [Fintype.sum_option]
      simp only [w, cost, selected, zero_mul, zero_add]
      calc
        (∑ v : {v // v ∈ support i},
            weights i v.1 * ((integral i v).filter fun b => q ≤ bin i b).card) =
            ∑ v : {v // v ∈ support i}, ∑ b,
              if q ≤ bin i b then weights i v.1 * v.1 b else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [FractionalTreeCover.weighted_tail_card_eq_sum]
          simp only [← (hintegral i v).1]
        _ = ∑ b, ∑ v : {v // v ∈ support i},
              if q ≤ bin i b then weights i v.1 * v.1 b else 0 := Finset.sum_comm
        _ = ∑ b, if q ≤ bin i b then
              (∑ v ∈ support i, weights i v * v b) else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          have hattach :
              (∑ v : {v // v ∈ support i}, weights i v.1 * v.1 b) =
                ∑ v ∈ support i, weights i v * v b :=
            by
              rw [Finset.univ_eq_attach (support i)]
              exact Finset.sum_attach (support i) (fun v => weights i v * v b)
          by_cases hb : q ≤ bin i b
          · simpa [hb] using hattach
          · simp [hb]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro b _
          by_cases hb : q ≤ bin i b
          · simpa [hb] using hdom i b
          · simp [hb]
    calc
      ((∑ i, ((F i).filter fun b => q ≤ bin i b).card : ℕ) : ℝ) =
          ∑ i, cost i (choice i) q := by
        push_cast
        rfl
      _ ≤ (∑ i, ∑ j, w i j * cost i j q) + (Fintype.card Bin : ℝ) * C :=
        hchoice q
      _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ => hmixed i) le_rfl


/-- The full abstract metric-cover connector from §4.2. Fractional covers on
finite demand nets are rounded simultaneously; after the prescribed net
enlargement, their bin-tail budget supplies normalized-radius covering. -/
theorem covers_of_fractional_column_tail_budget
    {X I Bin : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype I] [Fintype Bin] [LinearOrder Bin]
    {B : I → Type*} [∀ i, Fintype (B i)]
    (h : TreeMetric X) (origin : I → X) (D : I → Finset X)
    (c : (i : I) → B i → X) (bin : (i : I) → B i → Bin) (radius : Bin → ℝ)
    {S : Set X} {k : ℕ} {ζ : ℝ}
    (u : (i : I) → B i → ℝ) (hu : ∀ i b, 0 ≤ u i b)
    (hcover : ∀ i x, x ∈ D i → 1 ≤ ∑ b,
      if dist x (c i b) ≤ (k : ℝ) * radius (bin i b) then u i b else 0)
    (C : ℕ) (hC : ∀ i, (D i).card ≤ C)
    (hk : 0 < k) (hζ : 0 ≤ ζ) (hslack : 1 ≤ 3 * (k : ℝ) * ζ)
    (hne : S.Nonempty) (hc : ∀ i b, c i b ∈ S) (hr : ∀ q, 0 ≤ radius q)
    (hmono : ∀ q q', radius q ≤ radius q' → q ≤ q')
    (hnet : ∀ x ∈ S, ∃ i y, y ∈ D i ∧ dist y x ≤ (k : ℝ) * ζ)
    (htail : ∀ q : Bin,
      (∑ i, ∑ b, if q ≤ bin i b then u i b else 0) +
        (Fintype.card Bin : ℝ) * C ≤
      (k : ℝ) * (1 - 6 * ζ - radius q + 2 * ζ)) :
    Covers S k := by
  classical
  obtain ⟨F, hFcover, hFtail⟩ := exists_integral_column_covers_tail_bound
    h origin D c bin (fun q => (k : ℝ) * radius q) u hu hcover C hC
  let ι := Σ i, {b // b ∈ F i}
  let centre : ι → X := fun z => c z.1 z.2.1
  let selectedRadius : ι → ℝ := fun z => radius (bin z.1 z.2.1)
  apply covers_of_normalized_radius_budget hk hζ hslack hne centre selectedRadius
  · intro z
    exact hc z.1 z.2.1
  · intro z
    exact hr _
  · intro x hx
    obtain ⟨i, y, hyD, hyx⟩ := hnet x hx
    obtain ⟨b, hb, hby⟩ := hFcover i y hyD
    refine ⟨⟨i, ⟨b, hb⟩⟩, y, ?_, hyx⟩
    simpa only [centre, selectedRadius, mem_closedBall, dist_comm] using hby
  · intro z
    let q := bin z.1 z.2.1
    have hsubset :
        (Finset.univ.filter fun z' : ι => selectedRadius z ≤ selectedRadius z') ⊆
          Finset.univ.filter fun z' : ι => q ≤ bin z'.1 z'.2.1 := by
      intro z' hz'
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hmono _ _ (Finset.mem_filter.mp hz').2⟩
    have hsigma (q : Bin) :
        (Finset.univ.filter fun z' : ι => q ≤ bin z'.1 z'.2.1).card =
          ∑ i, ((F i).filter fun b => q ≤ bin i b).card := by
      simp only [Finset.card_filter]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.univ_eq_attach (F i)]
      simpa only using
        (Finset.sum_attach (F i) (fun b => if q ≤ bin i b then (1 : ℕ) else 0))
    have hcard :
        (Finset.univ.filter fun z' : ι => selectedRadius z ≤ selectedRadius z').card ≤
          ∑ i, ((F i).filter fun b => q ≤ bin i b).card :=
      (Finset.card_le_card hsubset).trans_eq (hsigma q)
    have hcard_real :
        ((Finset.univ.filter fun z' : ι => selectedRadius z ≤ selectedRadius z').card : ℝ) ≤
          ((∑ i, ((F i).filter fun b => q ≤ bin i b).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    exact (hcard_real.trans (hFtail q)).trans (htail q)

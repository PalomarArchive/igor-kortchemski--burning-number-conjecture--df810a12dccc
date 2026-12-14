/-
The zero-first-contact part of the rigidity argument of §3.3.

The compact-subtree mass estimate is an explicit hypothesis.  We derive atomlessness
and the upper length bound from a sequence of square contacts tending to zero.  The
general tightness assertion is deliberately not hidden: the point-split theorem below
records the one-graft case, while the tripod and interval arguments state precisely
their segment-tightness hypotheses.
-/
module

public import Burning.MassLengthBridge
public import Burning.RigidityMass
public import Burning.Geometry.Directions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning.RigidityInterval

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open Burning Burning.PriceCalculus
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal Interval Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- At a square contact `a`, monotonicity on `[a/2,a]` bounds the price at `a/2`
by `2a`. -/
theorem mass_half_contact_le {M : ℝ → ℝ} {a : ℝ}
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ primitive M r)
    (ha : 0 < a) (ha1 : a ≤ 1) (hcontact : primitive M a = a ^ 2) :
    M (a / 2) ≤ 2 * a := by
  have hh : a / 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hha : a / 2 ≤ a := by linarith
  have h0h : IntervalIntegrable M volume 0 (a / 2) := by
    apply hint.mono_set
    rw [uIcc_of_le hh.1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hh.2
  have hha' : IntervalIntegrable M volume (a / 2) a := by
    apply hint.mono_set
    rw [uIcc_of_le hha, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hh.1 ha1
  have htail : (a / 2) * M (a / 2) ≤ ∫ s in (a / 2)..a, M s := by
    calc
      (a / 2) * M (a / 2) = ∫ _s in (a / 2)..a, M (a / 2) := by rw [intervalIntegral.integral_const]; ring
      _ ≤ ∫ s in (a / 2)..a, M s := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hha intervalIntegrable_const hha'
        intro s hs
        exact hmono hh ⟨hh.1.trans hs.1.le, hs.2.le.trans ha1⟩ hs.1.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0h hha'
  change primitive M (a / 2) + (∫ s in (a / 2)..a, M s) = primitive M a at hsplit
  have hnonneg : 0 ≤ primitive M (a / 2) :=
    (sq_nonneg (a / 2)).trans (hFlower _ hh)
  rw [hcontact] at hsplit
  nlinarith

variable [CompactSpace X] [BorelSpace X]

omit [CompactSpace X] [BorelSpace X] in
/-- Zero first contact forces every singleton to have zero mass. -/
theorem singleton_mass_eq_zero (_h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ primitive M r)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 0))
    (hcontact : ∀ n, primitive M (a n) = (a n) ^ 2) (x : X) : σ {x} = 0 := by
  have hbound (n : ℕ) : (σ {x}).toReal ≤ 2 * a n := by
    have hsub : ({x} : Set X) ⊆ closedBall x (a n / 2) := by
      intro y hy
      have he : y = x := hy
      subst y
      exact mem_closedBall_self (div_nonneg (ha n).le (by norm_num))
    calc
      (σ {x}).toReal ≤ (σ (closedBall x (a n / 2))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ M (a n / 2) := hprice x _ ⟨div_pos (ha n) (by norm_num), by linarith [ha1 n]⟩
      _ ≤ 2 * a n := mass_half_contact_le hmono hint hFlower (ha n) (ha1 n) (hcontact n)
  have hlim' : Tendsto (fun n => 2 * a n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  have hz : (σ {x}).toReal = 0 :=
    le_antisymm (ge_of_tendsto hlim' (Eventually.of_forall fun n => hbound n)) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top σ _)

/-- The checked conditional mass estimate for a compact subtree at every positive
scale at most half its length. -/
def CompactSubtreeMassEstimate (σ : Measure X) (M : ℝ → ℝ) : Prop :=
  ∀ (S : Set X), IsCompact S →
    (∀ u ∈ S, ∀ v ∈ S, segment u v ⊆ S) →
    RealTree.lengthMeasure X S ≠ ∞ → 0 < (RealTree.lengthMeasure X S).toReal →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * r ≤ (RealTree.lengthMeasure X S).toReal →
      (σ S).toReal * r ^ 2 ≤ (RealTree.lengthMeasure X S).toReal * primitive M r

/-- The existing checked finite-atomic estimate, when available on compact subtree
subtypes, supplies the mass estimate used in this module. -/
theorem compactSubtreeMassEstimate_of_finiteAtomic (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume)
    (hfinite : ∀ S : Set X, CompactMassBound.FiniteAtomicEstimate (X := S)) :
    CompactSubtreeMassEstimate σ M := by
  intro S hS hconv hfin hpos r hr hr1 hrL
  have hne : S.Nonempty := by
    by_contra! hempty
    rw [hempty] at hpos
    simp at hpos
  exact mass_bound_subtree_of_finiteAtomic h hS hne hconv σ
    (fun x _ => hprice x) hInt (hfinite S) hfin hr hr1 hrL

/-- Every compact subtree, including one of zero skeletal length, is dominated by
arc length. -/
theorem mass_le_length_of_compactSubtree (h : TreeMetric X) (σ : Measure X)
    [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ primitive M r)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 0))
    (hcontact : ∀ n, primitive M (a n) = (a n) ^ 2)
    (hmass : CompactSubtreeMassEstimate σ M)
    {S : Set X} (hS : IsCompact S)
    (hconv : ∀ u ∈ S, ∀ v ∈ S, segment u v ⊆ S)
    (hfin : RealTree.lengthMeasure X S ≠ ∞) :
    σ S ≤ RealTree.lengthMeasure X S := by
  let μ := RealTree.lengthMeasure X
  have hatom := singleton_mass_eq_zero h σ hprice hmono hint hFlower ha ha1 hlim hcontact
  by_cases hzero : μ S = 0
  · have hsub : S.Subsingleton := by
      intro u hu v hv
      by_contra huv
      have hseg : segment u v ⊆ S := hconv u hu v hv
      have hm := (measure_mono (μ := μ) hseg).trans_eq hzero
      rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h u v).1] at hm
      have hp : 0 < ENNReal.ofReal (dist u v) := ENNReal.ofReal_pos.mpr (dist_pos.mpr huv)
      exact (not_le_of_gt hp) hm
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have he : S = {x} := by
        ext y
        constructor
        · intro hy
          exact hsub hy hx
        · intro hy
          have he : y = x := hy
          simpa [he] using hx
      simp [he, hatom]
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
  · have hpos : 0 < (μ S).toReal :=
      ENNReal.toReal_pos hzero hfin
    have hreal : (σ S).toReal ≤ (μ S).toReal := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((μ S).toReal / 4) (by positivity)
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha N)] at hd
      have hest := hmass S hS hconv hfin hpos (ha N) (ha1 N) (by linarith)
      rw [hcontact N] at hest
      nlinarith [sq_pos_of_pos (ha N)]
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ENNReal.toReal_nonneg).mpr hreal

/-- The zero-contact geometric package: atomlessness and domination of every
compact subtree by skeletal length. -/
theorem atomless_and_mass_le_length (h : TreeMetric X) (σ : Measure X)
    [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ primitive M r)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 0))
    (hcontact : ∀ n, primitive M (a n) = (a n) ^ 2)
    (hmass : CompactSubtreeMassEstimate σ M) :
    (∀ x : X, σ {x} = 0) ∧
      ∀ (S : Set X), IsCompact S →
        (∀ u ∈ S, ∀ v ∈ S, segment u v ⊆ S) → RealTree.lengthMeasure X S ≠ ∞ →
        σ S ≤ RealTree.lengthMeasure X S := by
  constructor
  · exact singleton_mass_eq_zero h σ hprice hmono hint hFlower ha ha1 hlim hcontact
  · intro S hS hconv hfin
    exact mass_le_length_of_compactSubtree h σ hprice hmono hint hFlower ha ha1 hlim
      hcontact hmass hS hconv hfin

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- A total tight mass plus the upper bound on both sides of a one-point split
forces tightness on both sides.  This is the exact complementary-graft input used
below; arbitrary compact subtrees require a countable graft decomposition. -/
theorem tight_of_pointSplit (μ σ : Measure X) {P Q : Set X} {x : X}
    (hfin : μ univ ≠ ∞) (htotal : σ univ = μ univ) (hx : μ {x} = 0)
    (hunion : P ∪ Q = univ) (hinter : P ∩ Q = {x}) (hQmeas : MeasurableSet Q)
    (hP : σ P ≤ μ P) (hQ : σ Q ≤ μ Q) :
    σ P = μ P ∧ σ Q = μ Q ∧ σ {x} = 0 := by
  have h := tight_measure_of_split μ σ hfin htotal hx hunion hinter hQmeas hP hQ
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
private theorem isPreconnected_segment (h : TreeMetric X) (u v : X) :
    IsPreconnected (segment u v) := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h u v).1
  rw [RealTree.segment_eq_image h.1 hγ]
  exact isPreconnected_Icc.image _ hγ.continuousOn

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
private theorem direction_mem_of_mem_segment
    {o u z : X} (hz : z ∈ segment o u) (hzo : z ≠ o) : z ∈ openTreeDirection o u := by
  change 0 < gromovProduct o u z
  rw [gromovProduct_eq]
  have hd := mem_segment_iff.mp hz
  linarith [dist_pos.mpr hzo, dist_comm o z, dist_comm z u]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The two complementary branches determined by an open direction form a compact
one-point split of the ambient tree. -/
theorem direction_pointSplit [Nonempty X] (h : TreeMetric X) (o u : X) :
    IsCompact (insert o (openTreeDirection o u)) ∧
    IsCompact (openTreeDirection o u)ᶜ ∧
    (∀ x ∈ insert o (openTreeDirection o u), ∀ y ∈ insert o (openTreeDirection o u),
      segment x y ⊆ insert o (openTreeDirection o u)) ∧
    (∀ x ∈ (openTreeDirection o u)ᶜ, ∀ y ∈ (openTreeDirection o u)ᶜ,
      segment x y ⊆ (openTreeDirection o u)ᶜ) ∧
    insert o (openTreeDirection o u) ∪ (openTreeDirection o u)ᶜ = univ ∧
    insert o (openTreeDirection o u) ∩ (openTreeDirection o u)ᶜ = {o} := by
  let D := openTreeDirection o u
  have hDopen : IsOpen D := isOpen_treeDirection o u
  have hPcomp : IsCompact (insert o D) := by
    by_cases hu : u = o
    · subst u
      have he : openTreeDirection o o = ∅ := by ext z; simp [openTreeDirection]
      change IsCompact (insert o (openTreeDirection o o))
      rw [he]
      simp
    · rw [← closure_treeDirection h hu]
      exact isClosed_closure.isCompact
  have hPconv : ∀ x ∈ insert o D, ∀ y ∈ insert o D, segment x y ⊆ insert o D :=
    fun _ hx _ hy => segment_subset_closedTreeDirection h.1 hx hy
  have hQconv : ∀ x ∈ Dᶜ, ∀ y ∈ Dᶜ, segment x y ⊆ Dᶜ := by
    intro x hx y hy z hz hzD
    by_cases hu : u = o
    · subst u
      simp [D, openTreeDirection] at hzD
    by_cases hzo : z = o
    · subst z
      exact (root_notMem_treeDirection o u) hzD
    have hcompz : connectedComponentIn ({o} : Set X)ᶜ z = D :=
      ((treeDirection_eq_of_mem h.1 hzD).trans
        (treeDirection_eq_connectedComponentIn h hzo)).symm
    have hpre := isPreconnected_segment h x y
    by_cases hox : o ∈ segment x y
    · rw [segment_eq_union_of_mem h.1 hox] at hz
      rcases hz with hzx | hzy
      · have hd : x ∈ openTreeDirection o z := mem_treeDirection_symm
          (direction_mem_of_mem_segment (segment_comm x o ▸ hzx) hzo)
        exact hx (mem_treeDirection_trans h.1 hzD hd)
      · have hd : y ∈ openTreeDirection o z := mem_treeDirection_symm
          (direction_mem_of_mem_segment hzy hzo)
        exact hy (mem_treeDirection_trans h.1 hzD hd)
    · have hsub : segment x y ⊆ ({o} : Set X)ᶜ := by
        intro w hw hwo
        exact hox (mem_singleton_iff.mp hwo ▸ hw)
      have hsubcc : segment x y ⊆ connectedComponentIn ({o} : Set X)ᶜ x :=
        hpre.subset_connectedComponentIn (RealTree.left_mem_segment x y) hsub
      have hzcc := hsubcc hz
      have hcxz : connectedComponentIn ({o} : Set X)ᶜ x =
          connectedComponentIn ({o} : Set X)ᶜ z := connectedComponentIn_eq hzcc
      have hxcc : x ∈ connectedComponentIn ({o} : Set X)ᶜ z := by
        rw [← hcxz]
        exact mem_connectedComponentIn (hsub (RealTree.left_mem_segment x y))
      rw [hcompz] at hxcc
      exact hx hxcc
  have hunion : insert o D ∪ Dᶜ = univ := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  have hinter : insert o D ∩ Dᶜ = {o} := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxD⟩
      · exact hx
      · exact (hxD hx).elim
    · intro hx
      have he : x = o := hx
      subst x
      exact ⟨mem_insert _ _, by exact root_notMem_treeDirection o u⟩
  exact ⟨hPcomp, hDopen.isClosed_compl.isCompact, hPconv, hQconv, hunion, hinter⟩

/-- A closed direction and all its complementary directions are tight. -/
theorem tight_closedDirection [Nonempty X] (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ primitive M r)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 0))
    (hcontact : ∀ n, primitive M (a n) = (a n) ^ 2)
    (hmass : CompactSubtreeMassEstimate σ M)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞) (htotal : σ univ = RealTree.lengthMeasure X univ)
    (o u : X) :
    σ (insert o (openTreeDirection o u)) = RealTree.lengthMeasure X (insert o (openTreeDirection o u)) := by
  let μ := RealTree.lengthMeasure X
  obtain ⟨hPc, hQc, hPv, hQv, hu, hi⟩ := direction_pointSplit h o u
  have hPfin : μ (insert o (openTreeDirection o u)) ≠ ∞ :=
    ((measure_mono (subset_univ _)).trans_lt hfin.lt_top).ne
  have hQfin : μ (openTreeDirection o u)ᶜ ≠ ∞ :=
    ((measure_mono (subset_univ _)).trans_lt hfin.lt_top).ne
  have hP := mass_le_length_of_compactSubtree h σ hprice hmono hint hFlower ha ha1 hlim
    hcontact hmass hPc hPv hPfin
  have hQ := mass_le_length_of_compactSubtree h σ hprice hmono hint hFlower ha ha1 hlim
    hcontact hmass hQc hQv hQfin
  exact (tight_of_pointSplit μ σ hfin htotal (skeletal_length_singleton h o) hu hi
    (isOpen_treeDirection o u).isClosed_compl.measurableSet hP hQ).1

/-- Three equal-length radial segments in distinct directions force the ball price
at their common radius to be at least three times that radius. -/
theorem tripod_mass_lower (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (htight : ∀ u v : X, σ (segment u v) = RealTree.lengthMeasure X (segment u v))
    {o u v w : X} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : dist o u = r) (hv : dist o v = r) (hw : dist o w = r)
    (huv : openTreeDirection o u ≠ openTreeDirection o v)
    (hvw : openTreeDirection o v ≠ openTreeDirection o w)
    (huw : openTreeDirection o u ≠ openTreeDirection o w)
    (hatom : σ {o} = 0) : 3 * r ≤ M r := by
  let μ := RealTree.lengthMeasure X
  have hinter (a b : X) (hab : openTreeDirection o a ≠ openTreeDirection o b) :
      segment o a ∩ segment o b = {o} := by
    ext z
    constructor
    · rintro ⟨hza, hzb⟩
      by_cases hzo : z = o
      · exact hzo
      · have hd : openTreeDirection o a = openTreeDirection o b := by
          rw [treeDirection_eq_of_mem h.1 (direction_mem_of_mem_segment hza hzo),
            treeDirection_eq_of_mem h.1 (direction_mem_of_mem_segment hzb hzo)]
        exact (hab hd).elim
    · intro hz
      have he : z = o := hz
      subst z
      exact ⟨RealTree.left_mem_segment _ _, RealTree.left_mem_segment _ _⟩
  have hσ (a : X) (ha : dist o a = r) : σ (segment o a) = ENNReal.ofReal r := by
    rw [htight, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h o a).1, ha]
  have hpair : σ (segment o u ∪ segment o v) = ENNReal.ofReal r + ENNReal.ofReal r := by
    have hm := measure_union_add_inter (μ := σ) (segment o u) (RealTree.measurableSet_segment o v)
    rw [hinter u v huv, hatom, add_zero, hσ u hu, hσ v hv] at hm
    exact hm
  have htri_inter : (segment o u ∪ segment o v) ∩ segment o w = {o} := by
    rw [union_inter_distrib_right, hinter u w huw, hinter v w hvw, union_self]
  have htri : σ (segment o u ∪ segment o v ∪ segment o w) =
      ENNReal.ofReal r + ENNReal.ofReal r + ENNReal.ofReal r := by
    have hm := measure_union_add_inter (μ := σ) (segment o u ∪ segment o v)
      (RealTree.measurableSet_segment o w)
    rw [htri_inter, hatom, add_zero, hpair, hσ w hw] at hm
    exact hm
  have hsub : segment o u ∪ segment o v ∪ segment o w ⊆ closedBall o r := by
    apply union_subset
    · apply union_subset
      · intro z hz
        apply segment_subset_closedBall h.1 (mem_closedBall_self hr.le) ?_ hz
        rw [mem_closedBall, dist_comm, hu]
      · intro z hz
        apply segment_subset_closedBall h.1 (mem_closedBall_self hr.le) ?_ hz
        rw [mem_closedBall, dist_comm, hv]
    · intro z hz
      apply segment_subset_closedBall h.1 (mem_closedBall_self hr.le) ?_ hz
      rw [mem_closedBall, dist_comm, hw]
  have hm := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (hprice o r ⟨hr, hr1⟩)
  rw [htri] at hm
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hr.le] at hm
  linarith

/-- Analytic form of the tripod obstruction: if every sufficiently small radius has
price at least `3r`, no square-contact sequence can tend to zero. -/
theorem no_three_mul_mass_near_zero {M : ℝ → ℝ}
    (hint : IntervalIntegrable M volume 0 1) {R : ℝ} (hR : 0 < R)
    (hlower : ∀ r ∈ Ioo (0 : ℝ) R, 3 * r ≤ M r)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 0))
    (hcontact : ∀ n, primitive M (a n) = (a n) ^ 2) : False := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim R hR
  let n := N
  have hd := hN n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (ha n)] at hd
  have hn : 0 < a n := ha n
  have hn1 : a n ≤ 1 := ha1 n
  have hInt : IntervalIntegrable M volume 0 (a n) := by
    apply hint.mono_set
    rw [uIcc_of_le hn.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hn1
  have hlinear : IntervalIntegrable (fun s : ℝ => 3 * s) volume 0 (a n) :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 (a n)
  have hm : (∫ s in (0 : ℝ)..(a n), 3 * s) ≤ ∫ s in (0 : ℝ)..(a n), M s := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hn.le hlinear hInt
    intro s hs
    exact hlower s ⟨hs.1, hs.2.trans hd⟩
  have heval : (∫ s in (0 : ℝ)..(a n), 3 * s) = 3 * (a n) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hc := hcontact n
  rw [heval] at hm
  change 3 * (a n) ^ 2 / 2 ≤ primitive M (a n) at hm
  rw [hc] at hm
  nlinarith [sq_pos_of_pos hn]

/-- Complete tripod contradiction, conditional only on tightness of its radial
segments. -/
theorem tripod_contradiction (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (htight : ∀ u v : X, σ (segment u v) = RealTree.lengthMeasure X (segment u v))
    (hint : IntervalIntegrable M volume 0 1)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 0))
    (hcontact : ∀ n, primitive M (a n) = (a n) ^ 2)
    {o u v w : X} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : dist o u = r) (hv : dist o v = r) (hw : dist o w = r)
    (huv : openTreeDirection o u ≠ openTreeDirection o v)
    (hvw : openTreeDirection o v ≠ openTreeDirection o w)
    (huw : openTreeDirection o u ≠ openTreeDirection o w)
    (hatom : σ {o} = 0) : False := by
  refine no_three_mul_mass_near_zero hint hr ?_ ha ha1 hlim hcontact
  intro s hs
  obtain ⟨γu, hγu⟩ := ((treeMetric_iff X).mp h o u).1
  obtain ⟨γv, hγv⟩ := ((treeMetric_iff X).mp h o v).1
  obtain ⟨γw, hγw⟩ := ((treeMetric_iff X).mp h o w).1
  have hsu : s ∈ Icc 0 (dist o u) := ⟨hs.1.le, by rw [hu]; exact hs.2.le⟩
  have hsv : s ∈ Icc 0 (dist o v) := ⟨hs.1.le, by rw [hv]; exact hs.2.le⟩
  have hsw : s ∈ Icc 0 (dist o w) := ⟨hs.1.le, by rw [hw]; exact hs.2.le⟩
  have hdu : dist o (γu s) = s := hγu.dist_left hsu
  have hdv : dist o (γv s) = s := hγv.dist_left hsv
  have hdw : dist o (γw s) = s := hγw.dist_left hsw
  have hdir (a : X) (γ : ℝ → X) (hγ : RealTree.IsSegment o a γ)
      (hs' : s ∈ Icc 0 (dist o a)) : openTreeDirection o (γ s) = openTreeDirection o a := by
    symm
    apply treeDirection_eq_of_mem h.1
    exact direction_mem_of_mem_segment
      (by rw [RealTree.segment_eq_image h.1 hγ]; exact ⟨s, hs', rfl⟩)
      (by intro he; have hd := hγ.dist_left hs'; rw [he, dist_self] at hd; linarith [hs.1])
  have eu := hdir u γu hγu hsu
  have ev := hdir v γv hγv hsv
  have ew := hdir w γw hγw hsw
  exact tripod_mass_lower h σ hprice htight hs.1 (hs.2.trans hr1) hdu hdv hdw
    (fun he => huv (eu.symm.trans (he.trans ev)))
    (fun he => hvw (ev.symm.trans (he.trans ew)))
    (fun he => huw (eu.symm.trans (he.trans ew))) hatom

/-- The integral part of interval price rigidity.  If every interior radius has a
ball of mass `2r`, then the normalized monotone price is exactly `2r`. -/
theorem price_eq_two_mul_of_ball_mass {M : ℝ → ℝ}
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFone : primitive M 1 = 1)
    (hlower : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * r ≤ M r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, M r = 2 * r := by
  have htwo : IntervalIntegrable (fun s : ℝ => 2 * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hf : IntervalIntegrable (fun s => M s - 2 * s) volume 0 1 := hint.sub htwo
  have hnonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ M s - 2 * s :=
    fun s hs => sub_nonneg.mpr (hlower s hs)
  have hzero : (∫ s in (0 : ℝ)..1, (M s - 2 * s)) = 0 := by
    rw [intervalIntegral.integral_sub hint htwo,
      intervalIntegral.integral_const_mul, integral_id]
    change primitive M 1 - _ = 0
    rw [hFone]
    norm_num
  intro r hr
  apply le_antisymm ?_ (hlower r hr)
  by_contra! hgt
  let d := M r - 2 * r
  let t := min 1 (r + d / 4)
  have hd : 0 < d := sub_pos.mpr hgt
  have hrt : r < t := by
    dsimp [t]
    exact lt_min hr.2 (by dsimp [d]; linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht0 : 0 ≤ t := by linarith [hr.1]
  have h0r : IntervalIntegrable (fun s => M s - 2 * s) volume 0 r := by
    apply hf.mono_set
    rw [uIcc_of_le hr.1.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hr.2.le
  have hrti : IntervalIntegrable (fun s => M s - 2 * s) volume r t := by
    apply hf.mono_set
    rw [uIcc_of_le hrt.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hr.1.le ht1
  have ht1i : IntervalIntegrable (fun s => M s - 2 * s) volume t 1 := by
    apply hf.mono_set
    rw [uIcc_of_le ht1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ht0 le_rfl
  have hpiece (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      0 ≤ ∫ s in u..v, (M s - 2 * s) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict huv
    have hIoo : 0 ≤ᵐ[volume.restrict (Ioo u v)] fun s => M s - 2 * s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hnonneg s ⟨hu.trans_lt hs.1, hs.2.trans_le hv⟩
    have hIoc := ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc hIoo
    exact ae_restrict_of_ae_eq_of_ae_restrict Ioc_ae_eq_Icc hIoc
  have h0 := hpiece 0 r le_rfl hr.1.le hr.2.le
  have h1 := hpiece t 1 ht0 ht1 le_rfl
  have hmiddle : (t - r) * (d / 2) ≤ ∫ s in r..t, (M s - 2 * s) := by
    calc
      (t - r) * (d / 2) = ∫ _s in r..t, d / 2 := by simp; ring
      _ ≤ ∫ s in r..t, (M s - 2 * s) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hrt.le intervalIntegrable_const hrti
        intro s hs
        have hst : s ≤ t := hs.2.le
        have hbound : s ≤ r + d / 4 := hst.trans (min_le_right _ _)
        have hm : M r ≤ M s :=
          hmono ⟨hr.1.le, hr.2.le⟩ ⟨hr.1.le.trans hs.1.le, hs.2.le.trans ht1⟩ hs.1.le
        dsimp [d]
        linarith
  have hsplit0 := intervalIntegral.integral_add_adjacent_intervals h0r hrti
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hrti ht1i
  have hpos : 0 < (t - r) * (d / 2) := mul_pos (sub_pos.mpr hrt) (by positivity)
  have h0ti : IntervalIntegrable (fun s => M s - 2 * s) volume 0 t := h0r.trans hrti
  have hwhole := intervalIntegral.integral_add_adjacent_intervals h0ti ht1i
  rw [hzero] at hwhole
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- On a long metric interval, every sufficiently small radius has a centred
subinterval whose endpoints are at distance `2r`. -/
theorem exists_interval_ball_of_dist (h : TreeMetric X) {u v : X}
    (huv : (univ : Set X) = segment u v) (hD : 8 ≤ dist u v)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ c p q : X, closedBall c r = segment p q ∧ dist p q = 2 * r := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h u v).1
  let D := dist u v
  let m := D / 2
  let c := γ m
  let p := γ (m - r)
  let q := γ (m + r)
  have hD0 : 0 ≤ D := dist_nonneg
  have hm : m ∈ Icc 0 D := ⟨by dsimp [m]; positivity, by dsimp [m]; linarith⟩
  have hl : m - r ∈ Icc 0 D := by constructor <;> dsimp [m] <;> linarith
  have hh : m + r ∈ Icc 0 D := by constructor <;> dsimp [m] <;> linarith
  refine ⟨c, p, q, ?_, ?_⟩
  · ext z
    have hzuv : z ∈ segment u v := by rw [← huv]; exact mem_univ z
    have ht : dist u z ∈ Icc 0 D := by
      have hs := mem_segment_iff.mp hzuv
      exact ⟨dist_nonneg, by dsimp [D]; linarith [dist_nonneg (x := z) (y := v)]⟩
    have heq : γ (dist u z) = z := RealTree.eq_of_dist_add_dist h.1 hγ (mem_segment_iff.mp hzuv)
    have hcz : dist c z = |m - dist u z| := by
      calc
        dist c z = dist c (γ (dist u z)) := by rw [heq]
        _ = |m - dist u z| := by simpa only [c] using hγ.2.2 m hm _ ht
    have hpq : dist p q = |(m - r) - (m + r)| := hγ.2.2 _ hl _ hh
    have hpqval : dist p q = 2 * r := by rw [hpq]; rw [show (m - r) - (m + r) = -(2 * r) by ring,
      abs_neg, abs_of_pos (by positivity : 0 < 2 * r)]
    constructor
    · intro hz
      rw [mem_closedBall, dist_comm z c, hcz] at hz
      rw [abs_le] at hz
      rw [mem_segment_iff]
      have hpz : dist p z = |(m - r) - dist u z| := by
        calc
          dist p z = dist p (γ (dist u z)) := by rw [heq]
          _ = |(m - r) - dist u z| := by simpa only [p] using hγ.2.2 _ hl _ ht
      have hzq : dist z q = |dist u z - (m + r)| := by
        calc
          dist z q = dist (γ (dist u z)) q := by rw [heq]
          _ = |dist u z - (m + r)| := by simpa only [q] using hγ.2.2 _ ht _ hh
      rw [hpz, hzq, hpqval, abs_of_nonpos (by linarith : (m - r) - dist u z ≤ 0),
        abs_of_nonpos (by linarith : dist u z - (m + r) ≤ 0)]
      ring
    · intro hz
      have hs := mem_segment_iff.mp hz
      have hpz : dist p z = |(m - r) - dist u z| := by
        calc
          dist p z = dist p (γ (dist u z)) := by rw [heq]
          _ = |(m - r) - dist u z| := by simpa only [p] using hγ.2.2 _ hl _ ht
      have hzq : dist z q = |dist u z - (m + r)| := by
        calc
          dist z q = dist (γ (dist u z)) q := by rw [heq]
          _ = |dist u z - (m + r)| := by simpa only [q] using hγ.2.2 _ ht _ hh
      rw [hpqval, hpz, hzq] at hs
      by_cases hlo : dist u z ≤ m - r
      · have hhi : dist u z ≤ m + r := hlo.trans (by linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ (m - r) - dist u z),
          abs_of_nonpos (by linarith : dist u z - (m + r) ≤ 0)] at hs
        have he : dist u z = m - r := by linarith
        rw [mem_closedBall, dist_comm z c, hcz, abs_le]
        constructor <;> linarith
      · have hlo' : m - r ≤ dist u z := le_of_not_ge hlo
        by_cases hhi : m + r ≤ dist u z
        · rw [abs_of_nonpos (by linarith : (m - r) - dist u z ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ dist u z - (m + r))] at hs
          have he : dist u z = m + r := by linarith
          rw [mem_closedBall, dist_comm z c, hcz, abs_le]
          constructor <;> linarith
        · have hhi' : dist u z ≤ m + r := le_of_not_ge hhi
          rw [mem_closedBall, dist_comm z c, hcz, abs_le]
          constructor <;> linarith
  · have hpq : dist p q = |(m - r) - (m + r)| := hγ.2.2 _ hl _ hh
    rw [hpq, show (m - r) - (m + r) = -(2 * r) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * r)]

/-- Full interval price rigidity: tight subsegments supply the lower bound and the
unit primitive supplies the matching integral. -/
theorem interval_price_rigidity (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFone : primitive M 1 = 1)
    (htight : ∀ u v : X, σ (segment u v) = RealTree.lengthMeasure X (segment u v))
    {u v : X} (huv : (univ : Set X) = segment u v)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ) :
    ∀ r ∈ Ioo (0 : ℝ) 1, M r = 2 * r := by
  have hD : 8 ≤ dist u v := by
    have hlen : RealTree.lengthMeasure X univ = ENNReal.ofReal (dist u v) := by
      rw [huv, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h u v).1]
    rw [hlen] at hL
    exact ENNReal.ofReal_le_ofReal_iff dist_nonneg |>.mp hL
  apply price_eq_two_mul_of_ball_mass hmono hint hFone
  intro r hr
  obtain ⟨c, p, q, hball, hpq⟩ := exists_interval_ball_of_dist h huv hD hr.1 hr.2
  have hmass : σ (closedBall c r) = ENNReal.ofReal (2 * r) := by
    rw [hball, htight, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h p q).1, hpq]
  have hm := hprice c r hr
  rw [hmass, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr.1.le)] at hm
  exact hm

end Burning.RigidityInterval

/-
The mass discrepancy for directions based at the length core.  The mass
argument is kept separate from the construction of the auxiliary group of
closed directions used in the upper bound.
-/
module

public import Burning.Explicit.LengthCore
public import Burning.Geometry.Directions
public import Burning.FiniteAtomicMass
public import Burning.MassLengthBridge

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- The unit-radius mass-bound estimate implies mass at most length when the
integrated price is at most one.  This small deduction is independent of the
geometry of the subtree. -/
theorem mass_le_length_of_unit_price {m ℓ F : ℝ} (hℓ : 0 ≤ ℓ) (hF : F ≤ 1)
    (hprice : m * (1 : ℝ) ^ 2 ≤ ℓ * F) : m ≤ ℓ := by
  calc
    m = m * (1 : ℝ) ^ 2 := by ring
    _ ≤ ℓ * F := hprice
    _ ≤ ℓ * 1 := mul_le_mul_of_nonneg_left hF hℓ
    _ = ℓ := mul_one ℓ

/-- Every compact subtree of length at least two has mass at most its length. -/
def CompactSubtreeMassBound [MeasurableSpace X] [BorelSpace X]
    (S : Set X) (σ : Measure X) : Prop :=
  ∀ C, C ⊆ S → IsCompact C → (∀ x ∈ C, ∀ y ∈ C, segment x y ⊆ C) →
    2 ≤ (RealTree.lengthMeasure X C).toReal →
    (σ C).toReal ≤ (RealTree.lengthMeasure X C).toReal

/-- Build `CompactSubtreeMassBound` from a unit-radius price estimate. -/
theorem compactSubtreeMassBound_of_unit_price [MeasurableSpace X] [BorelSpace X]
    {S : Set X} {σ : Measure X} {F : ℝ} (hF : F ≤ 1)
    (hprice : ∀ C, C ⊆ S → IsCompact C → (∀ x ∈ C, ∀ y ∈ C, segment x y ⊆ C) →
      2 ≤ (RealTree.lengthMeasure X C).toReal →
      (σ C).toReal * (1 : ℝ) ^ 2 ≤ (RealTree.lengthMeasure X C).toReal * F) :
    CompactSubtreeMassBound S σ := by
  intro C hCS hC hconv hlen
  exact mass_le_length_of_unit_price ENNReal.toReal_nonneg hF (hprice C hCS hC hconv hlen)

/-- A unit price for a finite measure induces the mass bound on all compact
subtrees of length at least two. -/
theorem compactSubtreeMassBound_of_price [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hSfin : RealTree.lengthMeasure X S ≠ ⊤)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : ∀ x ∈ S, ∀ s ∈ Ioo (0 : ℝ) 1, (σ (Metric.closedBall x s)).toReal ≤ M s)
    (hint : IntegrableOn M (Ioo (0 : ℝ) 1) volume) (hbudget : PriceCalculus.primitive M 1 ≤ 1) :
    CompactSubtreeMassBound S σ := by
  refine compactSubtreeMassBound_of_unit_price hbudget ?_
  intro C hCS hC hconv hlen
  have hne : C.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty, ENNReal.toReal_zero] at hlen
    norm_num at hlen
  have hCfin : RealTree.lengthMeasure X C ≠ ⊤ :=
    ne_top_of_le_ne_top hSfin (measure_mono hCS)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : Nonempty C := hne.to_subtype
  exact mass_bound_subtree_of_finiteAtomic h hC hne hconv σ
    (fun x hx s hs => hprice x (hCS hx) s hs) hint (finiteAtomicEstimate (treeMetric_subtype h hconv))
    hCfin zero_lt_one le_rfl (by simpa using hlen)

namespace CoreDirectionMass

private theorem measurable_direction [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : IsClosed S) (p a : X) : MeasurableSet (treeDirection S p a) :=
  hS.measurableSet.inter (isOpen_treeDirection p a).measurableSet

private theorem direction_subset (S : Set X) (p a : X) : treeDirection S p a ⊆ S :=
  inter_subset_left

private theorem isCompact_compl_direction [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} (hS : IsCompact S) (p a : X) :
    IsCompact (S \ treeDirection S p a) := by
  have heq : S \ treeDirection S p a = S \ openTreeDirection p a := by
    ext x
    simp only [mem_sdiff, treeDirection, openTreeDirection, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact hS.diff (isOpen_treeDirection p a)

private theorem union_compl_direction (S : Set X) (p a : X) :
    treeDirection S p a ∪ (S \ treeDirection S p a) = S :=
  union_sdiff_cancel (direction_subset S p a)

private theorem length_finite [MeasurableSpace X] [BorelSpace X]
    {S : Set X} {L : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L)
    {A : Set X} (hAS : A ⊆ S) : RealTree.lengthMeasure X A ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := RealTree.lengthMeasure X S) _ (measure_mono hAS)
  rw [hL]
  exact ENNReal.ofReal_ne_top

private theorem toReal_add_of_disjoint [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {A B : Set X} (hB : MeasurableSet B) (hdis : Disjoint A B)
    (hA : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    (μ (A ∪ B)).toReal = (μ A).toReal + (μ B).toReal := by
  rw [measure_union hdis hB, ENNReal.toReal_add hA hBfin]

private theorem toReal_add_measure_add_inter [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {A B : Set X} (hB : MeasurableSet B)
    (hA : μ A ≠ ∞) (hBfin : μ B ≠ ∞) (hAB : μ (A ∩ B) ≠ ∞)
    (hUnion : μ (A ∪ B) ≠ ∞) :
    (μ A).toReal + (μ B).toReal = (μ (A ∪ B)).toReal + (μ (A ∩ B)).toReal := by
  have h := measure_union_add_inter (μ := μ) A hB
  calc
    (μ A).toReal + (μ B).toReal = (μ A + μ B).toReal :=
      (ENNReal.toReal_add hA hBfin).symm
    _ = (μ (A ∪ B) + μ (A ∩ B)).toReal := congrArg ENNReal.toReal h.symm
    _ = (μ (A ∪ B)).toReal + (μ (A ∩ B)).toReal :=
      ENNReal.toReal_add hUnion hAB

private noncomputable def directionUnion (S : Set X) (p : X) (J : Set (range (openTreeDirection p))) : Set X :=
  S ∩ insert p (⋃ d : J, (d.1 : Set X))

private theorem isOpen_direction_mem {p : X} (d : range (openTreeDirection p)) :
    IsOpen (d : Set X) := by
  obtain ⟨a, ha⟩ := d.property
  rw [← ha]
  exact isOpen_treeDirection p a

private theorem directionUnion_eq_sdiff (h : TreeMetric X) {S : Set X} (p : X)
    (J : Set (range (openTreeDirection p))) :
    directionUnion S p J = S \ ⋃ d : {d : range (openTreeDirection p) // d ∉ J},
      (d.1 : Set X) := by
  ext x
  constructor
  · rintro ⟨hxS, hx | hx⟩
    · refine ⟨hxS, ?_⟩
      intro h
      obtain ⟨d, hd⟩ := mem_iUnion.mp h
      rw [hx] at hd
      obtain ⟨a, ha⟩ := d.1.property
      exact root_notMem_treeDirection p a (by rwa [← ha] at hd)
    · refine ⟨hxS, ?_⟩
      intro hcomp
      obtain ⟨e, he⟩ := mem_iUnion.mp hx
      obtain ⟨f, hf⟩ := mem_iUnion.mp hcomp
      have hef : e.1 = f.1 := by
        apply Subtype.ext
        obtain ⟨a, ha⟩ := e.1.property
        obtain ⟨b, hb⟩ := f.1.property
        rw [← ha] at he
        rw [← hb] at hf
        rw [← ha, ← hb]
        exact (treeDirection_eq_of_mem h.1 he).trans (treeDirection_eq_of_mem h.1 hf).symm
      exact f.2 (hef ▸ e.2)
  · rintro ⟨hxS, hx⟩
    refine ⟨hxS, ?_⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    · right
      let d : range (openTreeDirection p) := ⟨openTreeDirection p x, mem_range_self x⟩
      by_cases hd : d ∈ J
      · exact mem_iUnion.mpr ⟨⟨d, hd⟩, mem_own_treeDirection hxp⟩
      · exact (hx (mem_iUnion.mpr ⟨⟨d, hd⟩, mem_own_treeDirection hxp⟩)).elim

private theorem isCompact_directionUnion [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) {S : Set X} (hS : IsCompact S) (p : X)
    (J : Set (range (openTreeDirection p))) : IsCompact (directionUnion S p J) := by
  rw [directionUnion_eq_sdiff h]
  apply hS.diff
  exact isOpen_iUnion fun d => isOpen_direction_mem d.1

private theorem segment_closed_directionUnion (h : TreeMetric X) {S : Set X} {p : X}
    (hS : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    (J : Set (range (openTreeDirection p))) :
    ∀ x ∈ directionUnion S p J, ∀ y ∈ directionUnion S p J,
      segment x y ⊆ directionUnion S p J := by
  have hroot {x z : X} (hx : x ∈ insert p (⋃ d : J, (d.1 : Set X)))
      (hz : z ∈ segment p x) : z ∈ insert p (⋃ d : J, (d.1 : Set X)) := by
    rcases mem_insert_iff.mp hx with hx | hx
    · subst x
      have hzz := RealTree.mem_segment_iff.mp hz
      exact mem_insert_iff.mpr (Or.inl (dist_eq_zero.mp (by
        linarith [dist_self p, dist_comm p z])))
    · obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
      obtain ⟨a, ha⟩ := d.1.property
      rw [← ha] at hxd
      have hz' := segment_subset_closedTreeDirection h.1 (mem_insert p _)
        (mem_insert_of_mem _ hxd) hz
      rcases mem_insert_iff.mp hz' with hz' | hz'
      · exact mem_insert_iff.mpr (Or.inl hz')
      · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨d, by rwa [← ha]⟩)
  intro x hx y hy z hz
  refine ⟨hS x hx.1 y hy.1 hz, ?_⟩
  rcases segment_subset_union_segments h.1 x y p hz with hleft | hright
  · exact hroot hx.2 (by rwa [RealTree.segment_comm])
  · exact hroot hy.2 hright

private theorem segment_closed_compl_direction (h : TreeMetric X) {S : Set X} {p a : X}
    (hS : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S) :
    ∀ x ∈ S \ treeDirection S p a, ∀ y ∈ S \ treeDirection S p a,
      segment x y ⊆ S \ treeDirection S p a := by
  let u : range (openTreeDirection p) := ⟨openTreeDirection p a, mem_range_self a⟩
  have heq : directionUnion S p ({u}ᶜ : Set (range (openTreeDirection p))) =
      S \ treeDirection S p a := by
    rw [directionUnion_eq_sdiff h]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, fun hdir => hx.2 (mem_iUnion.mpr ⟨⟨u, by simp⟩, hdir.2⟩)⟩
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro hz
      obtain ⟨d, hd⟩ := mem_iUnion.mp hz
      have he : d.1 = u := by simpa using d.2
      exact hx.2 ⟨hx.1, by rwa [he] at hd⟩
  rw [← heq]
  exact segment_closed_directionUnion h hS _

private theorem directionUnion_eq_singleton_union {S : Set X} {p : X} (hp : p ∈ S)
    (J : Set (range (openTreeDirection p))) :
    directionUnion S p J = {p} ∪ ⋃ d : J, S ∩ (d.1 : Set X) := by
  ext x
  constructor
  · rintro ⟨hxS, hx | hx⟩
    · exact Or.inl hx
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨d, hxS, hd⟩)
  · rintro (rfl | hx)
    · exact ⟨hp, Or.inl rfl⟩
    · obtain ⟨d, hxS, hd⟩ := mem_iUnion.mp hx
      exact ⟨hxS, Or.inr (mem_iUnion.mpr ⟨d, hd⟩)⟩

private theorem measure_directionUnion [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) {S : Set X} (hS : IsCompact S) {p : X}
    (hp : p ∈ S) (hnull : RealTree.lengthMeasure X ({p} : Set X) = 0)
    (J : Set (range (openTreeDirection p))) :
    RealTree.lengthMeasure X (directionUnion S p J) =
      ∑' d : J, RealTree.lengthMeasure X (S ∩ (d.1 : Set X)) := by
  let : Countable (range (openTreeDirection p)) :=
    (countable_range_treeDirection h.1 p).to_subtype
  have hdis : Pairwise (Function.onFun Disjoint fun d : J => S ∩ (d.1 : Set X)) := by
    intro d e hde
    apply Disjoint.mono inter_subset_right inter_subset_right
    obtain ⟨a, ha⟩ := d.1.property
    obtain ⟨b, hb⟩ := e.1.property
    rw [← ha, ← hb]
    apply treeDirection_disjoint_of_ne h.1
    intro hab
    apply hde
    apply Subtype.ext
    apply Subtype.ext
    exact ha.symm.trans (hab.trans hb)
  have hmeas (d : J) : MeasurableSet (S ∩ (d.1 : Set X)) :=
    hS.isClosed.measurableSet.inter (isOpen_direction_mem d.1).measurableSet
  have hroot : Disjoint ({p} : Set X) (⋃ d : J, S ∩ (d.1 : Set X)) := by
    apply disjoint_left.mpr
    intro x hxp hx
    obtain ⟨d, _, hd⟩ := mem_iUnion.mp hx
    rw [mem_singleton_iff.mp hxp] at hd
    obtain ⟨a, ha⟩ := d.1.property
    rw [← ha] at hd
    exact root_notMem_treeDirection p a hd
  rw [directionUnion_eq_singleton_union hp, measure_union hroot (MeasurableSet.iUnion hmeas),
    measure_iUnion hdis hmeas, hnull, zero_add]

private theorem restricted_direction_length_le [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} {L : ℝ} {p : X} (hp : p ∈ lengthCore S L)
    (d : range (openTreeDirection p)) :
    RealTree.lengthMeasure X (S ∩ (d : Set X)) ≤ ENNReal.ofReal (L - 2) := by
  by_cases hne : (S ∩ (d : Set X)).Nonempty
  · obtain ⟨y, hyS, hy⟩ := hne
    obtain ⟨b, hb⟩ := d.property
    rw [← hb] at hy
    have hdir : openTreeDirection p b = openTreeDirection p y :=
      treeDirection_eq_of_mem h.1 hy
    have heq : S ∩ (d : Set X) = treeDirection S p y := by
      rw [← hb, hdir]
      rfl
    rw [heq]
    exact hp.2 y hyS
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

private theorem exists_finset_sum_two_four {ι : Type*} (q : ι → ℝ≥0∞) (u : ι)
    (hqu : q u = 0) (hq : ∀ d, q d < ENNReal.ofReal 2) (hT : ENNReal.ofReal 4 < ∑' d, q d) :
    ∃ F : Finset ι, u ∉ F ∧ ENNReal.ofReal 2 ≤ ∑ d ∈ F, q d ∧
      ∑ d ∈ F, q d < ENNReal.ofReal 4 := by
  classical
  have hex : ∃ F : Finset ι, ENNReal.ofReal 2 ≤ ∑ d ∈ F, q d := by
    by_contra! hall
    have hle : (∑' d, q d) ≤ ENNReal.ofReal 2 := by
      rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le fun F => hall F |>.le
    exact (not_le_of_gt hT) (hle.trans (by norm_num))
  let P : ℕ → Prop := fun n => ∃ F : Finset ι, F.card = n ∧ ENNReal.ofReal 2 ≤ ∑ d ∈ F, q d
  have hP : ∃ n, P n := by
    obtain ⟨F, hF⟩ := hex
    exact ⟨F.card, F, rfl, hF⟩
  obtain ⟨F, hcard, hF2⟩ := Nat.find_spec hP
  have huF : u ∉ F := by
    intro hu
    have hsum : ENNReal.ofReal 2 ≤ ∑ d ∈ F.erase u, q d := by
      have heq := F.sum_erase_add (fun d => q d) hu
      rw [hqu, add_zero] at heq
      rw [heq]
      exact hF2
    have hle := Nat.find_min' hP ⟨F.erase u, rfl, hsum⟩
    rw [← hcard, Finset.card_erase_of_mem hu] at hle
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hF2
    simp at hF2
  obtain ⟨d, hd⟩ := hFne
  have herase : ∑ e ∈ F.erase d, q e < ENNReal.ofReal 2 := by
    by_contra! hge
    have hle := Nat.find_min' hP ⟨F.erase d, rfl, hge⟩
    rw [← hcard, Finset.card_erase_of_mem hd] at hle
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨d, hd⟩
    omega
  refine ⟨F, huF, hF2, ?_⟩
  calc
    ∑ e ∈ F, q e = (∑ e ∈ F.erase d, q e) + q d := (F.sum_erase_add _ hd).symm
    _ < ENNReal.ofReal 2 + ENNReal.ofReal 2 := ENNReal.add_lt_add herase (hq d)
    _ = ENNReal.ofReal 4 := by norm_num

/-- Construct the closed group of directions needed for the upper mass bound.
The selected directions may form an infinite family; including the base point
makes their union closed. -/
theorem exists_lengthCore_direction_grouping [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {L : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h8 : 8 < L)
    (hnull : ∀ x : X, RealTree.lengthMeasure X ({x} : Set X) = 0)
    {p a : X} (hp : p ∈ lengthCore S L) (_ha : a ∈ S) :
    ∃ G C : Set X, IsCompact G ∧ IsCompact C ∧ Disjoint G (treeDirection S p a) ∧
      IsCompact (G ∪ treeDirection S p a) ∧ G ∪ C = S ∧ G ∩ C ⊆ {p} ∧
      2 ≤ (RealTree.lengthMeasure X G).toReal ∧
      (RealTree.lengthMeasure X G).toReal ≤ L - 2 ∧
      (∀ x ∈ C, ∀ y ∈ C, segment x y ⊆ C) ∧
      (∀ x ∈ G ∪ treeDirection S p a, ∀ y ∈ G ∪ treeDirection S p a,
        segment x y ⊆ G ∪ treeDirection S p a) := by
  classical
  let μ := RealTree.lengthMeasure X
  let U := treeDirection S p a
  let D := S \ U
  let u : range (openTreeDirection p) := ⟨openTreeDirection p a, mem_range_self a⟩
  let w : range (openTreeDirection p) → ℝ≥0∞ := fun d => μ (S ∩ (d : Set X))
  let q : range (openTreeDirection p) → ℝ≥0∞ := fun d => if d = u then 0 else w d
  let J₀ : Set (range (openTreeDirection p)) := {d | d ≠ u}
  have direction_eq {d e : range (openTreeDirection p)} {x : X}
      (hxd : x ∈ (d : Set X)) (hxe : x ∈ (e : Set X)) : d = e := by
    apply Subtype.ext
    obtain ⟨b, hb⟩ := d.property
    obtain ⟨c, hc⟩ := e.property
    rw [← hb] at hxd
    rw [← hc] at hxe
    rw [← hb, ← hc]
    exact (treeDirection_eq_of_mem h.1 hxd).trans (treeDirection_eq_of_mem h.1 hxe).symm
  have hdis (J : Set (range (openTreeDirection p))) (hu : u ∉ J) :
      Disjoint (directionUnion S p J) U := by
    apply disjoint_left.mpr
    intro x hx hxU
    rcases hx.2 with rfl | hx
    · exact root_notMem_treeDirection _ a hxU.2
    · obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
      have hxu : x ∈ (u : Set X) := hxU.2
      exact hu (direction_eq hxd hxu ▸ d.2)
  have hGU (J : Set (range (openTreeDirection p))) (hu : u ∉ J) :
      directionUnion S p J ∪ U = directionUnion S p (insert u J) := by
    rw [directionUnion_eq_singleton_union hp.1, directionUnion_eq_singleton_union hp.1]
    ext x
    constructor
    · rintro (hx | hxU)
      · rcases hx with rfl | hx
        · exact Or.inl rfl
        · obtain ⟨d, hxS, hxd⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨⟨d.1, by simp [d.2]⟩, hxS, hxd⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨u, mem_insert _ _⟩, hxU⟩)
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · obtain ⟨d, hxS, hxd⟩ := mem_iUnion.mp hx
        rcases mem_insert_iff.mp d.2 with hd | hd
        · have hxu : x ∈ (u : Set X) := hd ▸ hxd
          exact Or.inr ⟨hxS, hxu⟩
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨d.1, hd⟩, hxS, hxd⟩))
  have hpartition (J : Set (range (openTreeDirection p))) :
      directionUnion S p J ∪ directionUnion S p Jᶜ = S ∧
        directionUnion S p J ∩ directionUnion S p Jᶜ ⊆ {p} := by
    rw [directionUnion_eq_singleton_union hp.1, directionUnion_eq_singleton_union hp.1]
    constructor
    · ext x
      constructor
      · rintro ((rfl | hx) | (rfl | hx))
        · exact hp.1
        · obtain ⟨d, hxS, _⟩ := mem_iUnion.mp hx
          exact hxS
        · exact hp.1
        · obtain ⟨d, hxS, _⟩ := mem_iUnion.mp hx
          exact hxS
      · intro hxS
        by_cases hxp : x = p
        · exact Or.inl (Or.inl hxp)
        · let d : range (openTreeDirection p) := ⟨openTreeDirection p x, mem_range_self x⟩
          by_cases hd : d ∈ J
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨d, hd⟩, hxS, mem_own_treeDirection hxp⟩))
          · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨d, hd⟩, hxS, mem_own_treeDirection hxp⟩))
    · rintro x ⟨(hx | hx), (hx' | hx')⟩
      · exact hx
      · exact hx
      · exact hx'
      · obtain ⟨d, _, hxd⟩ := mem_iUnion.mp hx
        obtain ⟨e, _, hxe⟩ := mem_iUnion.mp hx'
        exact (e.2 (direction_eq hxd hxe ▸ d.2)).elim
  have hO : directionUnion S p J₀ = D := by
    rw [directionUnion_eq_singleton_union hp.1]
    ext x
    constructor
    · rintro (rfl | hx)
      · exact ⟨hp.1, fun hx => root_notMem_treeDirection _ a hx.2⟩
      · obtain ⟨d, hxS, hxd⟩ := mem_iUnion.mp hx
        refine ⟨hxS, ?_⟩
        intro hxU
        exact d.2 (direction_eq hxd hxU.2)
    · rintro ⟨hxS, hxU⟩
      by_cases hxp : x = p
      · exact Or.inl hxp
      · right
        let d : range (openTreeDirection p) := ⟨openTreeDirection p x, mem_range_self x⟩
        have hd : d ∈ J₀ := by
          intro hdu
          apply hxU
          refine ⟨hxS, ?_⟩
          change x ∈ (u : Set X)
          have hxd : x ∈ (d : Set X) := mem_own_treeDirection hxp
          exact hdu ▸ hxd
        exact mem_iUnion.mpr ⟨⟨d, hd⟩, hxS, mem_own_treeDirection hxp⟩
  have hDcompact : IsCompact D := isCompact_compl_direction hS p a
  have hUfin : μ U ≠ ∞ := length_finite hL (direction_subset S p a)
  have hDfin : μ D ≠ ∞ := length_finite hL sdiff_subset
  have hlengthUD : (μ U).toReal + (μ D).toReal = L := by
    have hadd := toReal_add_of_disjoint μ hDcompact.isClosed.measurableSet
      (disjoint_sdiff_right : Disjoint U D) hUfin hDfin
    rw [union_compl_direction, hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hadd
    exact hadd.symm
  have hUlength : (μ U).toReal ≤ L - 2 := by
    have hle := hp.2 a _ha
    change μ U ≤ ENNReal.ofReal (L - 2) at hle
    have hreal := (ENNReal.toReal_le_toReal hUfin ENNReal.ofReal_ne_top).mpr hle
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2)] using hreal
  have hD2 : 2 ≤ (μ D).toReal := by linarith
  have hD2' : ENNReal.ofReal 2 ≤ μ D :=
    (ENNReal.ofReal_le_iff_le_toReal hDfin).mpr hD2
  have htotal : (∑' d, q d) = μ D := by
    have hm := measure_directionUnion h hS hp.1 (hnull p) J₀
    rw [hO] at hm
    calc
      (∑' d, q d) = ∑' d, J₀.indicator w d := by
        apply tsum_congr
        intro d
        by_cases hd : d = u
        · subst d
          simp [q, J₀]
        · simp [q, J₀, hd]
      _ = ∑' d : J₀, w d.1 := (tsum_subtype J₀ w).symm
      _ = μ D := hm.symm
  have make (J : Set (range (openTreeDirection p))) (hu : u ∉ J)
      (h2 : ENNReal.ofReal 2 ≤ μ (directionUnion S p J))
      (hupper : μ (directionUnion S p J) ≤ ENNReal.ofReal (L - 2)) :
      ∃ G C : Set X, IsCompact G ∧ IsCompact C ∧ Disjoint G U ∧
        IsCompact (G ∪ U) ∧ G ∪ C = S ∧ G ∩ C ⊆ {p} ∧
        2 ≤ (μ G).toReal ∧ (μ G).toReal ≤ L - 2 ∧
        (∀ x ∈ C, ∀ y ∈ C, segment x y ⊆ C) ∧
        (∀ x ∈ G ∪ U, ∀ y ∈ G ∪ U, segment x y ⊆ G ∪ U) := by
    let G := directionUnion S p J
    let C := directionUnion S p Jᶜ
    have hGfin : μ G ≠ ∞ := length_finite hL inter_subset_left
    have hreal2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hGfin).mpr h2
    have hrealupper := (ENNReal.toReal_le_toReal hGfin ENNReal.ofReal_ne_top).mpr hupper
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hreal2
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2)] at hrealupper
    refine ⟨G, C, isCompact_directionUnion h hS p J,
      isCompact_directionUnion h hS p Jᶜ, hdis J hu, ?_, (hpartition J).1,
      (hpartition J).2, hreal2, hrealupper, segment_closed_directionUnion h hSconv _, ?_⟩
    · rw [hGU J hu]
      exact isCompact_directionUnion h hS p (insert u J)
    · simp only [G, hGU J hu]
      exact segment_closed_directionUnion h hSconv _
  by_cases hlong : ∃ d, ENNReal.ofReal 2 ≤ q d
  · obtain ⟨d, hd⟩ := hlong
    have hdu : d ≠ u := by
      intro heq
      subst d
      simp [q] at hd
    have hmeasure : μ (directionUnion S p ({d} : Set _)) = w d := by
      simpa [w] using measure_directionUnion h hS hp.1 (hnull p) ({d} : Set _)
    apply make {d} (by simpa only [Set.mem_singleton_iff] using (Ne.symm hdu))
    · rw [hmeasure]
      simpa [q, hdu] using hd
    · rw [hmeasure]
      exact restricted_direction_length_le h hp d
  · push Not at hlong
    have hq : ∀ d, q d < ENNReal.ofReal 2 := fun d => hlong d
    by_cases hsmall : (∑' d, q d) ≤ ENNReal.ofReal 4
    · apply make J₀ (by simp [J₀])
      · rw [hO]
        exact hD2'
      · rw [hO, ← htotal]
        exact hsmall.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hlarge : ENNReal.ofReal 4 < ∑' d, q d := lt_of_not_ge hsmall
      obtain ⟨F, huF, hF2, hF4⟩ := exists_finset_sum_two_four q u (by simp [q]) hq hlarge
      let J : Set (range (openTreeDirection p)) := {d | d ∈ F}
      have huJ : u ∉ J := huF
      have hmeasure := measure_directionUnion h hS hp.1 (hnull p) J
      have hfinite : (∑' d : J, w d.1) = ∑ d ∈ F, w d := by
        rw [tsum_fintype]
        simpa [J] using F.sum_attach (fun d => w d)
      have hsumq : (∑ d ∈ F, q d) = ∑ d ∈ F, w d := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdu : d ≠ u := fun heq => huF (heq ▸ hd)
        simp [q, hdu]
      apply make J huJ
      · rw [hmeasure, hfinite, ← hsumq]
        exact hF2
      · rw [hmeasure, hfinite, ← hsumq]
        exact hF4.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The mass proof, given the closed group `G` of other directions.  The
complementary rooted subtree is `C`; intersections with it are contained in
the attachment singleton. -/
theorem direction_mass_bounds_of_grouping [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {S : Set X} (hS : IsCompact S) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {L δ : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (_hδ : 0 ≤ δ)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hnull : ∀ x : X, RealTree.lengthMeasure X ({x} : Set X) = 0)
    {p a : X} (hp : p ∈ lengthCore S L) (ha : a ∈ S)
    (G C : Set X) (_hG : IsCompact G) (hC : IsCompact C)
    (hdis : Disjoint G (treeDirection S p a)) (hGU : IsCompact (G ∪ treeDirection S p a))
    (hunion : G ∪ C = S) (hinter : G ∩ C ⊆ {p})
    (hG2 : 2 ≤ (RealTree.lengthMeasure X G).toReal)
    (hGL : (RealTree.lengthMeasure X G).toReal ≤ L - 2)
    (hCconv : ∀ x ∈ C, ∀ y ∈ C, segment x y ⊆ C)
    (hGUconv : ∀ x ∈ G ∪ treeDirection S p a, ∀ y ∈ G ∪ treeDirection S p a,
      segment x y ⊆ G ∪ treeDirection S p a) :
    (RealTree.lengthMeasure X (treeDirection S p a)).toReal - δ ≤
        (σ (treeDirection S p a)).toReal ∧
      (σ (treeDirection S p a)).toReal ≤
        (RealTree.lengthMeasure X (treeDirection S p a)).toReal + δ := by
  let μ := RealTree.lengthMeasure X
  let U := treeDirection S p a
  let D := S \ U
  have hUS : U ⊆ S := direction_subset S p a
  have hUmeas : MeasurableSet U := measurable_direction hS.isClosed p a
  have hUfin : μ U ≠ ∞ := length_finite hL hUS
  have hD : IsCompact D := isCompact_compl_direction hS p a
  have hDS : D ⊆ S := sdiff_subset
  have hDfin : μ D ≠ ∞ := length_finite hL hDS
  have hGfin : μ G ≠ ∞ := length_finite hL (hunion ▸ subset_union_left)
  have hCfin : μ C ≠ ∞ := length_finite hL (hunion ▸ subset_union_right)
  have hGCsubset : G ∩ C ⊆ S := (inter_subset_left).trans (hunion ▸ subset_union_left)
  have hGCfin : μ (G ∩ C) ≠ ∞ := length_finite hL hGCsubset
  have hGCnull : μ (G ∩ C) = 0 := measure_mono_null hinter (hnull p)
  have hlengthUD : (μ U).toReal + (μ D).toReal = L := by
    have hadd := toReal_add_of_disjoint μ hD.isClosed.measurableSet
      (disjoint_sdiff_right : Disjoint U D) hUfin hDfin
    rw [union_compl_direction, hL, ENNReal.toReal_ofReal (by linarith [hG2, hGL])] at hadd
    exact hadd.symm
  have hUlength : (μ U).toReal ≤ L - 2 := by
    have hle := hp.2 a ha
    change μ U ≤ ENNReal.ofReal (L - 2) at hle
    have hreal := (ENNReal.toReal_le_toReal hUfin ENNReal.ofReal_ne_top).mpr hle
    simpa only [ENNReal.toReal_ofReal (by linarith [hG2, hGL] : 0 ≤ L - 2)] using hreal
  have hD2 : 2 ≤ (μ D).toReal := by linarith
  have hDmass : (σ D).toReal ≤ (μ D).toReal :=
    hbound D hDS hD (segment_closed_compl_direction h hSconv) hD2
  have hmassUD : (σ U).toReal + (σ D).toReal = (σ S).toReal := by
    have hadd := toReal_add_of_disjoint σ hD.isClosed.measurableSet
      (disjoint_sdiff_right : Disjoint U D) (measure_ne_top σ U) (measure_ne_top σ D)
    rw [union_compl_direction] at hadd
    exact hadd.symm
  have lower : (μ U).toReal - δ ≤ (σ U).toReal := by linarith
  have hlengthGC : (μ G).toReal + (μ C).toReal = L := by
    have hadd := toReal_add_measure_add_inter μ hC.isClosed.measurableSet
      hGfin hCfin hGCfin (length_finite hL (hunion ▸ Subset.rfl))
    rw [hunion, hL, hGCnull, ENNReal.toReal_zero, add_zero,
      ENNReal.toReal_ofReal (by linarith [hG2, hGL])] at hadd
    exact hadd
  have hC2 : 2 ≤ (μ C).toReal := by linarith
  have hCS : C ⊆ S := hunion ▸ subset_union_right
  have hCmass : (σ C).toReal ≤ (μ C).toReal := hbound C hCS hC hCconv hC2
  have hmassGC : (σ S).toReal ≤ (σ G).toReal + (σ C).toReal := by
    have hadd := toReal_add_measure_add_inter σ hC.isClosed.measurableSet
      (measure_ne_top σ G) (measure_ne_top σ C) (measure_ne_top σ (G ∩ C))
      (measure_ne_top σ (G ∪ C))
    rw [hunion] at hadd
    have hnonneg : 0 ≤ (σ (G ∩ C)).toReal := ENNReal.toReal_nonneg
    linarith
  have hGmass : (μ G).toReal - δ ≤ (σ G).toReal := by linarith
  have hGUlength : (μ (G ∪ U)).toReal = (μ G).toReal + (μ U).toReal := by
    apply toReal_add_of_disjoint μ hUmeas hdis hGfin hUfin
  have hGU2 : 2 ≤ (μ (G ∪ U)).toReal := by
    rw [hGUlength]
    exact hG2.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hGUS : G ∪ U ⊆ S := union_subset (hunion ▸ subset_union_left) hUS
  have hGUmass : (σ (G ∪ U)).toReal ≤ (μ (G ∪ U)).toReal :=
    hbound (G ∪ U) hGUS hGU hGUconv hGU2
  have hmassGU : (σ (G ∪ U)).toReal = (σ G).toReal + (σ U).toReal := by
    apply toReal_add_of_disjoint σ hUmeas hdis (measure_ne_top σ G) (measure_ne_top σ U)
  refine ⟨lower, ?_⟩
  rw [hGUlength] at hGUmass
  rw [hmassGU] at hGUmass
  linarith

/-- Every open direction based at the length core has mass within `δ` of its
arc length, including a direction exterior to the core. -/
theorem lengthCore_direction_mass_bounds [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {S : Set X} (hS : IsCompact S) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {L δ : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h8 : 8 < L) (hδ : 0 ≤ δ)
    (hmass : L - δ ≤ (σ S).toReal) (hbound : CompactSubtreeMassBound S σ)
    (hnull : ∀ x : X, RealTree.lengthMeasure X ({x} : Set X) = 0)
    {p a : X} (hp : p ∈ lengthCore S L) (ha : a ∈ S) :
    (RealTree.lengthMeasure X (treeDirection S p a)).toReal - δ ≤
        (σ (treeDirection S p a)).toReal ∧
      (σ (treeDirection S p a)).toReal ≤
        (RealTree.lengthMeasure X (treeDirection S p a)).toReal + δ := by
  obtain ⟨G, C, hG, hC, hdis, hGU, hunion, hinter, hG2, hGL, hCconv, hGUconv⟩ :=
    exists_lengthCore_direction_grouping h hS hSconv hL h8 hnull hp ha
  exact direction_mass_bounds_of_grouping h σ hS hSconv hL hδ hmass hbound hnull hp ha
    G C hG hC hdis hGU hunion hinter hG2 hGL hCconv hGUconv

end CoreDirectionMass

end Burning

/-
The finite packing input and extremal marks for the explicit V3 argument.
-/
module

public import Burning.ManyExtremalMarks
public import Burning.Explicit.PackingThresholds
public import Burning.Explicit.Targets

@[expose] public section

namespace Burning.PackingExtremal

open Finset Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open scoped Classical

variable {X : Type*} [MetricSpace X]

/-- A finite 1-net of a `Many12` subtree, with the two V3 thresholds computed
from the packing-count function of this exact net. -/
structure Input (T : Set X) (k : ℕ) where
  net : Finset X
  net_subset : (net : Set X) ⊆ T
  net_covers : ∀ x ∈ T, ∃ y ∈ net, dist y x ≤ 1
  net_contains_leaves : leaves T ⊆ (net : Set X)
  thresholds : PackingThresholds.Input
  rank_eq : thresholds.k = k
  count_eq : ∀ j, thresholds.q j = packingCount net ((k : ℝ) - 1 / 2 - j)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Add the prescribed marks and every leaf to a finite 1-net, then run the
exact V3 packing-count thresholds on that finite set. -/
theorem exists_input (h : TreeMetric X) {T : Set X} {k : ℕ}
    (hT : Piece T k) (hmany : Many12 T k) : Nonempty (Input T k) := by
  classical
  obtain ⟨d, marks, hd, hkd, hm, hms, hmsep⟩ := hmany
  obtain ⟨n, x, rfl⟩ := exists_piece_span_succ hT
  let S := span x
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hSconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S :=
    fun _ ha _ hb => RealTree.segment_subset_span h.1 hseg x ha hb
  have hlen : RealTree.lengthMeasure X S ≤ ENNReal.ofReal ((k : ℝ)^2) := by
    change RealTree.lengthMeasure X (span x) ≤ _
    rw [length_span h]
    exact ENNReal.ofReal_le_ofReal (hT.2.2 _ x (RealTree.sample_mem_span x))
  obtain ⟨net, hnetS, hnet, _⟩ := exists_finset_subtree_net_card_le h
    (RealTree.isCompact_span h.1 hseg x) hT.1 hSconv (by norm_num : (0 : ℝ) < 1) hlen
  let D := (net ∪ marks) ∪ Finset.univ.image x
  have hDS : (D : Set X) ⊆ S := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact hnetS hy
      · exact hms hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact RealTree.sample_mem_span x i
  have hleaves : leaves S ⊆ (D : Set X) := by
    intro y hy
    obtain ⟨i, j, hyS⟩ := mem_iUnion₂.mp hy.1
    rcases hy.2 (x i) (RealTree.sample_mem_span x i) (x j) (RealTree.sample_mem_span x j) hyS with rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let q (j : ℕ) := packingCount D ((k : ℝ) - 1 / 2 - j)
  have hq : Monotone q := by
    intro i j hij
    exact packingCount_antitone D (sub_le_sub_left (by exact_mod_cast hij) _)
  obtain ⟨P, hP, hPq⟩ := exists_maximumPacking D ((k : ℝ) - 1 / 2 - d)
  have hms' : marks ⊆ D := fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  have hb : k - d ≤ q d := (Nat.sub_le_iff_le_add.mpr hm).trans
    ((hP.2.2 marks hms' hmsep).trans_eq hPq)
  let threshold : PackingThresholds.Input := ⟨q, k, d, hq, hd, hkd, hb⟩
  refine ⟨⟨D, hDS, ?_, hleaves, threshold, rfl, fun _ => rfl⟩⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hnet x hx
  exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hy), hxy⟩

namespace Input

variable {T : Set X} {k : ℕ} (I : Input T k)

/-- Original and relaxed packing radii from the two V3 thresholds. -/
noncomputable def relaxedRadius : ℝ :=
  (k : ℝ) - 1 / 2 - ((6000 * I.thresholds.H : ℕ) : ℝ)

/-- The two actual maximum packings with the prescribed hull and overlap
optimization criteria. -/
structure ExtremalPackings where
  old : Finset X
  recent : Finset X
  old_packing : IsMaximumPacking I.net old I.thresholds.RStar
  recent_packing : IsMaximumPacking I.net recent I.relaxedRadius
  old_card : old.card = I.thresholds.q I.thresholds.M
  recent_card : recent.card = I.thresholds.q (6000 * I.thresholds.H)
  old_hull : ∀ P, IsMaximumPacking I.net P I.thresholds.RStar →
    packingHullLength P ≤ packingHullLength old
  recent_hull : ∀ P, IsMaximumPacking I.net P I.relaxedRadius →
    packingHullLength P ≤ packingHullLength recent
  recent_overlap : ∀ P, IsMaximumPacking I.net P I.relaxedRadius →
    packingHullLength P = packingHullLength recent → packingOverlap P old ≤ packingOverlap recent old

private noncomputable def admissible (r : ℝ) : Finset (Finset X) := by
  classical
  exact I.net.powerset.filter fun P : Finset X =>
    (↑P : Set X).Pairwise fun x y => 2 * r < dist x y

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem admissible_nonempty (r : ℝ) : (I.admissible r).Nonempty := by
  classical
  exact ⟨∅, by simp [admissible]⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem mem_admissible {r : ℝ} {P : Finset X} : P ∈ I.admissible r ↔
    P ⊆ I.net ∧ (↑P : Set X).Pairwise fun x y => 2 * r < dist x y := by
  classical
  simp [admissible]

omit [CompactSpace X] in
/-- Choose maximum cardinality and hull length at both radii, then maximize
old-overlap for the relaxed packing among the remaining ties. -/
theorem exists_extremalPackings : Nonempty I.ExtremalPackings := by
  classical
  let r0 := I.thresholds.RStar
  let r1 := I.relaxedRadius
  let A := ↥(I.admissible r0)
  let B := ↥(I.admissible r1)
  let : Nonempty A := (I.admissible_nonempty r0).to_subtype
  let : Nonempty B := (I.admissible_nonempty r1).to_subtype
  obtain ⟨a, hac, hal⟩ := ThresholdMarkExchange.exists_cardinalityHullMaximal
    (fun p : A => p.val.card) (fun p => packingHullLength p.val)
  obtain ⟨b, ⟨hbc, hbl⟩, hbi⟩ := ThresholdMarkExchange.exists_cardinalityHullIntersectionMaximal
    (fun p : B => p.val.card) (fun p => packingHullLength p.val) (fun p => packingOverlap p.val a.val)
  have hap : IsMaximumPacking I.net a.val r0 := by
    have hh := I.mem_admissible.mp a.property
    exact ⟨hh.1, hh.2, fun P hP hs => hac ⟨P, I.mem_admissible.mpr ⟨hP, hs⟩⟩⟩
  have hbp : IsMaximumPacking I.net b.val r1 := by
    have hh := I.mem_admissible.mp b.property
    exact ⟨hh.1, hh.2, fun P hP hs => hbc ⟨P, I.mem_admissible.mpr ⟨hP, hs⟩⟩⟩
  have eq_count {r : ℝ} {P : Finset X} (hp : IsMaximumPacking I.net P r) :
      P.card = packingCount I.net r := by
    obtain ⟨Q, hq, hc⟩ := exists_maximumPacking I.net r
    exact (le_antisymm (hq.2.2 P hp.1 hp.2.1) (hp.2.2 Q hq.1 hq.2.1)).trans hc
  have hra : r0 = (k : ℝ) - 1 / 2 - I.thresholds.M := by
    have hh : (I.thresholds.k : ℝ) = k := by exact_mod_cast I.rank_eq
    change (I.thresholds.k : ℝ) - 1 / 2 - I.thresholds.M = _
    rw [hh]
  have hca : packingCount I.net r0 = I.thresholds.q I.thresholds.M := by
    rw [hra, ← I.count_eq]
  refine ⟨⟨a.val, b.val, hap, hbp, (eq_count hap).trans hca,
    (eq_count hbp).trans (I.count_eq _).symm, ?_, ?_, ?_⟩⟩
  · intro P hp
    exact hal ⟨P, I.mem_admissible.mpr ⟨hp.1, hp.2.1⟩⟩ ((eq_count hp).trans (eq_count hap).symm)
  · intro P hp
    exact hbl ⟨P, I.mem_admissible.mpr ⟨hp.1, hp.2.1⟩⟩ ((eq_count hp).trans (eq_count hbp).symm)
  · intro P hp he
    exact hbi ⟨P, I.mem_admissible.mpr ⟨hp.1, hp.2.1⟩⟩ ((eq_count hp).trans (eq_count hbp).symm) he

end Input

namespace Input.ExtremalPackings

variable {T : Set X} {k : ℕ} {I : Input T k}
variable (P : I.ExtremalPackings)

omit [CompactSpace X] in
/-- The old packing satisfies the one-mark replacement form of hull
maximality used by the terminal-site argument. -/
theorem old_hull_update_le (i : P.old) {y : X} (hy : y ∈ I.net)
    (hsep : ∀ j k : P.old, j ≠ k → 2 * I.thresholds.RStar < dist
      (Function.update (fun j : P.old => (j : X)) i y j)
      (Function.update (fun j : P.old => (j : X)) i y k)) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update (fun j : P.old => (j : X)) i y))).toReal ≤
      (RealTree.lengthMeasure X (indexedTreeSpan (fun j : P.old => (j : X)))).toReal :=
  packingHull_update_le I.thresholds.RStar_pos.le P.old_packing P.old_hull i hy hsep

omit [CompactSpace X] in
/-- The relaxed packing satisfies the same replacement form of hull
maximality whenever its radius is nonnegative. -/
theorem recent_hull_update_le (hpos : 0 ≤ I.relaxedRadius) (i : P.recent) {y : X} (hy : y ∈ I.net)
    (hsep : ∀ j k : P.recent, j ≠ k → 2 * I.relaxedRadius < dist
      (Function.update (fun j : P.recent => (j : X)) i y j)
      (Function.update (fun j : P.recent => (j : X)) i y k)) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update (fun j : P.recent => (j : X)) i y))).toReal ≤
      (RealTree.lengthMeasure X (indexedTreeSpan (fun j : P.recent => (j : X)))).toReal :=
  packingHull_update_le hpos P.recent_packing P.recent_hull i hy hsep

/-- Marks requiring an appended segment: new marks, together with old marks
which are not already leaves of the original tree. -/
noncomputable def appendSet : Finset P.recent := by
  classical
  exact Finset.univ.filter fun i => (i : X) ∉ P.old ∨ (i : X) ∉ leaves T

omit [CompactSpace X] in
/-- Every untouched mark is both an old packing mark and an original leaf. -/
theorem unappended_in_old_and_leaves {i : P.recent} (hi : i ∉ P.appendSet) :
    (i : X) ∈ P.old ∧ (i : X) ∈ leaves T := by
  classical
  have hh : ¬ ((i : X) ∉ P.old ∨ (i : X) ∉ leaves T) := fun h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact ⟨not_not.mp (not_or.mp hh).1, not_not.mp (not_or.mp hh).2⟩

end Input.ExtremalPackings
end Burning.PackingExtremal

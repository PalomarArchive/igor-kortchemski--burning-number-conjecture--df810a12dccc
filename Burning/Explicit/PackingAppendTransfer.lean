/-
The sharp V3 append budget for the two extremal packings.
-/
module

public import Burning.Explicit.PackingExtremal
public import Burning.Explicit.PackingBudget

@[expose] public section

namespace Burning.PackingAppendTransfer

open Finset Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open Burning.ThresholdMarkExchange
open RealTree (segment)
open scoped Classical

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : PackingExtremal.Input T k}

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem indexed_overlap_eq {ι : Type*} [Fintype ι] (mark : ι → X) (old : Finset X) :
    intersectionCard mark (fun i : ↥old ↦ (i : X)) =
      packingOverlap (Finset.univ.image mark) old := by
  have hr : Set.range mark = (Finset.univ.image mark : Finset X) := by ext x; simp
  have ho : Set.range (fun i : ↥old ↦ (i : X)) = (old : Set X) := by ext x; simp
  rw [intersectionCard, hr, ho, ← Finset.coe_inter, Set.ncard_coe_finset, packingOverlap]

/-- The relaxed packing's overlap tiebreak applies to an updated packing even
when that packing is still indexed by the original finite type. -/
private theorem recent_overlap_update_le (P : I.ExtremalPackings)
    (hpos : 0 ≤ I.relaxedRadius) (i : ↥P.recent) {y : X} (hy : y ∈ I.net)
    (hsep : Separated (2 * I.relaxedRadius)
      (Function.update (fun j : ↥P.recent ↦ (j : X)) i y))
    (hHull : hullLength (Function.update (fun j : ↥P.recent ↦ (j : X)) i y) =
      hullLength (fun j : ↥P.recent ↦ (j : X))) :
    intersectionCard (Function.update (fun j : ↥P.recent ↦ (j : X)) i y)
        (fun j : ↥P.old ↦ (j : X)) ≤
      intersectionCard (fun j : ↥P.recent ↦ (j : X)) (fun j : ↥P.old ↦ (j : X)) := by
  let mark := Function.update (fun j : ↥P.recent ↦ (j : X)) i y
  let S := Finset.univ.image mark
  have hinj : Function.Injective mark := by
    intro j l he
    by_contra hn
    have h := hsep j l hn
    change 2 * I.relaxedRadius < dist (mark j) (mark l) at h
    rw [he, dist_self] at h
    linarith
  have hcard : S.card = P.recent.card := by
    rw [show S = Finset.univ.image mark from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe]
  have hpack : IsMaximumPacking I.net S I.relaxedRadius := by
    refine ⟨?_, ?_, fun Q hQ hs ↦ (P.recent_packing.2.2 Q hQ hs).trans_eq hcard.symm⟩
    · intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      by_cases hj : j = i
      · subst j
        simpa [mark] using hy
      · simpa only [mark, Function.update_of_ne hj] using P.recent_packing.1 j.property
    · intro a ha b hb hab
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hb
      exact hsep j l (fun e ↦ hab (congrArg mark e))
  have hlen : packingHullLength S = packingHullLength P.recent := by
    change packingHullLength (Finset.univ.image mark) = _
    exact (packingHullLength_image mark).trans hHull
  have hId : Finset.univ.image (fun i : ↥P.recent ↦ (i : X)) = P.recent := by ext x; simp
  rw [indexed_overlap_eq, indexed_overlap_eq, hId]
  exact P.recent_overlap S hpack hlen

variable [CompactSpace X]

/-- The actual V3 append set satisfies the strict `3.1 * D₀` estimate.  Old
marks which are leaves of the old marked hull are original leaves, by old hull
maximality and the net's containment of every original leaf.  Consequently the
old internal marks in the combined budget charge every old non-leaf that needs
an appended segment. -/
theorem appendSet_card_lt_three_point_one_D0 (P : I.ExtremalPackings)
    (tree : TreeMetric X) (hT : Piece T k) :
    (P.appendSet.card : ℝ) < (31 / 10 : ℝ) * I.thresholds.D0 := by
  classical
  let s := I.thresholds
  let oldMark : ↥P.old → X := Subtype.val
  let mark : ↥P.recent → X := Subtype.val
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan oldMark
  let B := (μ T).toReal - (μ F).toReal
  let inner := s.RPrime
  have hRadius : I.relaxedRadius = inner := by
    rw [PackingExtremal.Input.relaxedRadius, show inner = s.RPrime from rfl,
      PackingThresholds.Input.RPrime, PackingThresholds.Input.R, I.rank_eq]
    norm_num
    rfl
  have hk : 0 < (s.k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 10 ^ 12) s.large_k)
  have hkLarge : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  have hTiny := s.H_le_k_real
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hInnerPos : 0 < inner := s.RPrime_pos
  have hInnerCap : inner ≤ s.RStar := by
    dsimp only [inner, PackingThresholds.Input.RPrime, PackingThresholds.Input.RStar]
    have hH : (0 : ℝ) ≤ s.H := Nat.cast_nonneg _
    linarith
  have hOldCard : 1 < Fintype.card ↥P.old := by
    have hq : (s.k : ℝ) - s.D0 ≤ P.old.card := by rw [P.old_card]; exact s.q_M_spec_real
    have hD := s.D0_le_k_real
    norm_num at hD
    have h2 : (2 : ℝ) ≤ P.old.card := by linarith
    rw [Fintype.card_coe]
    exact_mod_cast h2
  let : Nontrivial ↥P.old := ⟨Fintype.one_lt_card_iff.mp hOldCard⟩
  have hNewCard : 1 < Fintype.card ↥P.recent := by
    have hq : (s.k : ℝ) - s.H ≤ P.recent.card := by rw [P.recent_card]; exact s.q_H_spec_real
    norm_num at hTiny
    have h2 : (2 : ℝ) ≤ P.recent.card := by linarith
    rw [Fintype.card_coe]
    exact_mod_cast h2
  let : Nontrivial ↥P.recent := ⟨Fintype.one_lt_card_iff.mp hNewCard⟩
  obtain ⟨n, x, hx⟩ := exists_piece_span_succ hT
  have hTc : IsCompact T := hx.symm ▸ RealTree.isCompact_span tree.1
    (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) x
  have hTv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T := by
    rw [hx]
    exact fun _ ha _ hb ↦ RealTree.segment_subset_span tree.1
      (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) x ha hb
  have hOldIn (i : ↥P.old) : oldMark i ∈ T := I.net_subset (P.old_packing.1 i.property)
  have hNewIn (i : ↥P.recent) : mark i ∈ T := I.net_subset (P.recent_packing.1 i.property)
  have hF : F ⊆ T := by
    intro z hz
    obtain ⟨i, j, hz⟩ := (mem_indexedTreeSpan_iff oldMark z).mp hz
    exact hTv _ (hOldIn i) _ (hOldIn j) hz
  have hLen : μ T ≤ ENNReal.ofReal ((s.k : ℝ)^2) := by
    rw [show μ T = RealTree.lengthMeasure X (span x) from congrArg μ hx, length_span tree,
      I.rank_eq]
    exact ENNReal.ofReal_le_ofReal (hT.2.2 n x (fun i ↦ hx.symm ▸ RealTree.sample_mem_span x i))
  have hfin : μ T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLen
  have hTlen : (μ T).toReal ≤ (s.k : ℝ)^2 := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hLen
  have hOldSep : Separated (2 * s.RStar) oldMark := fun i j hne ↦
    P.old_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
  have hNewSep : Separated (2 * inner) mark := fun i j hne ↦ hRadius ▸
    P.recent_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
  obtain ⟨d⟩ := exists_cappedTerminalSites tree oldMark s.RStar_pos.le
  have hOldMax := d.privateTree_height_and_leaf_subset_of_maximal tree hTc hF
    I.net_contains_leaves s.RStar_pos.le hOldSep
    (fun i y hy hsep ↦ P.old_hull_update_le i hy hsep)
  have hHeight (j : ↥P.recent) (i : ↥P.old) (hj : mark j ∈ d.privateTree tree T i) :
      dist (mark j) (d.site i) ≤ d.stemLength i := by
    simpa only [dist_comm] using hOldMax.1 i (mark j) hj
  have hLeaf : leaves (indexedTreeSpan oldMark) ⊆ leaves T := hOldMax.2
  have hMax (j : ↥P.recent) (i : ↥P.old)
      (hs : Separated (2 * inner) (Function.update mark j (oldMark i))) :
      hullLength (Function.update mark j (oldMark i)) ≤ hullLength mark :=
    P.recent_hull_update_le (hRadius.symm ▸ hInnerPos.le) j (P.old_packing.1 i.property)
      (hRadius.symm ▸ hs)
  have hTie (j : ↥P.recent) (i : ↥P.old)
      (hs : Separated (2 * inner) (Function.update mark j (oldMark i)))
      (heq : hullLength (Function.update mark j (oldMark i)) = hullLength mark) :
      intersectionCard (Function.update mark j (oldMark i)) oldMark ≤ intersectionCard mark oldMark :=
    recent_overlap_update_le P (hRadius.symm ▸ hInnerPos.le) j (P.old_packing.1 i.property)
      (hRadius.symm ▸ hs) heq
  have hbudget : (μ T).toReal ≤ (Fintype.card ↥P.old : ℝ) * s.RStar + s.delta0 := by
    rw [Fintype.card_coe, P.old_card]
    change _ ≤ (s.q s.M : ℝ) * s.RStar + s.delta0
    dsimp only [PackingThresholds.Input.delta0]
    linarith
  let newMarks := (Finset.univ : Finset ↥P.recent).filter fun j ↦ mark j ∉ Set.range oldMark
  let oldInternal := (Finset.univ : Finset ↥P.old).filter fun i ↦
    oldMark i ∉ leaves (indexedTreeSpan oldMark)
  let Z := ∑ i, (s.RStar - d.stemLength i)
  have hCombined : (newMarks.card : ℝ) + (oldInternal.card : ℝ) ≤
      1 + (2 * s.delta0 + (101 / 100 : ℝ) * B + Z) / inner :=
    (PackingBudget.new_private_central_old_internal_budget_of_close_radii d tree hTc hF hfin
      hTv hOldSep hNewSep hNewIn hInnerPos s.RStar_pos s.RStar_RPrime_close hInnerCap
      hHeight hMax hTie hbudget).2.2.2.2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (d.stemLength_le i)
  have hZB : B + Z ≤ s.delta0 := by
    have hclose := (d.terminal_sites_length_budget tree hF hfin hOldSep hbudget).2.2.1
    change Z + B ≤ s.delta0 at hclose
    linarith
  have hsub : P.appendSet.image mark ⊆ newMarks.image mark ∪ oldInternal.image oldMark := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj' : mark j ∉ P.old ∨ mark j ∉ leaves T := by
      simpa only [PackingExtremal.Input.ExtremalPackings.appendSet, Finset.mem_filter,
        Finset.mem_univ, true_and] using hj
    by_cases hold : mark j ∈ P.old
    · have hnot := hj'.resolve_left (not_not.mpr hold)
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨⟨mark j, hold⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hleaf ↦ hnot (hLeaf hleaf)⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr ↦ hold (by
        obtain ⟨i, hi⟩ := hr
        exact hi ▸ i.property)⟩
  have hcard : P.appendSet.card ≤ newMarks.card + oldInternal.card := by
    calc
      P.appendSet.card = (P.appendSet.image mark).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (newMarks.image mark ∪ oldInternal.image oldMark).card := Finset.card_le_card hsub
      _ ≤ (newMarks.image mark).card + (oldInternal.image oldMark).card :=
        Finset.card_union_le _ _
      _ = newMarks.card + oldInternal.card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective]
  have hcount : (P.appendSet.card : ℝ) ≤
      1 + (2 * s.delta0 + (101 / 100 : ℝ) * B + Z) / inner := by
    calc
      (P.appendSet.card : ℝ) ≤ (newMarks.card : ℝ) + oldInternal.card := by exact_mod_cast hcard
      _ ≤ _ := hCombined
  exact PackingBudget.append_card_lt_three_point_one_D0 hk hZ hZB s.delta0_le_rounded
    (by simpa only [inner] using s.RPrime_gt) s.one_hundred_five_le_D0 hcount

/-- Appending at most the actual append-set cardinality, with source segment
length `12000 * H`, stays within the prescribed enlarged-tree slack. -/
theorem enlarged_length_le_of_appendSet (P : I.ExtremalPackings)
    (tree : TreeMetric X) (hT : Piece T k) {ell : ℝ}
    (hell : ell ≤ (k : ℝ)^2 + (P.appendSet.card : ℝ) * (12000 * I.thresholds.H)) :
    ell ≤ (k : ℝ)^2 + I.thresholds.slack := by
  have hk : (I.thresholds.k : ℝ) = k := by exact_mod_cast I.rank_eq
  rw [← hk] at hell ⊢
  exact I.thresholds.enlarged_length_bound hell (appendSet_card_lt_three_point_one_D0 P tree hT)

end Burning.PackingAppendTransfer

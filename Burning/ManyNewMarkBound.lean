module

public import Burning.ManyExtremalMarks
public import Burning.Geometry.ThresholdMarkBudget
public import Burning.Geometry.FewCertificate
public import Burning.Geometry.ManyCentralSeparation

public section

namespace Burning.ManyRankInput.ExtremalPackings

open Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking ThresholdMarkExchange
open RealTree (segment)
open scoped Classical

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : ManyRankInput T k} (P : I.ExtremalPackings)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem indexed_overlap_eq {ι : Type*} [Fintype ι] (mark : ι → X) (old : Finset X) :
    intersectionCard mark (fun i : ↥old ↦ (i : X)) = packingOverlap (Finset.univ.image mark) old := by
  have hr : Set.range mark = (Finset.univ.image mark : Finset X) := by ext x; simp
  have ho : Set.range (fun i : ↥old ↦ (i : X)) = (old : Set X) := by ext x; simp
  rw [intersectionCard, hr, ho, ← Finset.coe_inter, Set.ncard_coe_finset, packingOverlap]

/-- The finite overlap tiebreaker remains valid when an updated packing is
presented by its old indexing set. -/
theorem recent_overlap_update_le (hpos : 0 ≤ I.relaxedRadius) (i : ↥P.recent) {y : X} (hy : y ∈ I.net)
    (hsep : Separated (2 * I.relaxedRadius) (Function.update (fun j : ↥P.recent ↦ (j : X)) i y))
    (hHull : hullLength (Function.update (fun j : ↥P.recent ↦ (j : X)) i y) =
      hullLength (fun j : ↥P.recent ↦ (j : X))) :
    intersectionCard (Function.update (fun j : ↥P.recent ↦ (j : X)) i y) (fun j : ↥P.old ↦ (j : X)) ≤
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

/-- At the two actual packing thresholds, fewer than `10 * D₀` recent marks
are new. The proof uses the private-cell and central budgets with the exact
lexicographic optimizers defining these two finite sets. -/
theorem recent_sdiff_old_card_lt (tree : TreeMetric X) (hT : Piece T k) :
    (P.recent \ P.old).card < 10 * I.thresholds.D0 := by
  classical
  let s := I.thresholds
  let oldMark : ↥P.old → X := Subtype.val
  let mark : ↥P.recent → X := Subtype.val
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan oldMark
  let B := (μ T).toReal - (μ F).toReal
  let inner := s.deepestRadius
  have hRadius : I.relaxedRadius = inner := by
    rw [ManyRankInput.relaxedRadius, show inner = s.deepestRadius from rfl,
      SeparationThresholds.Input.deepestRadius, I.rank_eq]
    norm_num
    rfl
  have hkLarge : (10 ^ 30 : ℝ) ≤ s.k := by
    exact_mod_cast ((Nat.mul_le_mul_left (10 ^ 30) s.hd).trans s.hkd : 10 ^ 30 * 1 ≤ s.k)
  have hkR : 0 < (s.k : ℝ) := by linarith
  have hTiny := s.H_le_k_real
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hOldLarge : (9 / 10 : ℝ) * (s.k : ℝ) ≤ s.RStar := by
    unfold SeparationThresholds.Input.RStar
    norm_num at hTiny
    linarith
  have hInnerLarge : (9 / 10 : ℝ) * (s.k : ℝ) ≤ inner := by
    unfold inner SeparationThresholds.Input.deepestRadius
    norm_num at hTiny
    linarith
  have hInnerPos : 0 < inner := by linarith
  have hOldCap : s.RStar ≤ (s.k : ℝ) := by unfold SeparationThresholds.Input.RStar; linarith [Nat.cast_nonneg (α := ℝ) s.M]
  have hScale : 5 * s.RStar ≤ 6 * inner := by linarith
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
    rw [show μ T = RealTree.lengthMeasure X (span x) from congrArg μ hx, length_span tree, I.rank_eq]
    exact ENNReal.ofReal_le_ofReal (hT.2.2 n x (fun i ↦ hx.symm ▸ RealTree.sample_mem_span x i))
  have hfin : μ T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLen
  have hTlen : (μ T).toReal ≤ (s.k : ℝ)^2 := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hLen
  have hOldSep : Separated (2 * s.RStar) oldMark := fun i j hne ↦
    P.old_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
  have hNewSep : Separated (2 * inner) mark := fun i j hne ↦ hRadius ▸
    P.recent_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
  obtain ⟨d⟩ := exists_cappedTerminalSites tree oldMark s.RStar_pos.le
  have hHeight (j : ↥P.recent) (i : ↥P.old) (hj : mark j ∈ d.privateTree tree T i) :
      dist (mark j) (d.site i) ≤ d.stemLength i := by
    exact ThresholdMarkExchange.CappedTerminalSites.dist_site_le_stemLength_of_maximal d tree hTc hF
      I.net_contains_leaves s.RStar_pos.le hOldSep
      (fun i y hy hsep ↦ P.old_hull_update_le i hy hsep) i hj
  have hMax (j : ↥P.recent) (i : ↥P.old) (hs : Separated (2 * inner) (Function.update mark j (oldMark i))) :
      hullLength (Function.update mark j (oldMark i)) ≤ hullLength mark :=
    P.recent_hull_update_le (hRadius.symm ▸ hInnerPos.le) j (P.old_packing.1 i.property) (hRadius.symm ▸ hs)
  have hTie (j : ↥P.recent) (i : ↥P.old) (hs : Separated (2 * inner) (Function.update mark j (oldMark i)))
      (heq : hullLength (Function.update mark j (oldMark i)) = hullLength mark) :
      intersectionCard (Function.update mark j (oldMark i)) oldMark ≤ intersectionCard mark oldMark :=
    P.recent_overlap_update_le (hRadius.symm ▸ hInnerPos.le) j (P.old_packing.1 i.property) (hRadius.symm ▸ hs) heq
  have hbudget : (μ T).toReal ≤ (Fintype.card ↥P.old : ℝ) * s.RStar + s.delta0 := by
    rw [Fintype.card_coe, P.old_card, SeparationThresholds.Input.delta0]
    linarith
  have hB : B ≤ s.delta0 := by
    have hclose := (d.terminal_sites_length_budget tree hF hfin hOldSep hbudget).2.2.1
    have hZ : 0 ≤ ∑ i, (s.RStar - d.stemLength i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (d.stemLength_le i)
    change (∑ i, (s.RStar - d.stemLength i)) + B ≤ s.delta0 at hclose
    linarith
  let newMarks := (Finset.univ : Finset ↥P.recent).filter fun j ↦ mark j ∉ Set.range oldMark
  have hCount : (newMarks.card : ℝ) ≤ 3 * B / s.RStar + 1 + 2 * s.delta0 / inner :=
    (ThresholdMarkBudget.new_private_central_budget d tree hTc hF hfin hTv hOldSep hNewSep hNewIn
      hInnerPos s.RStar_pos hScale hHeight hMax hTie hbudget).2.2
  have hD0nonneg : 0 ≤ (s.D0 : ℝ) := Nat.cast_nonneg _
  have hD0pos : (1 : ℝ) ≤ s.D0 := by exact_mod_cast (s.hd.trans s.d_le_D0 : 1 ≤ s.D0)
  have hPrivate : 3 * B / s.RStar ≤ 4 * (s.D0 : ℝ) := by
    apply (div_le_iff₀ s.RStar_pos).mpr
    nlinarith [s.delta0_le_rounded, mul_le_mul_of_nonneg_left hOldLarge hD0nonneg,
      mul_nonneg hD0nonneg hkR.le]
  have hCentral : 2 * s.delta0 / inner ≤ 3 * (s.D0 : ℝ) := by
    apply (div_le_iff₀ hInnerPos).mpr
    nlinarith [s.delta0_le_rounded, mul_le_mul_of_nonneg_left hInnerLarge hD0nonneg,
      mul_nonneg hD0nonneg hkR.le]
  have hImage : newMarks.image mark = P.recent \ P.old := by
    have hr : Set.range oldMark = (P.old : Set X) := by ext z; simp [oldMark]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_sdiff.mpr ⟨i.property, fun ho ↦ (Finset.mem_filter.mp hi).2 (hr.symm ▸ ho)⟩
    · intro hz
      obtain ⟨hr', hn⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_image.mpr ⟨⟨z, hr'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ho ↦
        hn (show z ∈ (P.old : Set X) from hr ▸ ho)⟩, rfl⟩
  have hc : newMarks.card = (P.recent \ P.old).card := by
    rw [← hImage, Finset.card_image_of_injective _ Subtype.val_injective]
  have hfinal : (newMarks.card : ℝ) < 10 * (s.D0 : ℝ) := by linarith
  rw [← hc]
  exact_mod_cast hfinal

end Burning.ManyRankInput.ExtremalPackings

module

public import Burning.Geometry.CutSavings
public import Burning.Length

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The output of cutting near the heavy vertices in the few-leaf case.
Cut pieces fit in low-width balls, and the final pieces have shallow grafts. -/
structure FewCutPreparation (T : Set X) (k : ℕ) where
  cutCount : ℕ
  finalCount : ℕ
  pieces : (Fin cutCount ⊕ Fin finalCount) → Set X
  pieces_subset : ∀ i, pieces i ⊆ T
  compact : ∀ i, IsCompact (pieces i)
  nonempty : ∀ i, (pieces i).Nonempty
  segment_closed : ∀ i, ∀ a ∈ pieces i, ∀ b' ∈ pieces i, segment a b' ⊆ pieces i
  cover : (⋃ i, pieces i) = T
  finite_inter : ∀ i j, i ≠ j → (pieces i ∩ pieces j).Finite
  cutWidth : Fin cutCount → ℝ
  cutWidth_nonneg : ∀ i, 0 ≤ cutWidth i
  cut_pairwise_dist : ∀ i, ∀ x ∈ pieces (.inl i), ∀ y ∈ pieces (.inl i), dist x y ≤ cutWidth i
  cutWidth_lt : ∀ i, cutWidth i < 3 * (k : ℝ) / 4
  final_shallow : ∀ i, ∃ x ∈ pieces (.inr i), ∃ y ∈ pieces (.inr i),
    (∀ u ∈ pieces (.inr i), ∀ v ∈ pieces (.inr i), dist u v ≤ dist x y) ∧
    ∀ z ∈ pieces (.inr i), infDist z (segment x y) ≤ (k : ℝ) / 256
  zero_cuts : cutCount = 0 → finalCount = 1
  count_bound : 10^8 * (cutCount + finalCount) ≤ 3 * k
  budget : (∑ i, cutWidth i) +
    (∑ i, (RealTree.lengthMeasure X (pieces (.inr i))).toReal) +
    (if cutCount = 0 then 0 else (k : ℝ) * (cutCount + finalCount : ℕ) / 1024) ≤ (k : ℝ)^2

/-- §5.1 for a finite subtree satisfying the few-leaf hypothesis. When the trimmed
core has at most one point the largest ball alone gives the cover. -/
theorem covers_or_nonempty_fewCutPreparation (h : TreeMetric X) {T : Set X} {k : ℕ}
    (hk : 10^9 ≤ k) (hT : Piece T k) (hFew : Few T k) :
    Covers T k ∨ Nonempty (FewCutPreparation T k) := by
  classical
  obtain ⟨hne, ⟨n, x, hspan⟩, hL⟩ := hT
  let a := (k : ℝ) / 1024
  let b := 3 * a
  let S := core T a
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hTcomp : IsCompact T := hspan.symm ▸ RealTree.isCompact_span h.1
    (fun p q ↦ ((treeMetric_iff X).mp h p q).1) x
  have hTconv : ∀ u ∈ T, ∀ v ∈ T, segment u v ⊆ T := by
    rw [hspan]
    exact fun _ hu _ hv ↦ RealTree.segment_subset_span h.1
      (fun p q ↦ ((treeMetric_iff X).mp h p q).1) x hu hv
  have hSconv := core_segment_closed h.1 a hTconv
  have hScomp : IsCompact S := isCompact_core hTcomp a
  have hST : S ⊆ T := fun _ hx ↦ hx.1
  have hLT : RealTree.lengthMeasure X T ≤ ENNReal.ofReal ((k : ℝ)^2) :=
    (lengthLE_iff_lengthMeasure h hTcomp hne hTconv (by positivity)).mp hL
  have hLfin : RealTree.lengthMeasure X T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLT
  have hLreal : (RealTree.lengthMeasure X T).toReal ≤ (k : ℝ)^2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLT
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  by_cases hsmall : S.Subsingleton
  · exact Or.inl (covers_of_subsingleton_core h hTcomp hne hTconv (show 1 ≤ k by omega) hsmall)
  have hSnonempty : S.Nonempty := by
    by_contra hn
    exact hsmall (fun p hp _ _ ↦ (hn ⟨p,hp⟩).elim)
  right
  obtain ⟨L, hleaf, hq⟩ := hFew
  obtain ⟨H, hHcard, hH⟩ := exists_heavy_vertices_finset h hScomp hSnonempty hSconv x
    (fun p hp ↦ hspan ▸ hST hp) L hleaf hb
  by_cases hHne : H.Nonempty
  swap
  · have hno (u : X) (hu : u ∈ T) : ¬ HeavyAt S b u :=
      fun hh ↦ hHne ⟨u, (hH u).mpr hh⟩
    obtain ⟨p, hp, q, hqT, hdiam⟩ := exists_diameter_pair hTcomp hne
    have hshallow := dist_to_diameter_le_of_no_heavy_core h Subset.rfl hTconv ha.le hb.le hno hp hqT hdiam
    let P : FewCutPreparation T k :=
      { cutCount := 0
        finalCount := 1
        pieces := fun _ ↦ T
        pieces_subset := fun _ ↦ Subset.rfl
        compact := fun _ ↦ hTcomp
        nonempty := fun _ ↦ hne
        segment_closed := fun _ ↦ hTconv
        cover := by ext z; simp
        finite_inter := by intro i j hne'; exact (hne' (Subsingleton.elim i j)).elim
        cutWidth := Fin.elim0
        cutWidth_nonneg := fun i ↦ Fin.elim0 i
        cut_pairwise_dist := fun i ↦ Fin.elim0 i
        cutWidth_lt := fun i ↦ Fin.elim0 i
        final_shallow := fun _ ↦ ⟨p, hp, q, hqT, hdiam, fun z hz ↦ by
          have hh := hshallow z hz
          dsimp [a, b] at hh
          linarith⟩
        zero_cuts := fun _ ↦ rfl
        count_bound := by omega
        budget := by simpa using hLreal }
    exact ⟨P⟩
  obtain ⟨centres, hcH, hsep, hnet⟩ := exists_separated_net_finset H (r := 2 * b) (by positivity)
  have hcNe : centres.Nonempty := by
    obtain ⟨x, hx⟩ := hHne
    obtain ⟨y, hy, _⟩ := hnet x hx
    exact ⟨y, hy⟩
  let s := centres.card
  have hspos : 0 < s := Finset.card_pos.mpr hcNe
  let c (i : Fin s) := (centres.equivFin.symm i).val
  have hcMem (i : Fin s) : c i ∈ centres := (centres.equivFin.symm i).property
  have hcHeavy (i : Fin s) : HeavyAt S b (c i) := (hH _).mp (hcH (hcMem i))
  have hcS (i : Fin s) : c i ∈ S := (hcHeavy i).1
  have hcSep (i j : Fin s) (hij : i ≠ j) : 2 * b < dist (c i) (c j) :=
    hsep (hcMem i) (hcMem j)
      ((Subtype.val_injective.comp centres.equivFin.symm.injective).ne hij)
  have hcNet (p : X) (hp : HeavyAt S b p) : ∃ i : Fin s, dist p (c i) ≤ 2 * b := by
    obtain ⟨y, hy, hdy⟩ := hnet p ((hH p).mpr hp)
    exact ⟨centres.equivFin ⟨y, hy⟩, by simpa [c] using hdy⟩
  have hbranch : ∃ V : Finset X, ∀ p, BranchingAt T p → p ∈ V := by
    cases n with
    | zero =>
      obtain ⟨p, hp⟩ := hne
      rw [hspan, show span x = RealTree.span x from rfl, RealTree.span_fin_zero] at hp
      exact hp.elim
    | succ n =>
      obtain ⟨V, _, hV⟩ := span_branchingAt_finset h x
      exact ⟨V, fun p hp ↦ hV p (hspan ▸ hp)⟩
  obtain ⟨V, hV⟩ := hbranch
  obtain ⟨R, hR, hRv, _⟩ := exists_regular_cut_radius centres V (lo := 4 * b) (hi := 5 * b)
    (by linarith)
  have hR₃ : 3 * b < R := by linarith [hR.1]
  have hreg (p : X) (hp : BranchingAt S p) (i : Fin s) : R ≠ dist p (c i) := by
    obtain ⟨hp, u, hu, v, hv, w, hw, hrest⟩ := hp
    have hpT : BranchingAt T p := ⟨hST hp, u, hST hu, v, hST hv, w, hST hw, hrest⟩
    rw [dist_comm p (c i)]
    exact hRv (c i) (hcMem i) p (hV p hpT)
  let i₀ : Fin s := ⟨0, hspos⟩
  have ho : c i₀ ∈ cutRegion S c R := ⟨hcS i₀, mem_iUnion.mpr
    ⟨i₀, mem_closedBall_self (by linarith)⟩⟩
  obtain ⟨C, hC⟩ := nonempty_coreCutPartition h hScomp hSconv c hcS hb.le
    (show 2*b < R by linarith) hcSep hcNet ho L hleaf
  obtain ⟨P, hPsum⟩ := C.exists_restored h hTcomp hTconv ha.le hb hSnonempty hcHeavy
  obtain ⟨arms⟩ := C.exists_retainedBoundaryArms h hScomp.isClosed hSconv hcS hb hR₃
    hcSep hcNet hreg ho
  have hDiamCut (i : Fin s) :
      ∃ u ∈ P.pieces (.inl i), ∃ v ∈ P.pieces (.inl i), ∀ p ∈ P.pieces (.inl i),
        ∀ q ∈ P.pieces (.inl i), dist p q ≤ dist u v :=
    exists_diameter_pair (P.compact (.inl i)) (P.nonempty (.inl i))
  choose u hu v hv hdiam using hDiamCut
  have hG := restored_cut_savings_bound h hTconv hLfin hb hcHeavy C P arms u v hu hv
  let t := C.retained.card
  let lift : (Fin s ⊕ Fin t) → (Fin s ⊕ ↥C.retained) :=
    Sum.map id C.retained.equivFin.symm
  have hlift : Function.Surjective lift := by
    intro j
    rcases j with i | i
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (C.retained.equivFin i), by simp [lift]⟩
  have hinj : Function.Injective lift :=
    Sum.map_injective.mpr ⟨Function.injective_id, C.retained.equivFin.symm.injective⟩
  let pieces := fun i ↦ P.pieces (lift i)
  have hsCard : s ≤ L.card - 2 := (Finset.card_le_card hcH).trans hHcard
  have htotalCard : 10^8 * (s + t) ≤ 3 * k := by
    have ht := C.retained_card
    change t ≤ L.card + (C.regionComponents.card - 1) at ht
    simp only [Fintype.card_fin] at hC
    omega
  have hPfin (i : Fin s ⊕ ↥C.retained) : RealTree.lengthMeasure X (P.pieces i) ≠ ⊤ :=
    ne_top_of_le_ne_top hLfin (measure_mono (P.pieces_subset i))
  have hTotal : (∑ i : Fin s, (RealTree.lengthMeasure X (pieces (.inl i))).toReal) +
      (∑ j : Fin t, (RealTree.lengthMeasure X (pieces (.inr j))).toReal) ≤ (k : ℝ)^2 := by
    have hSum := congrArg ENNReal.toReal hPsum
    rw [ENNReal.toReal_sum (fun i _ ↦ hPfin i), Fintype.sum_sum_type] at hSum
    let f (i : ↥C.retained) := (RealTree.lengthMeasure X (P.pieces (.inr i))).toReal
    have hr : (∑ j : Fin t, f (C.retained.equivFin.symm j)) = ∑ i, f i :=
      Equiv.sum_comp C.retained.equivFin.symm f
    change (∑ i : Fin s, (RealTree.lengthMeasure X (P.pieces (.inl i))).toReal) +
      (∑ j : Fin t, f (C.retained.equivFin.symm j)) ≤ _
    rw [hr, ← hSum]
    exact hLreal
  have hG' : (k : ℝ) * (s + t : ℕ) / 1024 ≤
      (∑ i : Fin s, (RealTree.lengthMeasure X (pieces (.inl i))).toReal) -
        ∑ i, dist (u i) (v i) := by
    rw [Finset.sum_sub_distrib] at hG
    simp only [Fintype.card_fin] at hG
    change b * ((s + t : ℕ) : ℝ) / 3 ≤ _ at hG
    calc
      (k : ℝ) * (s + t : ℕ) / 1024 = b * ((s + t : ℕ) : ℝ) / 3 := by dsimp [b, a]; ring
      _ ≤ _ := hG
  let data : FewCutPreparation T k :=
    { cutCount := s
      finalCount := t
      pieces := pieces
      pieces_subset := fun i ↦ P.pieces_subset (lift i)
      compact := fun i ↦ P.compact (lift i)
      nonempty := fun i ↦ P.nonempty (lift i)
      segment_closed := fun i ↦ P.segment_closed (lift i)
      cover := by
        ext z
        constructor
        · intro hz
          obtain ⟨i, hi⟩ := mem_iUnion.mp hz
          exact P.pieces_subset _ hi
        · intro hz
          rw [← P.cover] at hz
          obtain ⟨i, hi⟩ := mem_iUnion.mp hz
          obtain ⟨j, rfl⟩ := hlift i
          exact mem_iUnion.mpr ⟨j, hi⟩
      finite_inter := fun i j hne ↦ P.finite_inter _ _ (hinj.ne hne)
      cutWidth := fun i ↦ dist (u i) (v i)
      cutWidth_nonneg := fun _ ↦ dist_nonneg
      cut_pairwise_dist := hdiam
      cutWidth_lt := fun i ↦ by
        have huc := mem_closedBall.mp (P.cut_radius i (hu i))
        have hvc := mem_closedBall.mp (P.cut_radius i (hv i))
        have hh := hR.2
        dsimp [b, a] at huc hvc hh
        linarith [dist_triangle_right (u i) (v i) (c i)]
      final_shallow := fun i ↦ by
        obtain ⟨x, hx, y, hy, hdiam, hnear⟩ := P.final_shallow (C.retained.equivFin.symm i)
        refine ⟨x, hx, y, hy, hdiam, fun z hz ↦ ?_⟩
        have hh := hnear z hz
        dsimp [b, a] at hh
        linarith
      zero_cuts := fun he ↦ ((ne_of_gt hspos) he).elim
      count_bound := htotalCard
      budget := by rw [ite_eq_right (ne_of_gt hspos)]; linarith }
  exact ⟨data⟩

end Burning

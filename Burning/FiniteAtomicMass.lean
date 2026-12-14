module

public import Burning.AtomicMassBase
public import Burning.CompactMassBound
public import Burning.FiniteMassLocal
public import Burning.FiniteMassSplits
public import Burning.MassSplitGeometry

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open OptimalSplit PriceCalculus CompactMassBound

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 1500000 in
/-- The finite atomic mass estimate. A balanced split halves the length
without increasing the leaf count. An unbalanced split applies the estimate
to three pairwise unions with fewer leaves. Above the split scale, the local
one- and two-radius replacements apply the estimate at lower radii. -/
theorem finiteAtomicEstimate (h : TreeMetric X) : FiniteAtomicEstimate (X := X) := by
  intro M n x ν finite atoms R hAtoms hSupp hR hRootLen hInt hPrice
  let μ := RealTree.lengthMeasure X
  let len (T : Set X) := (μ T).toReal
  let root := span x
  have μroot : μ root = ENNReal.ofReal (spanLength x) := length_span h x
  have len_span (y : Fin (n + 1) → X) : len (span y) = spanLength y := by
    change (μ (span y)).toReal = _
    rw [length_span h y]
    exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)
  have fmeasure {T : Set X} (hT : T ⊆ root) : μ T ≠ ⊤ :=
    ne_top_of_le_ne_top (μroot.symm ▸ ENNReal.ofReal_ne_top) (measure_mono hT)
  have lendec {U T : Set X} (hU : U ⊆ T) (hT : T ⊆ root) : len U ≤ len T :=
    ENNReal.toReal_mono (fmeasure hT) (measure_mono hU)
  have length_nonneg (T : Set X) : 0 ≤ len T := ENNReal.toReal_nonneg
  have hseg (u v : X) := ((treeMetric_iff X).mp h u v).1
  obtain ⟨η, hη, hspace⟩ := finite_atoms_positive_spacing atoms
  let good (T : Set X) :=
    ∀ q : ℝ, 0 < q → q ≤ R → 2 * q ≤ len T → (ν T).toReal * q^2 ≤ len T * primitive M q
  have recProof (j : ℕ) :
      ∀ d : ℕ, ∀ y : Fin (n + 1) → X, span y ⊆ root →
        (leaves (span y)).ncard = j → len (span y) < 2^d * η → good (span y) := by
    induction j using Nat.strong_induction_on with
    | h j ihJ =>
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihD =>
        intro y hT hCount hBudget
        let T := span y
        have hTf := fmeasure hT
        have hC : CompactSubtree T := ⟨RealTree.isCompact_span h.1 hseg y,
          fun a ha b hb => RealTree.segment_subset_span h.1 hseg y ha hb⟩
        have hTne : T.Nonempty := RealTree.span_nonempty y
        have hleafFin : (leaves T).Finite := by
          obtain ⟨A, hA, _⟩ := exists_exact_leaf_sample h.1 hC.compact hC.convex y rfl
          rw [← hA]
          exact A.finite_toSet
        have price (q : ℝ) (hqR : q ≤ R) :
            ∀ z ∈ T, ∀ s ∈ Ioo 0 q, (ν (Metric.closedBall z s)).toReal ≤ M s :=
          fun z hz s hs => hPrice z (hT hz) s ⟨hs.1, hs.2.trans_le hqR⟩
        have integ (q : ℝ) (hq : 0 ≤ q) (hqR : q ≤ R) :
            IntervalIntegrable M volume 0 q := hInt.mono_set (by
          rw [uIcc_of_le hq, uIcc_of_le hR.le]
          exact Icc_subset_Icc le_rfl hqR)
        by_cases hshort : len T < η
        · intro q hq hqR hqL
          exact mass_bound_of_short_subtree h hTne hC.convex ν atoms hSupp
            (length_nonneg T) (by exact le_of_eq (ENNReal.ofReal_toReal hTf).symm)
            hspace hshort M hq hqL (integ q hq.le hqR) (price q hqR)
        have hηT : η ≤ len T := le_of_not_gt hshort
        have hL : 0 < spanLength y := by rw [← len_span y]; exact hη.trans_le hηT
        obtain ⟨o, P, Q, hsplit, hopt, hQP, hQpos⟩ := exists_ordered_positive_optimal_split h y hL
        have hPT : P ⊆ T := OptimalSplit.left_subset hsplit
        have hQT : Q ⊆ T := OptimalSplit.right_subset hsplit
        have hPf := fmeasure (hPT.trans hT)
        have hQf := fmeasure (hQT.trans hT)
        have hPQreal : len Q ≤ len P := ENNReal.toReal_mono hPf hQP
        have hsum : len P + len Q = len T := by
          have hh := congrArg ENNReal.toReal (length_add_of_pointSplit h hsplit)
          rwa [ENNReal.toReal_add hPf hQf] at hh
        have recur_leaves {V : Set X} (hV : CompactSubtree V) (hne : V.Nonempty)
            (hVT : V ⊆ T) (hl : (leaves V).ncard < j) : good V := by
          obtain ⟨z, rfl⟩ := exists_span_eq_of_compact_convex_subset_span
            h hV.compact hne hV.convex y hVT
          exact ihJ _ hl d z (hVT.trans hT) rfl ((lendec hVT hT).trans_lt hBudget)
        have recur_halve {V : Set X} (hV : CompactSubtree V) (hne : V.Nonempty)
            (hVT : V ⊆ T) (hl : (leaves V).ncard ≤ j) (hlen : len V = len T / 2) : good V := by
          rcases lt_or_eq_of_le hl with hsmall | heq
          · exact recur_leaves hV hne hVT hsmall
          have hdnz : d ≠ 0 := by
            intro hd
            rw [hd, pow_zero, one_mul] at hBudget
            exact hshort hBudget
          obtain ⟨d', hd⟩ := Nat.exists_eq_succ_of_ne_zero hdnz
          have hBudget' : len V < 2^d' * η := by
            rw [hd, pow_succ] at hBudget
            linarith
          obtain ⟨z, rfl⟩ := exists_span_eq_of_compact_convex_subset_span
            h hV.compact hne hV.convex y hVT
          exact ihD d' (by omega) z (hVT.trans hT) heq hBudget'
        have low (q : ℝ) (hq : 0 < q) (hqR : q ≤ R) (hqP : 2 * q ≤ len P) :
            (ν T).toReal * q^2 ≤ len T * primitive M q := by
          by_cases hbal : μ Q = μ P
          · have hbalreal : len Q = len P := congrArg ENNReal.toReal hbal
            have hPne : P.Nonempty := ⟨o, cut_mem_left hsplit⟩
            have hQne : Q.Nonempty := ⟨o, cut_mem_right hsplit⟩
            have hPn := exists_noncut_of_length_pos h hsplit.swap hQpos
            have hQn := exists_noncut_of_length_pos h hsplit (hbal ▸ hQpos)
            have hPc := (hsplit.left_leaf_counts h.1 hPn hleafFin).1.trans_eq hCount
            have hQc := (hsplit.swap.left_leaf_counts h.1 hQn hleafFin).1.trans_eq hCount
            have hPlow := recur_halve hsplit.left_subtree hPne hPT hPc (by linarith) q hq hqR hqP
            have hQlow := recur_halve hsplit.right_subtree hQne hQT hQc (by linarith) q hq hqR
              (by linarith)
            change (ν (span y)).toReal * q^2 ≤ len (span y) * primitive M q
            rw [← hsplit.union_eq]
            exact mass_bound_of_two_pieces ν P Q
              (by rw [hsplit.union_eq]; exact hsum) hPlow hQlow
          · have hlt : μ Q < μ P := lt_of_le_of_ne hQP hbal
            obtain ⟨A, B, t, hABP, hA, hB⟩ := exists_threeSplit_for_finite_optimum h y hsplit hopt hlt
            have hAB := length_add_of_pointSplit h t.pointSplit_bc
            rw [hABP] at hAB
            have hApos : 0 < μ A := by
              by_contra! hzero
              rw [le_antisymm hzero bot_le, zero_add] at hAB
              exact (not_le_of_gt hlt) (hAB ▸ hB)
            have hBpos : 0 < μ B := by
              by_contra! hzero
              rw [le_antisymm hzero bot_le, add_zero] at hAB
              exact (not_le_of_gt hlt) (hAB ▸ hA)
            have hnQ := exists_noncut_of_length_pos h hsplit.swap hQpos
            have hnA := exists_noncut_of_length_pos h t.pointSplit_bc hApos
            have hnB := exists_noncut_of_length_pos h t.pointSplit_bc.swap hBpos
            obtain ⟨hnQA, hnQB, hnAB⟩ := pairwise_unions_leaf_count_lt h t hnQ hnA hnB hleafFin
            obtain ⟨hcQA, hcAB, hcQB⟩ := pairwise_union_compact h.1 t
            obtain ⟨hloQA, hloQB, hloAB⟩ := pairwise_union_length_lower h t hABP hA hB
            have hsubQA : Q ∪ A ⊆ T := by
              change Q ∪ A ⊆ span y
              rw [← t.cover]
              exact subset_union_left
            have hsubQB : Q ∪ B ⊆ T := by
              change Q ∪ B ⊆ span y
              rw [← t.cover]
              exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
            have hsubAB : A ∪ B ⊆ T := by
              change A ∪ B ⊆ span y
              rw [← t.cover, union_assoc]
              exact subset_union_right
            have hoQ := cut_mem_right hsplit
            have hoA := cut_mem_left t.pointSplit_bc
            have loQA := ENNReal.toReal_mono (fmeasure (hsubQA.trans hT)) hloQA
            have loQB := ENNReal.toReal_mono (fmeasure (hsubQB.trans hT)) hloQB
            have loAB := ENNReal.toReal_mono (fmeasure (hsubAB.trans hT)) hloAB
            have hhQA := recur_leaves hcQA ⟨o, Or.inl hoQ⟩ hsubQA (hnQA.trans_eq hCount)
              q hq hqR (hqP.trans loQA)
            have hhQB := recur_leaves hcQB ⟨o, Or.inl hoQ⟩ hsubQB (hnQB.trans_eq hCount)
              q hq hqR (hqP.trans loQB)
            have hhAB := recur_leaves hcAB ⟨o, Or.inl hoA⟩ hsubAB (hnAB.trans_eq hCount)
              q hq hqR (hqP.trans loAB)
            have finQA := fmeasure (hsubQA.trans hT)
            have finQB := fmeasure (hsubQB.trans hT)
            have finAB := fmeasure (hsubAB.trans hT)
            have H := congrArg ENNReal.toReal (sum_pairwise_union_length h t)
            rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨finQA, finAB⟩) finQB,
              ENNReal.toReal_add finQA finAB, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at H
            have hsum' : len (Q ∪ A) + len (Q ∪ B) + len (A ∪ B) = 2 * len T := by
              change len (Q ∪ A) + len (A ∪ B) + len (Q ∪ B) = 2 * len T at H
              linarith
            change (ν (span y)).toReal * q^2 ≤ len (span y) * primitive M q
            rw [← t.cover]
            exact mass_bound_of_three_piece_cover ν hsplit.right_subtree.compact.isClosed.measurableSet
              t.right.compact.isClosed.measurableSet
              (by rw [t.cover]; exact hsum') hhQA hhQB hhAB
        intro q hq hqR hqL
        by_cases hlow : 2 * q ≤ len P
        · exact low q hq hqR hlow
        · have hsmall : len P < 2 * q := lt_of_not_ge hlow
          have hμP : μ P = ENNReal.ofReal (len P) := (ENNReal.ofReal_toReal hPf).symm
          have hμQ : μ Q ≤ ENNReal.ofReal (len P) := hQP.trans_eq hμP
          have hcase := finite_span_mass_bound_of_small_split h y ν M hsplit.union_eq.symm
            hsplit.left_subtree.convex hsplit.right_subtree.convex (length_nonneg P) hq
            (by simpa only [len_span y] using hqL) hsmall hμP.le hμQ (integ q hq.le hqR) (price q hqR)
            (fun s hs hsP => by
              have hh := low s hs (by linarith) (by linarith)
              simpa only [T, len_span y] using hh)
          simpa only [T, len_span y] using hcase
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (len root / η) (show (1 : ℝ) < 2 by norm_num)
  have hBudget : len root < 2^d * η := (div_lt_iff₀ hη).mp hd
  have hh := recProof (leaves root).ncard d x Subset.rfl rfl hBudget R hR le_rfl
    (by simpa only [len_span x] using hRootLen)
  have hνroot : ν root = ν univ := measure_eq_measure_of_null_sdiff (subset_univ _)
    (measure_mono_null (fun z hz hza => hz.2 (hAtoms hza)) hSupp)
  simpa only [(show ν (span x) = ν univ from hνroot), len_span x] using hh

end Burning

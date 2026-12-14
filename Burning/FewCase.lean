module

public import Burning.FewSweepFamily
public import Burning.Geometry.FewAssembly
public import Burning.Geometry.FewDiameterBudget

public section

namespace Burning

open Set Metric MeasureTheory SweepLabels SweepOverlap

/-- Proposition 1.5, the finite-subtree cover in the few-leaf case. -/
theorem few_case.{u} : FewCase.{u} := by
  intro k hk X _ _ h T hT hFew
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  rcases covers_or_nonempty_fewCutPreparation h hk hT hFew with hdone | hprep
  · exact hdone
  obtain ⟨P⟩ := hprep
  obtain ⟨n, sample, hs⟩ := exists_piece_span_succ hT
  let S (i : Fin P.finalCount) := P.pieces (.inr i)
  let D (i : Fin P.finalCount) : FewFinalDiameter (S i) k :=
    Classical.choice (P.exists_finalDiameter h sample hs.le i)
  let N := P.cutCount + P.finalCount
  have hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ) := by
    have hc : (10^8 : ℝ) * N ≤ 3 * (k : ℝ) := by exact_mod_cast P.count_bound
    norm_num at hc ⊢
    linarith
  have hcard : Fintype.card (Fin P.finalCount) ≤ N := by simp [N]
  obtain ⟨F⟩ := exists_few_sweep_family h hk hN hcard sample S
    (fun i ↦ (P.pieces_subset (.inr i)).trans hs.le) D (P.sum_final_diameters_le D)
  let idx (i : Fin P.finalCount) : (Finset.univ : Finset (Fin P.finalCount)) := ⟨i, Finset.mem_univ _⟩
  let sweep (i : Fin P.finalCount) := F.sweep (idx i)
  have hused (i : Fin P.finalCount) : (sweep i).used ⊆ highLabels k ∪ lowLabels k :=
    (F.used_subset (idx i)).trans (Finset.union_subset_union F.high_subset F.low_subset)
  have hdis : Pairwise fun i j ↦ Disjoint (sweep i).used (sweep j).used :=
    fun _ _ hne ↦ F.disjoint (fun he ↦ hne (congrArg Subtype.val he))
  have hlow : ((Finset.univ.biUnion fun i ↦ (sweep i).used) ∩ lowLabels k).card ≤ 10 * N := by
    have hsub : ((Finset.univ.biUnion fun i ↦ (sweep i).used) ∩ lowLabels k) ⊆ F.low := by
      intro j hj
      obtain ⟨hju, hjl⟩ := Finset.mem_inter.mp hj
      obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hju
      rcases Finset.mem_union.mp (F.used_subset (idx i) hji) with hjh | hlow
      · have hb := (mem_highLabels.mp (F.high_subset hjh)).1
        have hwidth : k ≤ 2 * j + 1 := by omega
        have hwidth' : (k : ℝ) ≤ oddWidth j := by rw [oddWidth]; exact_mod_cast hwidth
        have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        linarith [(mem_lowLabels.mp hjl).2.2]
      · exact hlow
    have hb := F.low_budget
    rw [Finset.card_univ, Fintype.card_fin] at hb
    exact (Finset.card_le_card hsub).trans (hb.trans (Nat.mul_le_mul_left 10 (Nat.le_add_left _ _)))
  exact P.covers_of_final_sweeps h hk hT.1 sweep hused hdis hlow

end Burning

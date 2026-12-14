module

public import Burning.RigidityStar

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The complement of a nonempty compact subtree is a countable union of disjoint
open directions, each rooted at the projection of any of its points. -/
theorem exists_subtree_complement_directions (h : TreeMetric X) {S : Set X}
    (hS : CompactSubtree S) (hne : S.Nonempty) :
    ∃ G : Set (Set X), G.Countable ∧ G.Pairwise Disjoint ∧ ⋃₀ G = Sᶜ ∧
      ∀ D ∈ G, ∃ p a : X, p ∈ S ∧ a ≠ p ∧ D = openTreeDirection p a := by
  let E : Set X := Sᶜ
  let p (x : E) := treeProjection h hS.compact hne hS.convex x
  let D (x : E) := openTreeDirection (p x) x
  have hp (x : E) : p x ∈ S := treeProjection_mem h hS.compact hne hS.convex x
  have hne' (x : E) : (x : X) ≠ p x := fun e => x.property (e.symm ▸ hp x)
  have hmem (x : E) : (x : X) ∈ D x := mem_own_treeDirection (hne' x)
  have hsub (x : E) : D x ⊆ Sᶜ := by
    intro q hq hqS
    change 0 < gromovProduct (p x) x q at hq
    have he := dist_eq_dist_treeProjection_add_dist h hS.compact hne hS.convex (z := x) hqS
    change dist (x : X) q = dist (x : X) (p x) + dist (p x) q at he
    rw [gromovProduct_eq, dist_comm (p x) (x : X), he] at hq
    linarith
  have hproj (x : E) {z : X} (hz : z ∈ D x) :
      p x ∈ S ∧ ∀ q ∈ S, dist z q = dist z (p x) + dist (p x) q := by
    refine ⟨hp x, fun q hq => ?_⟩
    have he : openTreeDirection (p x) z = D x := (treeDirection_eq_of_mem h.1 hz).symm
    have hzq : gromovProduct (p x) z q = 0 := by
      refine le_antisymm (not_lt.mp fun hpos => hsub x ?_ hq) (gromovProduct_nonneg _ _ _)
      rw [← he]
      exact hpos
    rw [gromovProduct_eq, dist_comm (p x) z] at hzq
    linarith
  let G := range D
  have hdis : G.Pairwise Disjoint := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    refine Set.disjoint_left.mpr fun z hx hy => hxy ?_
    have he : p x = p y := (exists_unique_gate h hS.compact hne hS.convex z).unique
      (hproj x hx) (hproj y hy)
    calc
      D x = openTreeDirection (p x) z := treeDirection_eq_of_mem h.1 hx
      _ = openTreeDirection (p y) z := by rw [he]
      _ = D y := (treeDirection_eq_of_mem h.1 hy).symm
  have hcount : G.Countable := by
    have hdis' : G.PairwiseDisjoint id := hdis
    exact hdis'.countable_of_isOpen (by rintro _ ⟨x, rfl⟩; exact isOpen_treeDirection _ _)
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, hmem x⟩)
  refine ⟨G, hcount, hdis, Subset.antisymm ?_ ?_, ?_⟩
  · intro z hz
    obtain ⟨_, ⟨x, rfl⟩, hzx⟩ := mem_sUnion.mp hz
    exact hsub x hzx
  · intro z hz
    let x : E := ⟨z, hz⟩
    exact mem_sUnion.mpr ⟨D x, mem_range_self x, hmem x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨p x, x, hp x, hne' x, rfl⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- A mass dominated by skeletal length on compact subtrees is tight on
each compact subtree if its total mass equals the total finite length. -/
theorem tight_compactSubtree_of_mass_le (h : TreeMetric X) (σ : Measure X)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (htotal : σ univ = RealTree.lengthMeasure X univ)
    (hbound : ∀ S : Set X, CompactSubtree S → σ S ≤ RealTree.lengthMeasure X S)
    {S : Set X} (hS : CompactSubtree S) : σ S = RealTree.lengthMeasure X S := by
  by_cases hne : S.Nonempty
  · let μ := RealTree.lengthMeasure X
    obtain ⟨G, hcount, hdis, hunion, hpiece⟩ := exists_subtree_complement_directions h hS hne
    have hmeas : ∀ D ∈ G, MeasurableSet D := by
      intro D hD
      obtain ⟨p, a, _, _, rfl⟩ := hpiece D hD
      exact (isOpen_treeDirection p a).measurableSet
    have hpiece_le (D : Set X) (hD : D ∈ G) : σ D ≤ μ D := by
      obtain ⟨p, a, _, ha, rfl⟩ := hpiece D hD
      calc
        σ (openTreeDirection p a) ≤ σ (closedTreeBranch p a) := measure_mono (subset_insert _ _)
        _ ≤ μ (closedTreeBranch p a) := hbound _ (compactSubtree_closedTreeBranch h p a)
        _ = μ (openTreeDirection p a) := measure_closedTreeBranch_eq μ (skeletal_length_singleton h p)
    have hcomp : σ Sᶜ ≤ μ Sᶜ := by
      rw [← hunion, measure_sUnion hcount hdis hmeas, measure_sUnion hcount hdis hmeas]
      exact ENNReal.tsum_le_tsum fun D => hpiece_le D D.property
    have hσ := measure_add_measure_compl (μ := σ) hS.compact.isClosed.measurableSet
    have hμ := measure_add_measure_compl (μ := μ) hS.compact.isClosed.measurableSet
    have hσc : σ Sᶜ ≠ ∞ := ((measure_mono (subset_univ _)).trans_lt (htotal ▸ hfin.lt_top)).ne
    apply le_antisymm (hbound S hS)
    by_contra! hlt
    have hbad := ENNReal.add_lt_add_of_lt_of_le hσc hlt hcomp
    rw [hσ, hμ, htotal] at hbad
    exact (lt_irrefl _ hbad)
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]

end Burning

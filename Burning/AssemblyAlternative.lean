module

public import Burning.AssemblyPacking
public import Burning.CoreLeafBound
public import Burning.NormalizedDecomposition
public import Burning.AlternativeReduction
public import Burning.RigidityMass
import Mathlib.Algebra.BigOperators.Fin

public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem PointAssembly.eq_iUnion_get {parts : List (Set X)} {S : Set X}
    (h : PointAssembly parts S) : S = ⋃ i : Fin parts.length, parts.get i := by
  have hcov (x : X) (hx : x ∈ S) : ∃ P ∈ parts, x ∈ P := by
    induction h with
    | singleton _ => exact ⟨_, by simp, hx⟩
    | adjoin p ha hp ih =>
      rcases hx with hx | hx
      · exact ⟨_, by simp, hx⟩
      · obtain ⟨P, hm, hx⟩ := ih hx
        exact ⟨P, List.mem_cons_of_mem _ hm, hx⟩
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => h.subset_of_mem _ (List.get_mem _ _))
  obtain ⟨P, hm, hx⟩ := hcov x hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  exact mem_iUnion.mpr ⟨i, hx⟩

theorem PointAssembly.nodup_of_pos_skeletal_length (h : TreeMetric X)
    {parts : List (Set X)} {S : Set X} (ha : PointAssembly parts S)
    (hpos : ∀ P ∈ parts, RealTree.lengthMeasure X P ≠ 0) : parts.Nodup := by
  induction ha with
  | singleton _ => simp
  | @adjoin parts P Q a hasm hi ih =>
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (fun R hR => hpos R (List.mem_cons_of_mem _ hR))⟩
    have he : P = {a} := (inter_eq_left.mpr (hasm.subset_of_mem P hm)).symm.trans hi
    exact hpos P (by simp) (he ▸ skeletal_length_singleton h a)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The diameter of a nonempty compact subset is attained. -/
private theorem exists_pair_dist_eq_diam {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, dist x y = diam S := by
  obtain ⟨⟨x, y⟩, hxy, hm⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨x, hxy.1, y, hxy.2, le_antisymm (dist_le_diam_of_mem hS.isBounded hxy.1 hxy.2) ?_⟩
  exact diam_le_of_forall_dist_le dist_nonneg fun u hu v hv => isMaxOn_iff.mp hm (u, v) ⟨hu, hv⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Compact nonempty piece diameters scale by the same factor as distances. -/
theorem diam_scaled_compact {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    (a : ℝ) (ha : 0 < a) :
    @diam X (scaledMetric a ha).toPseudoMetricSpace S = a * diam S := by
  let d := @diam X (scaledMetric a ha).toPseudoMetricSpace S
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    @exists_pair_dist_eq_diam X (scaledMetric a ha) S hS hne
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_dist_eq_diam hS hne
  have hxy' := @dist_le_diam_of_mem X S x y (scaledMetric a ha).toPseudoMetricSpace
    (@IsCompact.isBounded X (scaledMetric a ha).toPseudoMetricSpace S hS) hx hy
  change @dist X (scaledMetric a ha).toDist x y ≤ d at hxy'
  rw [dist_scaled, hxy] at hxy'
  change d = a * diam S
  refine le_antisymm ?_ hxy'
  change @dist X (scaledMetric a ha).toDist p q = d at hpq
  rw [← hpq, dist_scaled]
  exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hS.isBounded hp hq) ha.le

/-- The leaf bound for original distances, in terms of normalized diameter deficits. -/
theorem assembly_core_bound (h : TreeMetric X) {S : Set X} {parts : List (Set X)}
    (hasm : PointAssembly parts S)
    (hp : ∀ P ∈ parts, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P)
    (hfinite : RealTree.lengthMeasure X S ≠ ∞) {k : ℕ} (hk : 0 < (k : ℝ)) :
    ∃ t : Finset X, (↑t : Set X) = leaves (core S ((k : ℝ) / 1024)) ∧
      (t.card : ℝ) ≤ 2 * parts.length + 1024 *
        ∑ i : Fin parts.length, (normalizedLength (parts.get i) k - diam (parts.get i) / k) := by
  let P (i : Fin parts.length) := parts.get i
  have hP (i : Fin parts.length) : P i ∈ parts := List.get_mem _ _
  let μ := RealTree.lengthMeasure X
  let d (i : Fin parts.length) := normalizedLength (P i) k - diam (P i) / k
  choose a ha b hb hdiam using fun i => exists_pair_dist_eq_diam (hp (P i) (hP i)).1
    (hasm.nonempty_of_mem _ (hP i))
  have hsub (i : Fin parts.length) : segment (a i) (b i) ⊆ P i :=
    (hp (P i) (hP i)).2 _ (ha i) _ (hb i)
  have hPfin (i : Fin parts.length) : μ (P i) ≠ ∞ :=
    ((measure_mono (hasm.subset_of_mem _ (hP i))).trans_lt hfinite.lt_top).ne
  have hlen (i : Fin parts.length) : μ (segment (a i) (b i)) = ENNReal.ofReal (diam (P i)) :=
    (RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h (a i) (b i)).1).trans
      (congrArg ENNReal.ofReal (hdiam i))
  have hd0 (i : Fin parts.length) : 0 ≤ d i := by
    have hb := ENNReal.toReal_mono (hPfin i) (measure_mono (μ := μ) (hsub i))
    rw [hlen i, ENNReal.toReal_ofReal (diam_nonneg (s := P i))] at hb
    unfold d normalizedLength
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hb hk.le)
  have hdiff (i : Fin parts.length) :
      μ (P i \ segment (a i) (b i)) = ENNReal.ofReal ((k : ℝ) * d i) := by
    have hfin : μ (P i \ segment (a i) (b i)) ≠ ∞ :=
      ((measure_mono sdiff_subset).trans_lt (hPfin i).lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin,
      measure_sdiff (hsub i) (RealTree.measurableSet_segment ..).nullMeasurableSet
        (by rw [hlen i]; exact ENNReal.ofReal_ne_top),
      ENNReal.toReal_sub_of_le (measure_mono (hsub i)) (hPfin i), hlen i,
      ENNReal.toReal_ofReal (diam_nonneg (s := P i))]
    congr 1
    unfold d normalizedLength
    change (μ (P i)).toReal - diam (P i) = (k : ℝ) * ((μ (P i)).toReal / k - diam (P i) / k)
    field_simp [hk.ne']
  let E := (k : ℝ) * ∑ i : Fin parts.length, d i
  have hE : 0 ≤ E := mul_nonneg hk.le (Finset.sum_nonneg fun i _ => hd0 i)
  have hbound : μ (S \ ⋃ i, segment (a i) (b i)) ≤ ENNReal.ofReal E := by
    calc
      _ ≤ ∑ i, μ (P i \ segment (a i) (b i)) :=
        measure_sdiff_segments_le S P a b hasm.eq_iUnion_get.subset
      _ = ENNReal.ofReal E := by
        simp_rw [hdiff]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hk.le (hd0 i))]
        change ENNReal.ofReal (∑ i, (k : ℝ) * d i) = ENNReal.ofReal ((k : ℝ) * ∑ i, d i)
        rw [Finset.mul_sum]
  obtain ⟨hSc, hSconv⟩ := hasm.compact_segment_closed h.1 hp
  obtain ⟨t, ht, hcard⟩ := finite_core_leaves_of_excess_length h hSc hSconv
    (by positivity : 0 < (k : ℝ) / 1024) hE a b hbound
  refine ⟨t, ht, ?_⟩
  have hRatio : E / ((k : ℝ) / 1024) = 1024 * ∑ i : Fin parts.length, d i := by
    dsimp [E]
    field_simp [hk.ne']
  rw [hRatio, Fintype.card_fin] at hcard
  exact hcard

/-- The packing assembly with marks indexed by list position. -/
theorem exists_separated_along_assembly_indexed (h : TreeMetric X)
    {parts : List (Set X)} {S : Set X} (hasm : PointAssembly parts S)
    (hp : ∀ P ∈ parts, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P)
    (hpos : ∀ P ∈ parts, RealTree.lengthMeasure X P ≠ 0)
    (marks : Fin parts.length → Finset X) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ i, (↑(marks i) : Set X) ⊆ parts.get i ∧
      (↑(marks i) : Set X).Pairwise fun x y => δ ≤ dist x y) :
    ∃ t : Finset X, (↑t : Set X) ⊆ S ∧
      (↑t : Set X).Pairwise (fun x y => δ ≤ dist x y) ∧
      ∑ i, (marks i).card ≤ t.card + (parts.length - 1) := by
  classical
  have hinj := (hasm.nodup_of_pos_skeletal_length h hpos).injective_get
  let m (P : Set X) : Finset X := if hh : ∃ i, parts.get i = P then marks hh.choose else ∅
  have hm' (i : Fin parts.length) : m (parts.get i) = marks i := by
    have hex : ∃ j, parts.get j = parts.get i := ⟨i, rfl⟩
    show (if hh : ∃ j, parts.get j = parts.get i then marks hh.choose else ∅) = marks i
    rw [dite_eq_left hex, hinj hex.choose_spec]
  obtain ⟨t, ht, hs, hc⟩ := exists_separated_along_assembly h hasm hp m hδ (by
    intro P hP
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    rw [hm']
    exact hm i)
  refine ⟨t, ht, hs, ?_⟩
  have he : (parts.map fun P => (m P).card).sum = ∑ i, (marks i).card := by
    rw [← List.ofFn_getElem_eq_map parts (fun P => (m P).card), List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => congrArg Finset.card (hm' i)
  rwa [he] at hc

end Burning

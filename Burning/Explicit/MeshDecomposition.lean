module

public import Burning.Explicit.FixedMesh
public import Burning.AssemblyAlternative
import Burning.Geometry.FewCertificate

public section

namespace Burning.FixedMesh

open Set Metric MeasureTheory BGW.ContinuumTrees
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Demand nets have radius `k * mesh` in the original metric. Sizes are
measured in the metric divided by `k`. -/
structure MeshDecomposition (S : Set X) (k : ℕ) where
  parts : List (Set X)
  assembly : PointAssembly parts S
  partPiece : ∀ i : Fin parts.length, Piece (parts.get i) k
  demand : Fin parts.length → Finset X
  demand_subset : ∀ i, (demand i : Set X) ⊆ parts.get i
  demand_net : ∀ i x, x ∈ parts.get i → ∃ y ∈ demand i, dist y x ≤ (k : ℝ) * mesh
  length_lower : ∀ i, pieceLength ≤ normalizedLength (parts.get i) k
  length_upper : ∀ i, normalizedLength (parts.get i) k ≤ 3 * pieceLength
  length_sum : ∑ i : Fin parts.length, normalizedLength (parts.get i) k = normalizedLength S k
  count_bound : (parts.length : ℝ) * pieceLength ≤ normalizedLength S k
  total_bound : normalizedLength S k ≤ k

/-- An uncovered finite piece admits the initial decomposition and the
tagged demand sets of the fixed-mesh argument. -/
theorem exists_meshDecomposition (h : TreeMetric X) {S : Set X} {k : ℕ}
    (hk : minRank ≤ k) (hp : Piece S k) (hnc : ¬ Covers S k) :
    Nonempty (MeshDecomposition S k) := by
  have hkR : (10 : ℝ)^87 ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := (by positivity : 0 < (10 : ℝ)^87).trans_le hkR
  have hB : 1 ≤ pieceLength := by norm_num [pieceLength]
  have hlarge : 8 * pieceLength + 2 ≤ (k : ℝ) :=
    (by norm_num [pieceLength] : 8 * pieceLength + 2 ≤ (10 : ℝ)^87).trans hkR
  obtain ⟨parts, hasm, hparts, hsum, hcount, htotal⟩ :=
    exists_normalized_decomposition_of_uncovered h hp hnc hB hlarge
  have part (i : Fin parts.length) := hparts (parts.get i) (List.get_mem _ _)
  have hpiece (i : Fin parts.length) : Piece (parts.get i) k :=
    ⟨hasm.nonempty_of_mem _ (List.get_mem _ _), (part i).1,
      fun n x hx => hp.2.2 n x (fun j => hasm.subset_of_mem _ (List.get_mem _ _) (hx j))⟩
  have hnet (i : Fin parts.length) : ∃ t : Finset X,
      (t : Set X) ⊆ parts.get i ∧
      ∀ x ∈ parts.get i, ∃ y ∈ t, dist y x ≤ (k : ℝ) * mesh := by
    obtain ⟨n, x, hx⟩ := exists_piece_span_succ (hpiece i)
    have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
    have hfinite : RealTree.lengthMeasure X (parts.get i) ≠ ⊤ := by
      rw [hx, length_span h]
      exact ENNReal.ofReal_ne_top
    have hlen : RealTree.lengthMeasure X (parts.get i) ≤ ENNReal.ofReal (3 * pieceLength * k) := by
      rw [← ENNReal.ofReal_toReal hfinite]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hkpos).1 (part i).2.2)
    have hc : IsCompact (parts.get i) := by rw [hx]; exact RealTree.isCompact_span h.1 hseg x
    have hconv : ∀ a ∈ parts.get i, ∀ b ∈ parts.get i, RealTree.segment a b ⊆ parts.get i := by
      rw [hx]
      exact fun _ ha _ hb => RealTree.segment_subset_span h.1 hseg x ha hb
    obtain ⟨t, hsub, hcover, _⟩ := exists_finset_subtree_net_card_le h hc
      (hpiece i).1 hconv (mul_pos hkpos mesh_pos) hlen
    exact ⟨t, hsub, hcover⟩
  choose demand hd hc using hnet
  have hsum' : ∑ i : Fin parts.length, normalizedLength (parts.get i) k = normalizedLength S k := by
    rw [← hsum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  exact ⟨⟨parts, hasm, hpiece, demand, hd, hc, fun i => (part i).2.1, fun i => (part i).2.2,
    hsum', hcount, htotal⟩⟩

end Burning.FixedMesh

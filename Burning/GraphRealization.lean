module

public import Burning.TreeBridge
import BGW.ContinuumTrees.WeightedEdgeSubdivision
import BGW.RandomGrowth.AttachmentMartingaleAux
import BGW.Tree.VertexGraphTree

public section

namespace Burning

open Set MeasureTheory BGW BGW.PlaneTree BGW.ContinuumTrees
open BGW.RandomGrowth.DecoratedEmbeddingAux
open scoped ENNReal NNReal

private def constantEdgeLengths (t : PlaneTree) (a : ℝ) (ha : 0 < a) :
    WeightedEdgeLengths t where
  length := fun _ => ⟨a, ha.le⟩
  length_pos := fun _ _ _ => ha

private theorem constantEdgeLengths_depth (t : PlaneTree) (a : ℝ) (ha : 0 < a)
    (u : List ℕ) :
    (constantEdgeLengths t a ha).depth u = a * (WeightedEdgeLengths.unit t).depth u := by
  unfold WeightedEdgeLengths.depth
  generalize u.inits.tail = L
  induction L with
  | nil => simp
  | cons v L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      change a + a * _ = a * (1 + _)
      ring

private theorem constantEdgeLengths_dist (t : PlaneTree) (a : ℝ) (ha : 0 < a)
    (u v : t.Vertex) :
    dist ((constantEdgeLengths t a ha).vertexEmbedding u)
      ((constantEdgeLengths t a ha).vertexEmbedding v) = a * (t.vertexGraph.dist u v : ℝ) := by
  rw [WeightedEdgeSubdivision.dist_vertexEmbedding]
  have hunit := WeightedEdgeSubdivision.weightedPathDist_unitEdgeLengths t u.val v.val
  rw [← t.vertexGraph_dist] at hunit
  rw [← hunit]
  simp only [WeightedEdgeLengths.pathDist, constantEdgeLengths_depth]
  ring

private theorem const_realization_edge_or_root (t : PlaneTree) (a : ℝ) (ha : 0 < a)
    (x : (constantEdgeLengths t a ha).realization) :
    x = (constantEdgeLengths t a ha).vertexEmbedding (FiniteTree.root t) ∨
    ∃ (u : Nonroot t) (s : ℝ), 0 ≤ s ∧ s ≤ a ∧
      dist x ((constantEdgeLengths t a ha).vertexEmbedding (parent t u)) = s ∧
      dist x ((constantEdgeLengths t a ha).vertexEmbedding u.val) = a - s := by
  let W := constantEdgeLengths t a ha
  change x = W.vertexEmbedding (FiniteTree.root t) ∨ _
  rcases WeightedEdgeSubdivision.eq_root_or_mem_incomingEdge_isometry W x with
    hx | ⟨v, i, hv, γ, hγ, h0, h1, ⟨s, rfl⟩⟩
  · exact Or.inl hx
  let u : Nonroot t := ⟨⟨v.val ++ [i], hv⟩, by simp⟩
  have hp : parent t u = v := Subtype.ext (by simp [parent, u])
  have hs : s.val ≤ a := s.property.2
  right
  refine ⟨u, s.val, s.property.1, hs, ?_, ?_⟩
  · change dist (γ s) (W.vertexEmbedding (parent t u)) = s.val
    rw [hp, ← h0, hγ.dist_eq]
    change |s.val - 0| = s.val
    rw [sub_zero, abs_of_nonneg s.property.1]
  · change dist (γ s) (W.vertexEmbedding ⟨v.val ++ [i], hv⟩) = a - s.val
    rw [← h1, hγ.dist_eq]
    change |s.val - a| = a - s.val
    rw [abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]

private theorem const_realization_length (t : PlaneTree) (a : ℝ) (ha : 0 < a) :
    LengthLE (univ : Set (constantEdgeLengths t a ha).realization)
      (a * (Nat.card t.vertexGraph.edgeSet : ℝ)) := by
  classical
  let W := constantEdgeLengths t a ha
  let X := W.realization
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have htree : RealTree.IsRealTree X := Coding.isRealTree W.contourFunction
  have hmetric : TreeMetric X := (treeMetric_iff X).mpr htree
  let r := W.vertexEmbedding (FiniteTree.root t)
  let edges := fun u : Nonroot t => RealTree.segment (W.vertexEmbedding (parent t u))
    (W.vertexEmbedding u.val)
  have hc : (univ : Set X) ⊆ RealTree.segment r r ∪ ⋃ u, edges u := by
    intro x _
    rcases const_realization_edge_or_root t a ha x with hx | ⟨u, s, _, _, h0, h1⟩
    · left
      change x = r at hx
      rw [hx]
      exact RealTree.left_mem_segment r r
    · right
      refine mem_iUnion.mpr ⟨u, RealTree.mem_segment_iff.mpr ?_⟩
      change dist (W.vertexEmbedding (parent t u)) x + dist x (W.vertexEmbedding u.val) =
        dist (W.vertexEmbedding (parent t u)) (W.vertexEmbedding u.val)
      rw [dist_comm _ x, h0, h1, WeightedEdgeSubdivision.dist_incomingEdge W
        (parent t u) u.val (u.val.val.getLast u.property)]
      · change s + (a - s) = a
        ring
      · exact (List.dropLast_append_getLast u.property).symm
  have hμ : RealTree.lengthMeasure X (univ : Set X) ≤
      ENNReal.ofReal (a * (Nat.card t.vertexGraph.edgeSet : ℝ)) := by
    have hr : RealTree.lengthMeasure X (RealTree.segment r r) = 0 := by
      rw [RealTree.lengthMeasure_segment hmetric.1 (htree r r).1, dist_self, ENNReal.ofReal_zero]
    have he (u : Nonroot t) : RealTree.lengthMeasure X (edges u) = ENNReal.ofReal a := by
      dsimp only [edges]
      rw [RealTree.lengthMeasure_segment hmetric.1 (htree _ _).1,
        WeightedEdgeSubdivision.dist_incomingEdge W (parent t u) u.val
          (u.val.val.getLast u.property) (List.dropLast_append_getLast u.property).symm]
      rfl
    have hcard : Fintype.card (Nonroot t) = Nat.card t.vertexGraph.edgeSet := by
      have hroot : Fintype.card {u : t.Vertex // u.val = []} = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨⟨[], PlaneTree.isVertex_nil t⟩, rfl⟩, ?_⟩
        rintro ⟨u, hu⟩
        exact Subtype.ext (Subtype.ext hu)
      have hcompl := Fintype.card_subtype_compl (fun u : t.Vertex => u.val = [])
      rw [hroot, FiniteTree.card_vertex] at hcompl
      change Fintype.card (Nonroot t) = _ at hcompl
      have htotal := card_edges t
      omega
    calc
      _ ≤ RealTree.lengthMeasure X (RealTree.segment r r ∪ ⋃ u, edges u) := measure_mono hc
      _ ≤ RealTree.lengthMeasure X (RealTree.segment r r) +
          RealTree.lengthMeasure X (⋃ u, edges u) := measure_union_le _ _
      _ ≤ ∑' u : Nonroot t, RealTree.lengthMeasure X (edges u) := by
        rw [hr, zero_add]
        exact measure_iUnion_le edges
      _ = ENNReal.ofReal (a * (Nat.card t.vertexGraph.edgeSet : ℝ)) := by
        simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha.le]
  intro n x _
  have hx : ENNReal.ofReal (spanLength x) ≤ ENNReal.ofReal
      (a * (Nat.card t.vertexGraph.edgeSet : ℝ)) := by
    rw [← length_span hmetric x]
    exact (measure_mono (subset_univ _)).trans hμ
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx

private theorem graph_dist_iso {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (iso : G ≃g H) (hG : G.Connected) (hH : H.Connected) (u v : U) :
    H.dist (iso u) (iso v) = G.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map iso.toHom)
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (iso u) (iso v)
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map iso.symm.toHom)

/-- Finite graph trees have constant-edge-length compact metric realizations. -/
theorem realization : Realization := by
  classical
  intro V _ T ht a ha
  have ha0 : 0 < a := by linarith
  by_cases hv : 2 ≤ Fintype.card V
  · obtain ⟨t, _, htcard, ⟨iso⟩⟩ :=
      BGW.RandomGrowth.AttachmentMartingaleAux.exists_planeTree_vertexGraph_iso T ht hv
    let W := constantEdgeLengths t a ha0
    have hcard : Nat.card t.vertexGraph.edgeSet = Nat.card T.edgeSet := by
      have h₁ := card_edges t
      have h₂ := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
      rw [Nat.card_eq_fintype_card (α := V)] at h₂
      omega
    have hmetric : TreeMetric W.realization :=
      (treeMetric_iff _).mpr (Coding.isRealTree W.contourFunction)
    refine ⟨W.realization, inferInstance, inferInstance, inferInstance, hmetric, ?_,
      fun v => W.vertexEmbedding (iso.symm v), ?_, ?_⟩
    · rw [← hcard]
      exact const_realization_length t a ha0
    · intro u v
      change dist (W.vertexEmbedding (iso.symm u)) (W.vertexEmbedding (iso.symm v)) = _
      rw [constantEdgeLengths_dist]
      rw [graph_dist_iso iso.symm ht.connected t.vertexGraph_connected]
    · intro x
      rcases const_realization_edge_or_root t a ha0 x with hx | ⟨u, s, _, _, h0, h1⟩
      · refine ⟨iso (FiniteTree.root t), ?_⟩
        change dist (W.vertexEmbedding (iso.symm (iso (FiniteTree.root t)))) x ≤ _
        change x = W.vertexEmbedding (FiniteTree.root t) at hx
        rw [hx, iso.symm_apply_apply, dist_self]
        positivity
      · by_cases hs : s ≤ a / 2
        · refine ⟨iso (parent t u), ?_⟩
          change dist (W.vertexEmbedding (iso.symm (iso (parent t u)))) x ≤ _
          rw [iso.symm_apply_apply, dist_comm]
          exact h0.le.trans hs
        · refine ⟨iso u.val, ?_⟩
          have h : a - s ≤ a / 2 := by linarith
          change dist (W.vertexEmbedding (iso.symm (iso u.val))) x ≤ _
          rw [iso.symm_apply_apply, dist_comm]
          exact h1.le.trans h
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hmetric : TreeMetric Unit := by
      constructor
      · intro w x y z
        simp
      · intro x y
        cases x
        cases y
        exact ⟨(), by simp⟩
    refine ⟨Unit, inferInstance, inferInstance, inferInstance, hmetric, ?_, fun _ => (), ?_, ?_⟩
    · intro n x _
      have hspan (i : Fin n) :
          Metric.infDist (x i.succ)
            (span (Fin.take (i.val + 1) (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) x)) = 0 := by
        apply Metric.infDist_zero_of_mem
        have hindex : 0 < i.val + 1 := by omega
        let j : Fin (i.val + 1) := ⟨0, hindex⟩
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨j, by simp⟩⟩
      simp only [spanLength, hspan, Finset.sum_const_zero]
      positivity
    · intro u v
      rw [Subsingleton.elim u v]
      simp
    · intro x
      obtain ⟨v⟩ := ht.nonempty
      refine ⟨v, ?_⟩
      rw [Subsingleton.elim x (), dist_self]
      positivity

/-- The compact real-tree bound implies the graph bound. -/
theorem graph_target_of_compact_target (h : CompactTarget.{0}) : GraphTarget :=
  graph_of_compact h realization

end Burning

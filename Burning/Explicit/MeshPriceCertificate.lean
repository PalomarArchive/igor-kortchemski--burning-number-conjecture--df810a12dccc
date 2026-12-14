module

public import Burning.Explicit.MeshMass
import Burning.Geometry.FewCertificate

@[expose] public section

namespace Burning.FixedMesh

open Set Metric MeasureTheory BGW.ContinuumTrees
open BinnedBallCertificate PriceCalculus

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {S : Set X} {k : ℕ}

/-- The fractional column budgets at all radii of the fixed mesh. -/
def MeshDecomposition.FractionalCover (D : MeshDecomposition S k) : Prop :=
  ∃ u : (q : Fin bins) → Column D.parts.get D.demand k radius q → ℝ,
    (∀ q c, 0 ≤ u q c) ∧
    (∀ q, ∑ c, u q c ≤ (1 - mesh) * (k : ℝ) * mesh) ∧
    (∀ d, 1 ≤ ∑ q, ∑ c, u q c * incidence c d)

/-- The atomic weights given by linear programming duality and their
common price on the rank-normalized pieces. -/
structure MeshDecomposition.PriceCertificate (D : MeshDecomposition S k) where
  weight : TaggedDemand D.demand → ℝ
  nonneg : ∀ d, 0 ≤ weight d
  total_mass : (1 - mesh) * (k : ℝ) < ∑ d, weight d
  budget : primitive (commonContourPrice weight k) outerRadius ≤ 1

/-- The fixed-mesh infeasibility certificate with its maximum ball mass
and full reserve-interval integral. -/
theorem MeshDecomposition.exists_priceCertificate (D : MeshDecomposition S k)
    (h : TreeMetric X) (hS : S.Nonempty) (hk : 0 < k) (hbad : ¬ D.FractionalCover) :
    Nonempty D.PriceCertificate := by
  have hlen : 0 < D.parts.length := by
    obtain ⟨x, hx⟩ := hS
    rw [D.assembly.eq_iUnion_get] at hx
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
    exact Nat.zero_lt_of_lt i.isLt
  let : Nonempty (Fin D.parts.length) := ⟨⟨0, hlen⟩⟩
  have hgeod (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hgeom (i : Fin D.parts.length) : IsCompact (D.parts.get i) ∧
      ∀ a ∈ D.parts.get i, ∀ b ∈ D.parts.get i,
        RealTree.segment a b ⊆ D.parts.get i := by
    obtain ⟨n, x, hx⟩ := exists_piece_span_succ (D.partPiece i)
    rw [hx]
    exact ⟨RealTree.isCompact_span h.1 hgeod x,
      fun _ ha _ hb => RealTree.segment_subset_span h.1 hgeod x ha hb⟩
  have hα : 0 ≤ (1 - mesh) * (k : ℝ) :=
    mul_nonneg (by norm_num [mesh]) (Nat.cast_nonneg k)
  have hradius : radius = (fun q : Fin bins => ((q.val : ℝ) + 1) * mesh) := by
    funext q
    rw [radius]
  obtain ⟨w, hw, htotal, hprice⟩ := exists_commonContourPrice_of_uniformMesh_infeasible
    (piece := D.parts.get) h (fun i => (hgeom i).1) (fun i => (D.partPiece i).1)
    (fun i => (hgeom i).2) D.demand_subset hk (by norm_num [bins] : 0 < bins)
    mesh_pos hα (by rw [← hradius]; exact hbad)
  exact ⟨⟨w, hw, htotal, by rwa [bins_mul_mesh] at hprice⟩⟩

end Burning.FixedMesh

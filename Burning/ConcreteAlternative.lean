module

public import Burning.BinnedRankCertificate

public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open BinnedBallCertificate NormalizedGrid AlternativeMassProfile
open scoped ENNReal Topology

universe u

/-- All rankwise choices made on one uncovered tree. -/
structure UncoveredRankData (p : UncoveredPiece.{u}) [MeasurableSpace p.X] [BorelSpace p.X] where
  rank_pos : 0 < (p.k : ℝ)
  parts : List (Set p.X)
  assembly : PointAssembly parts p.carrier
  sampleSize : Fin parts.length → ℕ
  sample : ∀ i, Fin (sampleSize i + 1) → p.X
  sample_span : ∀ i, span (sample i) = parts.get i
  demand : Fin parts.length → Finset p.X
  demand_mem : ∀ i, (demand i : Set p.X) ⊆ parts.get i
  w : TaggedDemand demand → ℝ
  cert : RankBinnedOutput p rank_pos parts.get demand w (10^34 : ℝ)

/-- The normalized geometric decomposition and its finite nets produce an
exact binned dual certificate on each sufficiently large uncovered tree. -/
theorem exists_uncoveredRankData (p : UncoveredPiece.{u}) [MeasurableSpace p.X] [BorelSpace p.X]
    (hkB : 8 * (10^34 : ℝ) + 2 ≤ p.k) (hζ : zeta p.k ≤ 1 / 12)
    (hslack : 1 ≤ 3 * (p.k : ℝ) * zeta p.k)
    (hscale : 12 * (10^34 : ℝ) + 4 ≤ zeta p.k ^ 4 * (p.k : ℝ)) :
    Nonempty (UncoveredRankData p) := by
  classical
  let B : ℝ := 10^34
  let k := p.k
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk : 0 < k := by exact_mod_cast hk0
  have hζ0 := zeta_pos hk
  have hR : 0 < reserveRadius k := by unfold reserveRadius; linarith
  obtain ⟨parts, hasm, hparts, hsum, _, hlen⟩ :=
    exists_normalized_decomposition_of_uncovered p.tree p.piece p.uncovered (B := B) (by norm_num [B]) hkB
  let P (i : Fin parts.length) := parts.get i
  have hPin (i : Fin parts.length) : P i ∈ parts := List.get_mem _ _
  have hPn (i : Fin parts.length) : (P i).Nonempty := hasm.nonempty_of_mem _ (hPin i)
  have hPS (i : Fin parts.length) : P i ⊆ p.carrier := hasm.subset_of_mem _ (hPin i)
  have hL (i : Fin parts.length) : normalizedLength (P i) k ∈ Icc B (3*B) :=
    ⟨(hparts _ (hPin i)).2.1, (hparts _ (hPin i)).2.2⟩
  have hLsum : ∑ i, normalizedLength (P i) k ≤ (k : ℝ) := by
    have he := congrArg List.sum
      (List.ofFn_getElem_eq_map parts (fun P => normalizedLength P k))
    rw [List.sum_ofFn, hsum] at he
    exact he.trans_le hlen
  have hsample (i : Fin parts.length) : ∃ n : ℕ, ∃ x : Fin (n+1) → p.X, span x = P i := by
    obtain ⟨n, x, hn⟩ := (hparts _ (hPin i)).1
    cases n with
    | zero =>
      obtain ⟨y, hy⟩ := hPn i
      rw [hn] at hy
      obtain ⟨i, _, _⟩ := mem_iUnion₂.mp hy
      exact Fin.elim0 i
    | succ n => exact ⟨n, x, hn.symm⟩
  choose n sample hSpan using hsample
  have hseg (x y : p.X) := ((treeMetric_iff _).mp p.tree x y).1
  have hPc (i : Fin parts.length) : IsCompact (P i) :=
    (hSpan i) ▸ RealTree.isCompact_span p.tree.1 hseg (sample i)
  have hPv (i : Fin parts.length) : ∀ x ∈ P i, ∀ y ∈ P i, RealTree.segment x y ⊆ P i := by
    rw [← hSpan i]
    exact fun _ hx _ hy => RealTree.segment_subset_span p.tree.1 hseg _ hx hy
  have hMeasure (i : Fin parts.length) : RealTree.lengthMeasure p.X (P i) ≤ ENNReal.ofReal ((k : ℝ)*(3*B)) := by
    have hfin : RealTree.lengthMeasure p.X (P i) ≠ ∞ := by
      rw [← hSpan i, length_span p.tree]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    have hi := (hL i).2
    rw [normalizedLength, div_le_iff₀ hk0] at hi
    simpa only [mul_comm (3*B) (k : ℝ)] using hi
  choose demand hNP hnet hNcard using fun i => exists_finset_subtree_net_card_le p.tree
    (hPc i) (hPn i) (hPv i) (mul_pos hk0 hζ0) (hMeasure i)
  have hC (i : Fin parts.length) : (demand i).card ≤ demandCountLimit k B := by
    have hcard := hNcard i
    have he : 2 * ((k : ℝ) * (3*B)) / ((k : ℝ) * zeta k) = 6 * B / zeta k := by
      field_simp [hk0.ne', hζ0.ne']; ring
    rw [he] at hcard
    have hceil : 6 * B / zeta k ≤ ↑⌈6 * B / zeta k⌉₊ := Nat.le_ceil _
    have hb : (demand i).card ≤ (demandCountLimit k B : ℝ) := by
      apply hcard.trans
      unfold demandCountLimit
      push_cast
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) ⌈6 * B / zeta k⌉₊]) (by linarith)
    exact_mod_cast hb
  have hGlobalNet (x : p.X) (hx : x ∈ p.carrier) :
      ∃ (i : Fin parts.length), ∃ y ∈ demand i, dist y x ≤ (k : ℝ) * zeta k := by
    rw [hasm.eq_iUnion_get] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, hx⟩ := hnet i x hi
    exact ⟨i, y, hy, hx⟩
  have hparts_pos {ps : List (Set p.X)} {S : Set p.X} (h : PointAssembly ps S) : 0 < ps.length := by
    cases h <;> simp
  have hparts_ne := hparts_pos hasm
  let : Nonempty (Fin parts.length) := ⟨⟨0, hparts_ne⟩⟩
  have hbins_ne := intervalCount_pos hk hR
  let : Nonempty (Fin (intervalCount k)) := ⟨⟨0, hbins_ne⟩⟩
  obtain ⟨w, M, _, hw, hM0, hM, _, hbudget, hMass⟩ := exists_normalizedGrid_certificate p.tree
    (fun i => (hPn i).choose) hPn hNP hk (gridRadius_pos hk hR.le)
    (fun q => width_pos hk q.isLt) hζ0.le (mul_nonneg (by linarith) hk0.le)
    hslack p.piece.1 hPS (fun q => (gridRadius_pos hk hR.le q).le)
    (fun _ _ => gridRadius_order_reflects hk) hGlobalNet (demandCountLimit k B) hC
    (fun q => grid_tail_budget hk (by norm_num [B]) (by linarith) hR.le hscale q) p.uncovered
  exact ⟨⟨hk0, parts, hasm, n, sample, hSpan, demand, hNP, w,
    rankCertificate_of_binned hk0 (by linarith) (by norm_num [B]) P sample hSpan hL hLsum
      hNP hw hM0 hM hbudget hMass⟩⟩

/-- The unconditional geometric alternative used in the compact burning theorem. -/
theorem alternative : Alternative.{u} := by
  apply alternative_of_atomic_assembly_inputs
  intro f hf
  have hfR : Tendsto (fun n => ((f n).k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
  have hlarge := hf.eventually_ge_atTop (10^32 : ℕ)
  have hB := hfR.eventually_ge_atTop (8 * (10^34 : ℝ) + 2)
  have hζ := hf.eventually (eventually_zeta_lt (by norm_num : (0 : ℝ) < 1 / 12))
  have hslack := hf.eventually eventually_one_le_three_mul_zeta
  have hscale := (tendsto_zeta_four_mul.comp hf).eventually_ge_atTop (12 * (10^34 : ℝ) + 4)
  have he := hlarge.and (hB.and (hζ.and (hslack.and hscale)))
  obtain ⟨φ, hφ, hφdata⟩ := extraction_of_frequently_atTop he.frequently
  let F := f ∘ φ
  let : ∀ n, MeasurableSpace (F n).X := fun n => borel (F n).X
  let : ∀ n, BorelSpace (F n).X := fun _ => ⟨rfl⟩
  let d (n : ℕ) := Classical.choice (exists_uncoveredRankData (F n) (hφdata n).2.1
    (hφdata n).2.2.1.le (hφdata n).2.2.2.1 (hφdata n).2.2.2.2)
  refine ⟨φ, hφ, ⟨?_⟩⟩
  show AssemblyAtomicInput F
  refine {
    rank_large := fun n => (hφdata n).1
    rank_pos := fun n => (d n).rank_pos
    parts := fun n => (d n).parts
    assembly := fun n => (d n).assembly
    sampleSize := fun n => (d n).sampleSize
    sample := fun n => (d n).sample
    sample_span := fun n => (d n).sample_span
    dual := fun n => (d n).cert.certificate
    dual_parts := fun n => (d n).cert.piece_eq
    dual_k := fun n => (d n).cert.k_eq
    dual_B := fun n => (d n).cert.B_eq
    zeta_lim := ?_
    radius_lower := ?_
    atomSet := fun n => (d n).demand
    weight := fun n i => contourWeight (d n).w i
    atoms_mem := fun n => (d n).demand_mem
    atom_mass := fun n => (d n).cert.atom_mass
    atom_ball := fun n => (d n).cert.atom_ball }
  · have hlim := tendsto_zeta.comp (hf.comp hφ.tendsto_atTop)
    convert hlim using 1
    funext n
    exact (d n).cert.zeta_eq
  · intro n
    have hh := (hφdata n).2.2.1
    change zeta (F n).k < 1 / 12 at hh
    unfold AtomicDualCertificate.radius
    rw [(d n).cert.zeta_eq]
    linarith

end Burning

module

public import Burning.AssemblySequence
public import Burning.AlternativeMassProfile
public import Burning.RigidityScaling

@[expose] public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus PriceDiagonal AlternativeMassProfile
open scoped ENNReal Interval Topology

universe u

/-- The metric used for certificates and contours on a rank-normalized piece. -/
@[instance_reducible] noncomputable def pieceRankMetric (p : UncoveredPiece)
    (hk : 0 < (p.k : ℝ)) : MetricSpace p.X := scaledMetric (1 / (p.k : ℝ)) (one_div_pos.mpr hk)

/-- A dual certificate in the metric divided by the rank of the uncovered tree. -/
abbrev RankAtomicCertificate (p : UncoveredPiece) [MeasurableSpace p.X] [BorelSpace p.X]
    (hk : 0 < (p.k : ℝ)) (I : Type*) [Fintype I] :=
  @AtomicDualCertificate I _ p.X (pieceRankMetric p hk)
    (@compactSpace_scaled p.X p.metric _ (one_div_pos.mpr hk) p.compact) _ ‹BorelSpace p.X›

variable {f : ℕ → UncoveredPiece.{u}}
variable [mbl : ∀ n, MeasurableSpace (f n).X] [bsp : ∀ n, BorelSpace (f n).X]

/-- The point assemblies and normalized atomic certificates before common-price
extraction. The paired finite atoms supply the same total masses and obey the
same prices as the compact-subtree certificates. -/
structure AssemblyAtomicInput (f : ℕ → UncoveredPiece.{u})
    [∀ n, MeasurableSpace (f n).X] [∀ n, BorelSpace (f n).X] where
  rank_large : ∀ n, 10^32 ≤ (f n).k
  rank_pos : ∀ n, 0 < ((f n).k : ℝ)
  parts : ∀ n, List (Set (f n).X)
  assembly : ∀ n, PointAssembly (parts n) (f n).carrier
  sampleSize : ∀ n, Fin (parts n).length → ℕ
  sample : ∀ n i, Fin (sampleSize n i + 1) → (f n).X
  sample_span : ∀ n i, span (sample n i) = (parts n).get i
  dual : ∀ n, RankAtomicCertificate (f n) (rank_pos n) (Fin (parts n).length)
  dual_parts : ∀ n i, @AtomicDualCertificate.piece _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _
    (dual n) i = (parts n).get i
  dual_k : ∀ n, @AtomicDualCertificate.k _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _ (dual n) = (f n).k
  dual_B : ∀ n, @AtomicDualCertificate.B _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _ (dual n) = 10^34
  zeta_lim : Tendsto (fun n =>
    @AtomicDualCertificate.zeta _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _ (dual n)) atTop (𝓝 0)
  radius_lower : ∀ n, (1 / 2 : ℝ) ≤
    @AtomicDualCertificate.radius _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _ (dual n)
  atomSet : ∀ n, Fin (parts n).length → Finset (f n).X
  weight : ∀ n i, atomSet n i → NNReal
  atoms_mem : ∀ n i, (atomSet n i : Set (f n).X) ⊆ (parts n).get i
  atom_mass : ∀ n i, ((∑ x, weight n i x : NNReal) : ℝ) =
    @AtomicDualCertificate.mass _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _ (dual n) i
  atom_ball : ∀ n i (x : (f n).X), x ∈ (parts n).get i → ∀ r ∈ Ioo (0 : ℝ) 1,
    (contourAtomicMeasure (fun y : atomSet n i => (y : (f n).X)) (weight n i)).toMeasure
        (@closedBall (f n).X (pieceRankMetric (f n) (rank_pos n)).toPseudoMetricSpace x r) ≤
      ENNReal.ofReal ((@AtomicDualCertificate.price _ _ _ (pieceRankMetric (f n) (rank_pos n)) _ _ _
        (dual n)).M r)

namespace AssemblyAtomicInput

variable (d : AssemblyAtomicInput f)

/-- The capacity and deficit bounds from the finite normalized certificate. -/
noncomputable def profile (n : ℕ) : MassDeficit.Input (Fin (d.parts n).length) :=
  @AtomicDualCertificate.toMassDeficitInput _ _ _ (pieceRankMetric (f n) (d.rank_pos n)) _ _ _
    ((@treeMetric_scaled_iff _ (f n).metric _ (one_div_pos.mpr (d.rank_pos n))).mpr (f n).tree) (d.dual n)

noncomputable def price (n : ℕ) : NormalizedPrice (1 - 6 * (d.profile n).zeta) :=
  @AtomicDualCertificate.price _ _ _ (pieceRankMetric (f n) (d.rank_pos n)) _ _ _ (d.dual n)

/-- The scaled length recorded by the certificate is exactly the original
piece length divided by the rank. -/
theorem profile_ell (n : ℕ) (i : Fin (d.parts n).length) :
    (d.profile n).ell i = normalizedLength ((d.parts n).get i) (f n).k := by
  have hspan : @span (f n).X (pieceRankMetric (f n) (d.rank_pos n)) _ (d.sample n i) = (d.parts n).get i :=
    (span_scaled _ _ _).trans (d.sample_span n i)
  have he := @length_span (f n).X (pieceRankMetric (f n) (d.rank_pos n)) _ _ _
    ((@treeMetric_scaled_iff _ (f n).metric _ (one_div_pos.mpr (d.rank_pos n))).mpr (f n).tree)
    _ (d.sample n i)
  have hlen : 0 ≤ @spanLength (f n).X (pieceRankMetric (f n) (d.rank_pos n)) _ (d.sample n i) :=
    Finset.sum_nonneg fun _ _ => @infDist_nonneg _ (pieceRankMetric (f n) (d.rank_pos n)).toPseudoMetricSpace _ _
  change (@RealTree.lengthMeasure (f n).X (pieceRankMetric (f n) (d.rank_pos n)) _ _
    (@AtomicDualCertificate.piece _ _ _ (pieceRankMetric (f n) (d.rank_pos n)) _ _ _ (d.dual n) i)).toReal = _
  rw [d.dual_parts, ← hspan, he, ENNReal.toReal_ofReal hlen, span_scaled]
  exact (normalizedLength_span (f n).tree _ (d.rank_pos n)).symm

theorem profile_k (n : ℕ) : (d.profile n).k = (f n).k := d.dual_k n

theorem profile_zeta_lim : Tendsto (fun n => (d.profile n).zeta) atTop (𝓝 0) := d.zeta_lim

theorem profile_radius_lim : Tendsto (fun n => (d.profile n).radius) atTop (𝓝 1) :=
  normalizedRadius_tendsto_one d.profile_zeta_lim

theorem profile_ell_bounds (n : ℕ) (i : Fin (d.parts n).length) :
    (d.profile n).ell i ∈ Icc (10^34 : ℝ) (3 * 10^34) := by
  have h := @AtomicDualCertificate.ell_mem_Icc _ _ _
    (pieceRankMetric (f n) (d.rank_pos n)) _ _ _ (d.dual n) i
  rwa [d.dual_B n] at h

/-- The pointwise capacity bounds, summed total mass and length, and vanishing
deficits give the typical and atypical length bounds used by the assembly. -/
@[reducible] noncomputable def toAssemblySequence : AssemblySequence f where
  rank_large := d.rank_large
  parts := d.parts
  assembly := d.assembly
  compact_convex n P hP := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    rw [← d.sample_span]
    have h := (f n).tree
    have hseg (x y : (f n).X) := ((treeMetric_iff _).mp h x y).1
    exact ⟨RealTree.isCompact_span h.1 hseg _,
      fun _ hx _ hy => RealTree.segment_subset_span h.1 hseg _ hx hy⟩
  finite_length n := by
    obtain ⟨hne, ⟨m, x, he⟩, _⟩ := (f n).piece
    rw [he]
    cases m with
    | zero =>
      obtain ⟨a, ha⟩ := hne
      rw [he] at ha
      obtain ⟨i, _, _⟩ := mem_iUnion₂.mp ha
      exact Fin.elim0 i
    | succ m => rw [length_span (f n).tree]; exact ENNReal.ofReal_ne_top
  part_positive n P hP := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    intro hn
    have he := (d.profile n).ell_pos i
    rw [d.profile_ell] at he
    rw [normalizedLength, hn, ENNReal.toReal_zero, zero_div] at he
    exact lt_irrefl _ he
  count_le n := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^34)).mpr
    calc
      ((d.parts n).length : ℝ) * 10^34 = ∑ _i : Fin (d.parts n).length, (10^34 : ℝ) := by simp
      _ ≤ ∑ i, (d.profile n).ell i := Finset.sum_le_sum fun i _ => (d.profile_ell_bounds n i).1
      _ ≤ (f n).k := (d.profile n).length_sum.trans_eq (d.profile_k n)
  typical n := (d.profile n).atypicalᶜ
  typical_length := by
    have hsqrt : Tendsto (fun n => Real.sqrt (d.profile n).zeta) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using d.profile_zeta_lim.sqrt
    have herr : Tendsto (fun n => 13 * (d.profile n).zeta + 13 * Real.sqrt (d.profile n).zeta)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (d.profile_zeta_lim.const_mul 13).add (hsqrt.const_mul 13)
    filter_upwards [herr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10^32 / 2))] with n hn
    let s := d.profile n
    have hbad := s.atypicalLength_le
    have hdev := (abs_le.mp s.totalLength_deviation_le).1
    have hsum : (∑ i ∈ s.atypicalᶜ, s.ell i) = (∑ i, s.ell i) - s.atypicalLength := by
      have h := Finset.sum_add_sum_compl s.atypical s.ell
      unfold MassDeficit.Input.atypicalLength
      linarith
    have hErr : (13 * s.zeta + 13 * Real.sqrt s.zeta) * s.k ≤ (1 / 10^32 / 2 : ℝ) * s.k :=
      mul_le_mul_of_nonneg_right hn.le s.k_nonneg
    simp_rw [← d.profile_ell n]
    change (1 - 1 / 10^32 / 2 : ℝ) * (f n).k ≤ ∑ i ∈ s.atypicalᶜ, s.ell i
    rw [← d.profile_k n, hsum]
    change -(13 * s.zeta * s.k) ≤ (∑ i, s.ell i) - s.k at hdev
    nlinarith only [hbad, hdev, hErr]
  atypical_length := by
    have hsqrt : Tendsto (fun n => Real.sqrt (d.profile n).zeta) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using d.profile_zeta_lim.sqrt
    have herr : Tendsto (fun n => 13 * Real.sqrt (d.profile n).zeta) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt.const_mul 13
    filter_upwards [herr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10^14))] with n hn
    let s := d.profile n
    have hbad := s.atypicalLength_le
    simp_rw [compl_compl, ← d.profile_ell n]
    change s.atypicalLength ≤ ((f n).k : ℝ) / 10^14
    rw [← d.profile_k n]
    have hErr := mul_le_mul_of_nonneg_right hn.le s.k_nonneg
    linarith

/-- Restrict the input to an increasing subsequence. -/
noncomputable def subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    @AssemblyAtomicInput (f ∘ φ) (fun n => mbl (φ n)) (fun n => bsp (φ n)) :=
  @AssemblyAtomicInput.mk (f ∘ φ) (fun n => mbl (φ n)) (fun n => bsp (φ n))
    (fun n => d.rank_large (φ n)) (fun n => d.rank_pos (φ n)) (fun n => d.parts (φ n))
    (fun n => d.assembly (φ n)) (fun n => d.sampleSize (φ n)) (fun n => d.sample (φ n))
    (fun n => d.sample_span (φ n)) (fun n => d.dual (φ n)) (fun n => d.dual_parts (φ n))
    (fun n => d.dual_k (φ n)) (fun n => d.dual_B (φ n)) (d.zeta_lim.comp hφ.tendsto_atTop)
    (fun n => d.radius_lower (φ n)) (fun n => d.atomSet (φ n)) (fun n => d.weight (φ n))
    (fun n => d.atoms_mem (φ n)) (fun n => d.atom_mass (φ n)) (fun n => d.atom_ball (φ n))

/-- A fixed limiting price classifies every sequence of selected typical
pieces from the normalized atomic certificates. -/
theorem hasClassifiedLimits {M : Radius → ℝ} (hM : Monotone M) (hM0 : ∀ r, 0 ≤ M r)
    (hRight : ∀ r, ContinuousWithinAt M (Ici r) r)
    (hLim : ∀ r : Radius, ContinuousAt M r → Tendsto (fun n => (d.price n).M r) atTop (𝓝 (M r)))
    (hIntegral : IntervalIntegrable (extendOpenPrice M) volume 0 1)
    (hI1 : primitive (extendOpenPrice M) 1 ≤ 1) : d.toAssemblySequence.HasClassifiedLimits M := by
  classical
  intro φ hφ p
  let i (n : ℕ) : Fin (d.parts (φ n)).length := p n
  let P (n : ℕ) := (d.parts (φ n)).get (i n)
  let k (n : ℕ) := (f (φ n)).k
  let ℓ (n : ℕ) := normalizedLength (P n) (k n)
  let sample (n : ℕ) := d.sample (φ n) (i n)
  let A (n : ℕ) := d.atomSet (φ n) (i n)
  let weight (n : ℕ) (x : A n) := d.weight (φ n) (i n) x
  let mass (n : ℕ) := ((∑ x, weight n x : NNReal) : ℝ)
  let ζ (n : ℕ) := (d.profile (φ n)).zeta
  let R (n : ℕ) := (d.profile (φ n)).radius
  let Y (n : ℕ) := (f (φ n)).X
  have hSpan (n : ℕ) : @span (Y n) (pieceRankMetric (f (φ n)) (d.rank_pos (φ n))) _ (sample n) = P n :=
    (span_scaled _ _ _).trans (d.sample_span (φ n) (i n))
  have hLen (n : ℕ) : @spanLength (Y n) (pieceRankMetric (f (φ n)) (d.rank_pos (φ n))) _ (sample n) = ℓ n := by
    have h := normalizedLength_span (f (φ n)).tree (d.sample (φ n) (i n)) (d.rank_pos (φ n))
    rw [d.sample_span] at h
    exact h.symm
  have hℓ (n : ℕ) : (d.profile (φ n)).ell (i n) = ℓ n := d.profile_ell (φ n) (i n)
  have hL (n : ℕ) : ℓ n ∈ Icc (10^34 : ℝ) (3 * 10^34) := by
    rw [← hℓ]
    exact d.profile_ell_bounds (φ n) (i n)
  have hmass (n : ℕ) : mass n = (d.profile (φ n)).sigma (i n) := d.atom_mass (φ n) (i n)
  have hLower (n : ℕ) : (1 - Real.sqrt (ζ n)) * (ℓ n / (R n)^2) ≤ mass n := by
    let s := d.profile (φ n)
    have hmem : i n ∉ s.atypical := Finset.mem_compl.mp (p n).property
    have ht : s.IsTypical (i n) := by
      by_contra hn
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    rw [hmass, ← hℓ]
    exact ht
  have hUpper (n : ℕ) : mass n ≤ ℓ n / (R n)^2 := by
    rw [hmass, ← hℓ]
    exact (d.profile (φ n)).sigma_le (i n)
  have hError : Tendsto (fun n => mass n - ℓ n) atTop (𝓝 0) := by
    have hζ : Tendsto ζ atTop (𝓝 0) := d.profile_zeta_lim.comp hφ.tendsto_atTop
    have htol : Tendsto (fun n => Real.sqrt (ζ n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hζ.sqrt
    exact tendsto_mass_sub_length_of_typical (fun n => ⟨by linarith [(hL n).1], (hL n).2⟩)
      htol (d.profile_radius_lim.comp hφ.tendsto_atTop) hLower hUpper
  have hMassCap (n : ℕ) : (∑ x, weight n x : NNReal) ≤ 12 * 10^34 := by
    have hhalf : (1 / 2 : ℝ) ≤ R n := d.radius_lower (φ n)
    have hpos : 0 < (R n)^2 := by positivity
    have hh := (le_div_iff₀ hpos).mp (hUpper n)
    have hb : (3 * 10^34 : ℝ) ≤ (12 * 10^34 : ℝ) * (R n)^2 := by nlinarith
    have hcap : mass n ≤ 12 * 10^34 := le_of_mul_le_mul_right
      (hh.trans ((hL n).2.trans hb)) hpos
    exact_mod_cast hcap
  have htree (n : ℕ) : @TreeMetric (Y n) (pieceRankMetric (f (φ n)) (d.rank_pos (φ n))) :=
    (@treeMetric_scaled_iff _ (f (φ n)).metric _ (one_div_pos.mpr (d.rank_pos (φ n)))).mpr (f (φ n)).tree
  let heightCap : NNReal := 6 * 10^34
  obtain ⟨ψ, hψ, c, hc⟩ := @exists_classified_piece_limit Y
    (fun n => pieceRankMetric (f (φ n)) (d.rank_pos (φ n)))
    (fun n => @compactSpace_scaled _ (f (φ n)).metric _ (one_div_pos.mpr (d.rank_pos (φ n))) (f (φ n)).compact)
    (fun n => mbl (φ n)) (fun n => bsp (φ n)) _ htree sample
    (B := 10^34) (by norm_num) (fun n => (hLen n).symm ▸ (hL n).1) (cap := heightCap)
    (fun n => by rw [hLen]; change 2 * ℓ n ≤ 6 * 10^34; linarith [(hL n).2])
    (fun n => A n) _ (fun n x => (x : Y n)) weight
    (fun n x => (hSpan n).symm ▸ d.atoms_mem (φ n) (i n) x.property) (massCap := 12 * 10^34)
    hMassCap (by simpa only [hLen] using hError) (fun n => (d.price (φ n)).M) M hM hM0 hRight
    (fun r hr => (hLim r hr).comp hφ.tendsto_atTop) hIntegral hI1
    (fun r => Filter.Eventually.of_forall fun n x hx =>
      d.atom_ball (φ n) (i n) x ((hSpan n).subset hx) r r.property)
  obtain ⟨height, points, g, L, himage, hmetric, hheight, hlength⟩ := c
  refine ⟨ψ, hψ, @ContourPieceLimit.mk _ (fun n => d.toAssemblySequence.normalizedMetric (φ (ψ n))) _ _
    height points g L (fun n => (himage n).trans (hSpan (ψ n))) hmetric hheight ?_, hc⟩
  simpa only [hLen] using hlength

include d in
/-- Extract the common price before selecting any typical pieces, then apply
the coherent interval or star alternative to the original trees. -/
theorem exists_few_or_many_subseq :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
      Few (f (φ n)).carrier (f (φ n)).k ∨ Many (f (φ n)).carrier (f (φ n)).k := by
  obtain ⟨φ, _, M, hφ, _, _, _, hM, hM0, hRight, hLim⟩ :=
    exists_normalizedPrice_subsequence_limit d.price d.profile_radius_lim
  let : ∀ n, MeasurableSpace ((f ∘ φ) n).X := fun n => mbl (φ n)
  let : ∀ n, BorelSpace ((f ∘ φ) n).X := fun n => bsp (φ n)
  let e := d.subseq φ hφ
  have hI : IntervalIntegrable (extendOpenPrice M) volume 0 1 ∧ primitive (extendOpenPrice M) 1 ≤ 1 :=
    integral_le_one_of_local_price_limit (fun n => (d.price (φ n)).M) M hM hM0
      (fun n => (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (d.price (φ n)).integrable)
      (fun n => (d.price (φ n)).nonneg) (fun n => (d.profile (φ n)).radius)
      (fun n => ⟨(d.price (φ n)).radius_pos, (d.price (φ n)).radius_le_one⟩)
      (d.profile_radius_lim.comp hφ.tendsto_atTop) (fun n => (d.price (φ n)).primitive_le) hLim
  have hshape := e.hasClassifiedLimits hM hM0 hRight hLim hI.1 hI.2
  exact ⟨φ, hφ, e.toAssemblySequence.eventually_few_or_many hshape⟩

end AssemblyAtomicInput

/-- Producing the normalized atomic certificates along a single subsequence
of every sequence of uncovered pieces proves the uniform alternative. -/
theorem alternative_of_atomic_assembly_inputs
    (hextract : ∀ F : ℕ → UncoveredPiece.{u}, Tendsto (fun n => (F n).k) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        letI : ∀ n, MeasurableSpace ((F ∘ φ) n).X := fun n => borel ((F ∘ φ) n).X
        letI : ∀ n, BorelSpace ((F ∘ φ) n).X := fun _ => ⟨rfl⟩
        Nonempty (AssemblyAtomicInput (F ∘ φ))) : Alternative.{u} := by
  apply alternative_of_eventual_shape
  intro F hF
  obtain ⟨φ, hφ, hdata⟩ := hextract F hF
  let : ∀ n, MeasurableSpace ((F ∘ φ) n).X := fun n => borel ((F ∘ φ) n).X
  let : ∀ n, BorelSpace ((F ∘ φ) n).X := fun _ => ⟨rfl⟩
  obtain ⟨d⟩ := hdata
  obtain ⟨ψ, hψ, hshape⟩ := d.exists_few_or_many_subseq
  exact ⟨φ ∘ ψ, hφ.comp hψ, hshape⟩

end Burning

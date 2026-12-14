module

public import Burning.Explicit.MeshPriceCertificate
public import Burning.Explicit.MeshMixtures
public import Burning.Explicit.RoundingMarginals
import Burning.Geometry.FewCertificate

@[expose] public section

namespace Burning.FixedMesh.RoundingInduction

open Set Metric MeasureTheory BGW.ContinuumTrees
open CoverNormalization TailCountReduction RoundingMarginals
open scoped BigOperators ENNReal

universe u

variable {X : Type u} [MetricSpace X]

/-- A finite family of distributions on normalized covers of tagged demands.
Every local span is contained in the ambient set in which centres are allowed. -/
structure Family (S : Set X) (n b : ℕ) (z r L : ℝ) where
  I : Type u
  fintypeI : Fintype I
  Demand : I → Type u
  fintypeDemand : ∀ i, Fintype (Demand i)
  Option : I → Type u
  fintypeOption : ∀ i, Fintype (Option i)
  sample : I → Fin (n + 1) → X
  demand : (i : I) → Demand i → X
  cover : (i : I) → Option i → List (CoverBall X)
  weight : (i : I) → Option i → ℝ
  subset : ∀ i, span (sample i) ⊆ S
  positive : ∀ i, 0 < spanLength (sample i)
  length_le : ∀ i, spanLength (sample i) ≤ L
  demand_mem : ∀ i d, demand i d ∈ span (sample i)
  centre_mem : ∀ i j a, a ∈ cover i j → a.centre ∈ span (sample i)
  radius_mem : ∀ i j a, a ∈ cover i j → 0 < a.radius ∧ a.radius ≤ r
  grid : ∀ i j a, a ∈ cover i j → ∃ q : Fin b, a.radius = gridRadius z q
  covers : ∀ i j d, ∃ a ∈ cover i j, dist a.centre (demand i d) ≤ a.radius
  normalized : ∀ i j, ((cover i j).map CoverBall.radius).sum ≤ L + r
  nonnegative : ∀ i j, 0 ≤ weight i j
  unit : ∀ i, @Finset.sum _ _ _ (fintypeOption i).elems (weight i) = 1

attribute [local instance] Family.fintypeI Family.fintypeDemand Family.fintypeOption

noncomputable def Family.expected {S : Set X} {n b : ℕ} {z r L : ℝ}
    (F : Family S n b z r L) (q : Fin b) : ℝ :=
  ∑ i, ∑ j, F.weight i j * gridTail z (F.cover i j) q

section

omit [MetricSpace X]

private noncomputable def collect {I : Type*} (s : Finset I)
    (f : I → List (CoverBall X)) : List (CoverBall X) :=
  s.toList.flatMap f

private lemma mem_collect {I : Type*} {s : Finset I} {f : I → List (CoverBall X)}
    {a : CoverBall X} : a ∈ collect s f ↔ ∃ i ∈ s, a ∈ f i := by
  simp [collect, List.mem_flatMap]

private lemma tail_collect {I : Type*} (s : Finset I)
    (f : I → List (CoverBall X)) {b : ℕ} (z : ℝ) (q : Fin b) :
    gridTail z (collect s f) q = ∑ i ∈ s, gridTail z (f i) q := by
  simp [collect, gridTail, radiusTail, List.map_flatMap, List.countP_flatMap]

private lemma tail_append {b : ℕ} (z : ℝ) (q : Fin b) (A B : List (CoverBall X)) :
    gridTail z (A ++ B) q = gridTail z A q + gridTail z B q := by
  simp [gridTail, radiusTail]

private lemma tail_singleton_le_one {b : ℕ} (z : ℝ) (q : Fin b) (a : CoverBall X) :
    gridTail z [a] q ≤ 1 := by
  by_cases h : gridRadius z q ≤ a.radius <;> simp [gridTail, radiusTail, h]

private lemma coverList_get_perm (A : List (CoverBall X)) :
    (coverList A.get).Perm A := by
  have hp := List.toFinset_toList (List.nodup_finRange A.length)
  rw [List.toFinset_finRange] at hp
  simpa only [coverList, ← List.ofFn_eq_map, List.ofFn_get] using hp.map A.get

private lemma tail_coverList_get {b : ℕ} (z : ℝ) (q : Fin b) (A : List (CoverBall X)) :
    gridTail z (coverList A.get) q = gridTail z A q := by
  unfold gridTail radiusTail
  rw [((coverList_get_perm A).map CoverBall.radius).countP_eq]

private lemma mem_of_mem_coverList_get {A : List (CoverBall X)} {a : CoverBall X}
    (ha : a ∈ coverList A.get) : a ∈ A :=
  (coverList_get_perm A).mem_iff.mp ha

end

private lemma spanLength_nonneg {n : ℕ} (x : Fin (n + 1) → X) : 0 ≤ spanLength x :=
  Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma lengthReal_span (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) :
    (RealTree.lengthMeasure X (span x)).toReal = spanLength x := by
  rw [length_span tree, ENNReal.toReal_ofReal (spanLength_nonneg x)]

private lemma dist_le_lengthReal (tree : TreeMetric X) {T : Set X} {a d : X}
    (hseg : RealTree.segment a d ⊆ T) (hfinite : RealTree.lengthMeasure X T ≠ ∞) :
    dist a d ≤ (RealTree.lengthMeasure X T).toReal := by
  have hm := ENNReal.toReal_mono hfinite (measure_mono hseg :
    RealTree.lengthMeasure X (RealTree.segment a d) ≤ RealTree.lengthMeasure X T)
  rwa [RealTree.lengthMeasure_segment tree.1 ((treeMetric_iff X).mp tree a d).1,
    ENNReal.toReal_ofReal dist_nonneg] at hm

private lemma span_dist_le (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {a d : X} (ha : a ∈ span x) (hd : d ∈ span x) : dist a d ≤ spanLength x := by
  rw [← lengthReal_span tree x]
  exact dist_le_lengthReal tree
    (RealTree.segment_subset_span tree.1 (fun _ _ => ((treeMetric_iff X).mp tree _ _).1) x ha hd)
    (by rw [length_span tree]; exact ENNReal.ofReal_ne_top)

private lemma exists_final_centre (tree : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {r : ℝ} (hr : 0 < spanLength x) (hlen : spanLength x ≤ 2 * r) :
    ∃ a ∈ span x, ∀ d ∈ span x, dist a d ≤ r := by
  obtain ⟨a, ha, hchild⟩ := exists_closed_child_length_centroid_span tree x
    (by rwa [lengthReal_span tree x])
  refine ⟨a, ha, fun d hd => ?_⟩
  by_cases he : d = a
  · subst d
    rw [dist_self]
    linarith
  let T := span x ∩ insert a (openTreeDirection a d)
  have hseg : RealTree.segment a d ⊆ T :=
    subset_inter
      (RealTree.segment_subset_span tree.1 (fun _ _ => ((treeMetric_iff X).mp tree _ _).1) x ha hd)
      (segment_subset_closedTreeDirection tree.1 (mem_insert _ _) (Or.inr (mem_own_treeDirection he)))
  have hfinite : RealTree.lengthMeasure X T ≠ ∞ :=
    ((measure_mono (show T ⊆ span x from inter_subset_left)).trans_lt
      (by rw [length_span tree]; exact ENNReal.ofReal_lt_top)).ne
  have hdist := dist_le_lengthReal tree hseg hfinite
  have hh := hchild d hd
  rw [lengthReal_span tree x] at hh
  linarith [show dist a d ≤ (RealTree.lengthMeasure X T).toReal from hdist]

/-- A rounded list covers the input demands and keeps the original grid and
the centre constraint. -/
def Family.Accepts {S : Set X} {n b : ℕ} {z r L : ℝ}
    (F : Family S n b z r L) (A : List (CoverBall X)) : Prop :=
  (∀ a ∈ A, a.centre ∈ S ∧ ∃ q : Fin b, a.radius = gridRadius z q) ∧
  ∀ i d, ∃ a ∈ A, a.centre ∈ span (F.sample i) ∧ dist a.centre (F.demand i d) ≤ a.radius

private def Family.restrict {S : Set X} {n b : ℕ} {z r L : ℝ}
    (F : Family S n b z r L) (s : Finset F.I)
    (v : (i : F.I) → F.Option i → ℝ) (hv : ∀ i j, 0 ≤ v i j)
    (hu : ∀ i, ∑ j, v i j = 1) : Family S n b z r L where
  I := s
  fintypeI := inferInstance
  Demand i := F.Demand i.1
  fintypeDemand _i := inferInstance
  Option i := F.Option i.1
  fintypeOption _i := inferInstance
  sample i := F.sample i.1
  demand i := F.demand i.1
  cover i := F.cover i.1
  weight i := v i.1
  subset i := F.subset i.1
  positive i := F.positive i.1
  length_le i := F.length_le i.1
  demand_mem i := F.demand_mem i.1
  centre_mem i := F.centre_mem i.1
  radius_mem i := F.radius_mem i.1
  grid i := F.grid i.1
  covers i := F.covers i.1
  normalized i := F.normalized i.1
  nonnegative i := hv i.1
  unit i := hu i.1


/-- The length-halving phase, starting with at most `Q` active distributions.
The loss uses the exact partial geometric sum of the length bounds. -/
theorem exists_length_halving_induction (tree : TreeMetric X)
    {S : Set X} {n b Q : ℕ} {z r L : ℝ} (hz : 0 < z) (hr : 0 < r)
    (hQ : 0 < Q) (hL : 0 ≤ L) (hq : ∃ q : Fin b, r = gridRadius z q)
    (h : ℕ) (hdepth : L / (2 : ℝ)^h ≤ 2 * r)
    (F : Family S n b z r L) (hcard : Fintype.card F.I ≤ Q) :
    ∃ A : List (CoverBall X), F.Accepts A ∧ ∀ q,
      gridTail z A q ≤ F.expected q + ((h : ℝ) + 1) * Q +
        (4 * (L - L / (2 : ℝ)^h) + 2 * (h : ℝ) * r) / (z * Q) := by
  classical
  have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  induction h generalizing L with
  | zero =>
    have hlen : L ≤ 2 * r := by simpa using hdepth
    choose a ha hac using fun i => exists_final_centre tree (F.sample i)
      (F.positive i) ((F.length_le i).trans hlen)
    let out := collect Finset.univ fun i => [⟨a i, r⟩]
    refine ⟨out, ⟨?_, ?_⟩, ?_⟩
    · intro A hA
      obtain ⟨i, _, hi⟩ := mem_collect.mp hA
      simp only [List.mem_singleton] at hi
      subst A
      exact ⟨F.subset i (ha i), hq⟩
    · intro i d
      exact ⟨⟨a i, r⟩, mem_collect.mpr ⟨i, Finset.mem_univ _, by simp⟩,
        ha i, hac i _ (F.demand_mem i d)⟩
    · intro q
      have hnonneg : 0 ≤ F.expected q :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (F.nonnegative i j) (Nat.cast_nonneg _)
      have htail : gridTail z out q ≤ Q := by
        rw [tail_collect]
        calc
          _ ≤ ∑ _i : F.I, (1 : ℝ) := Finset.sum_le_sum fun i _ => tail_singleton_le_one z q _
          _ ≤ Q := by simpa using (show (Fintype.card F.I : ℝ) ≤ Q by exact_mod_cast hcard)
      simpa using (htail.trans (le_add_of_nonneg_left hnonneg))
  | succ h ih =>
    let balls (i : F.I) (j : F.Option i) := (F.cover i j).get
    have hgrid : ∀ i j a, a ∈ coverList (balls i j) → ∃ q : Fin b, a.radius = gridRadius z q :=
      fun i j a ha => F.grid i j a (mem_of_mem_coverList_get ha)
    have hsum : ∀ i j, ((coverList (balls i j)).map CoverBall.radius).sum ≤ L + r := by
      intro i j
      rw [((coverList_get_perm (F.cover i j)).map CoverBall.radius).sum_eq]
      exact F.normalized i j
    have hc : ∀ i j d, ∃ t, dist (balls i j t).centre (F.demand i d) ≤ (balls i j t).radius := by
      intro i j d
      obtain ⟨a, ha, hd⟩ := F.covers i j d
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨t, hd⟩
    let round := geometricLengthHalvingRoundWithGrid tree hQ F.sample F.demand balls F.weight
      hz hr (by linarith) hcard F.positive F.length_le F.demand_mem
      (fun i j t => F.centre_mem i j _ (List.get_mem _ t))
      (fun i j t => F.radius_mem i j _ (List.get_mem _ t))
      hc F.nonnegative F.unit hgrid hsum (fun _ => 0)
    let D := round.1.1
    let C := round.2.1
    let Child := (i : F.I) × {E : Set X //
      E ∈ survivingDirectionLabels (D.centroid i) r (F.demand i)}
    let Tag (c : Child) := {d : F.Demand c.1 //
      r < dist (D.centroid c.1) (F.demand c.1 d) ∧ F.demand c.1 d ∈ c.2.1}
    have hmem (c : Child) (d : Tag c) : F.demand c.1 d.1 ∈ span (D.childSample c) := by
      rw [← D.child_span c]
      exact ⟨F.demand_mem c.1 d.1, Or.inr d.2.2⟩
    have hcent (c : Child) : D.centroid c.1 ∈ span (D.childSample c) := by
      rw [← D.child_span c]
      exact ⟨D.centroid_mem c.1, mem_insert _ _⟩
    have hsub (c : Child) : span (D.childSample c) ⊆ span (F.sample c.1) := by
      rw [← D.child_span c]
      exact inter_subset_left
    have hpos (c : Child) : 0 < spanLength (D.childSample c) := by
      obtain ⟨d, hfar, he⟩ := mem_survivingDirectionLabels.mp c.2.2
      have hd : F.demand c.1 d ∈ c.2.1 := by
        rw [he]
        exact mem_own_treeDirection (fun e => by rw [e, dist_self] at hfar; linarith)
      exact hr.trans (hfar.trans_le
        (span_dist_le tree _ (hcent c) (hmem c ⟨d, hfar, hd⟩)))
    let G : Family S n b z r (L / 2) := {
      I := C.mixed
      fintypeI := inferInstance
      Demand c := Tag c.1
      fintypeDemand c := by unfold Tag; infer_instance
      Option c := F.Option c.1.1
      fintypeOption c := inferInstance
      sample c := D.childSample c.1
      demand c d := F.demand c.1.1 d.1
      cover c := D.childCover c.1
      weight c := C.compressed c.1
      subset c := (hsub c.1).trans (F.subset c.1.1)
      positive c := hpos c.1
      length_le c := D.child_length_bound c.1
      demand_mem c := hmem c.1
      centre_mem c := D.child_centre c.1
      radius_mem c := D.child_radius c.1
      grid c := round.1.2 c.1
      covers c := D.child_cover c.1
      normalized c := D.child_normalized c.1
      nonnegative c := C.nonnegative c.1
      unit c := C.unit c.1 }
    have hscale : L / 2 / (2 : ℝ)^h = L / (2 : ℝ)^(h + 1) := by
      rw [pow_succ, div_div, mul_comm (2 : ℝ)]
    obtain ⟨A, hA, htA⟩ := ih (L := L / 2) (by positivity) (hscale.trans_le hdepth)
      G (by simpa [G] using C.card_mixed)
    let central := collect (Finset.univ : Finset F.I) fun i => [⟨D.centroid i, r⟩]
    let frozen := collect C.mixedᶜ fun c => D.childCover c (C.choice c)
    refine ⟨central ++ (frozen ++ A), ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha | ha
      · obtain ⟨i, _, hi⟩ := mem_collect.mp ha
        simp only [List.mem_singleton] at hi
        subst a
        exact ⟨F.subset i (D.centroid_mem i), hq⟩
      · obtain ⟨c, _, hc⟩ := mem_collect.mp ha
        exact ⟨F.subset c.1 (hsub c (D.child_centre c _ a hc)), round.1.2 c _ a hc⟩
      · exact hA.1 a ha
    · intro i d
      by_cases hnear : dist (D.centroid i) (F.demand i d) ≤ r
      · exact ⟨⟨D.centroid i, r⟩, List.mem_append_left _
          (mem_collect.mpr ⟨i, Finset.mem_univ _, by simp⟩), D.centroid_mem i, hnear⟩
      · have hfar := lt_of_not_ge hnear
        let E := openTreeDirection (D.centroid i) (F.demand i d)
        let c : Child := ⟨i, ⟨E, mem_survivingDirectionLabels.mpr ⟨d, hfar, rfl⟩⟩⟩
        have hne : F.demand i d ≠ D.centroid i := fun e => by
          rw [e, dist_self] at hfar
          linarith
        let d' : Tag c := ⟨d, hfar, mem_own_treeDirection hne⟩
        by_cases hm : c ∈ C.mixed
        · obtain ⟨a, ha, hac, hd⟩ := hA.2 (⟨c, hm⟩ : G.I) d'
          exact ⟨a, List.mem_append_right _ (List.mem_append_right _ ha), hsub c hac, hd⟩
        · obtain ⟨a, ha, hd⟩ := D.child_cover c (C.choice c) d'
          exact ⟨a, List.mem_append_right _ (List.mem_append_left _
            (mem_collect.mpr ⟨c, Finset.mem_compl.mpr hm, ha⟩)),
            hsub c (D.child_centre c _ a ha), hd⟩
    · intro q
      have hcentral : gridTail z central q ≤ Q := by
        rw [tail_collect]
        calc
          _ ≤ ∑ _i : F.I, (1 : ℝ) := Finset.sum_le_sum fun i _ => tail_singleton_le_one z q _
          _ ≤ Q := by simpa using (show (Fintype.card F.I : ℝ) ≤ Q by exact_mod_cast hcard)
      have hfrozen : gridTail z frozen q ≤ C.fixed q := by
        rw [tail_collect, round.2.2 q]
        exact Finset.sum_le_sum fun c _ => D.normalized_tail_le c (C.choice c) q
      have herror : C.fixed q + G.expected q ≤ F.expected q + 2 * (L + r) / (z * Q) := by
        have he := C.tail_error q
        change 0 + (C.fixed q + G.expected q) ≤
          0 + ((∑ i, ∑ j, F.weight i j * gridTail z (coverList (balls i j)) q) +
            2 * (L + r) / (z * Q)) at he
        simpa only [zero_add, balls, tail_coverList_get, Family.expected] using he
      simp only [tail_append, Nat.cast_succ]
      have htel : (4 * (L / 2 - L / 2 / (2 : ℝ)^h) + 2 * (h : ℝ) * r) / (z * Q) +
          2 * (L + r) / (z * Q) =
          (4 * (L - L / (2 : ℝ)^(h + 1)) + 2 * ((h : ℝ) + 1) * r) / (z * Q) := by
        rw [hscale, ← add_div]
        congr 1
        ring
      nlinarith only [hcentral, hfrozen, htA q, herror, htel]


omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Reduce the number of active pieces with the two-to-one compressor.
Each frozen cover is retained, and only the active subfamily is passed to the
continuation. -/
theorem exists_rounding_after_count_reduction
    {S : Set X} {n b Q : ℕ} {z r L loss : ℝ} (hz : 0 < z) (hLr : 0 < L + r)
    (hQ : 0 < Q)
    (finish : ∀ F : Family S n b z r L, Fintype.card F.I ≤ Q →
      ∃ A : List (CoverBall X), F.Accepts A ∧ ∀ q, gridTail z A q ≤ F.expected q + loss)
    (J : ℕ) (F : Family S n b z r L) (hcard : Fintype.card F.I ≤ 2^J * Q) :
    ∃ A : List (CoverBall X), F.Accepts A ∧ ∀ q,
      gridTail z A q ≤ F.expected q + loss +
        8 * (L + r) / (z * Q) * (1 - 1 / (2 : ℝ)^J) := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  induction J generalizing F with
  | zero => simpa using finish F (by simpa using hcard)
  | succ J ih =>
    let m := 2^J * Q
    have hm : 0 < m := Nat.mul_pos (by positivity) hQ
    have h2m : Fintype.card F.I ≤ 2 * m := by
      simpa only [m, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcard
    obtain ⟨v, mixed, choice, hv, hu, hmixed, _, _, hacc, htail⟩ :=
      exists_two_mul_compression hm hz hLr F.cover F.weight F.nonnegative F.unit
        F.grid F.normalized h2m
    let G := F.restrict mixed v hv hu
    obtain ⟨A, hA, htA⟩ := ih G (by simpa [G, Family.restrict, m] using hmixed)
    let frozen := collect mixedᶜ fun i => F.cover i (choice i)
    refine ⟨frozen ++ A, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨i, _, hi⟩ := mem_collect.mp ha
        exact ⟨F.subset i (F.centre_mem i _ a hi), F.grid i _ a hi⟩
      · exact hA.1 a ha
    · intro i d
      by_cases hi : i ∈ mixed
      · obtain ⟨a, ha, hac, hd⟩ := hA.2 (⟨i, hi⟩ : G.I) d
        exact ⟨a, List.mem_append_right _ ha, hac, hd⟩
      · obtain ⟨a, ha, hd⟩ := F.covers i (choice i) d
        exact ⟨a, List.mem_append_left _ (mem_collect.mpr ⟨i, Finset.mem_compl.mpr hi, ha⟩),
          F.centre_mem i _ a ha, hd⟩
    · intro q
      have hsum : (∑ i ∈ mixed, ∑ j, v i j * gridTail z (F.cover i j) q) = G.expected q := by
        rw [← mixed.sum_attach]
        rfl
      have hbound : gridTail z frozen q + G.expected q ≤ F.expected q + 4 * (L + r) / (z * m) := by
        rw [tail_collect, ← hsum, ← hacc (fun i j => gridTail z (F.cover i j) q)]
        exact htail q
      have htel : 4 * (L + r) / (z * m) +
          8 * (L + r) / (z * Q) * (1 - 1 / (2 : ℝ)^J) =
          8 * (L + r) / (z * Q) * (1 - 1 / (2 : ℝ)^(J + 1)) := by
        simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        field_simp
        ring
      rw [tail_append]
      linarith only [htA q, hbound, htel]


open BinnedBallCertificate (Trace traceCentre traceCentre_mem TaggedDemand
  transposed_weight_eq_incidence)

private lemma physical_grid (k : ℕ) (q : Fin bins) :
    gridRadius ((k : ℝ) * mesh) q = (k : ℝ) * radius q := by
  simp only [gridRadius, radius, Nat.cast_add, Nat.cast_one]
  ring

omit [CompactSpace X] in
private lemma exists_uniform_samples {S : Set X} {k : ℕ}
    (D : MeshDecomposition S k) :
    ∃ (n : ℕ) (sample : Fin D.parts.length → Fin (n + 1) → X),
      ∀ i, span (sample i) = D.parts.get i := by
  classical
  choose n x hx using fun i => exists_piece_span_succ (D.partPiece i)
  let N := ∑ i, n i
  have hn (i : Fin D.parts.length) : n i ≤ N :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  let f (i : Fin D.parts.length) (j : Fin (N + 1)) : Fin (n i + 1) :=
    if h : j.val < n i + 1 then ⟨j.val, h⟩ else 0
  have hf (i : Fin D.parts.length) (j : Fin (n i + 1)) :
      f i (Fin.castLE (Nat.succ_le_succ (hn i)) j) = j := by
    apply Fin.ext
    change (if h : j.val < n i + 1 then (⟨j.val, h⟩ : Fin (n i + 1)) else 0).val = j.val
    rw [dite_eq_left j.isLt]
  refine ⟨N, fun i j => x i (f i j), fun i => ?_⟩
  rw [hx i]
  unfold span
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, q, hpq⟩
    exact ⟨f i p, f i q, hpq⟩
  · rintro ⟨p, q, hpq⟩
    exact ⟨Fin.castLE (Nat.succ_le_succ (hn i)) p,
      Fin.castLE (Nat.succ_le_succ (hn i)) q, by simpa only [hf] using hpq⟩

private abbrev LocalColumn {S : Set X} {k : ℕ} (D : MeshDecomposition S k)
    (i : Fin D.parts.length) :=
  Σ q : Fin bins, Trace D.parts.get D.demand k radius q i

private noncomputable def columnBall {S : Set X} {k : ℕ} (D : MeshDecomposition S k)
    {i : Fin D.parts.length} (c : LocalColumn D i) : CoverBall X :=
  ⟨traceCentre c.2, (k : ℝ) * radius c.1⟩

/-- The integral choices behind the mesh mixtures, with their columns retained. -/
private theorem exists_column_mixtures {S : Set X} {k : ℕ} (D : MeshDecomposition S k)
    (tree : TreeMetric X) (hk : 0 < (k : ℝ)) (hfrac : D.FractionalCover) :
    ∃ (P : (i : Fin D.parts.length) → Finset (LocalColumn D i → ℝ))
      (choices : (i : Fin D.parts.length) → {v // v ∈ P i} → Finset (LocalColumn D i))
      (w : (i : Fin D.parts.length) → {v // v ∈ P i} → ℝ),
      (∀ i v, 0 ≤ w i v) ∧ (∀ i, ∑ v, w i v = 1) ∧
      (∀ i v x, x ∈ D.demand i → ∃ c ∈ choices i v, dist (columnBall D c).centre x ≤
        (columnBall D c).radius) ∧
      ∀ q : Fin bins, (∑ i, ∑ v, w i v *
        gridTail ((k : ℝ) * mesh) (collect (choices i v) fun c => [columnBall D c]) q) ≤
          (k : ℝ) * (outerRadius - radius q + mesh) := by
  classical
  obtain ⟨u, hu, hbudget, hcover⟩ := hfrac
  let ul (i : Fin D.parts.length) (c : LocalColumn D i) := u c.1 ⟨i, c.2⟩
  have hd (i : Fin D.parts.length) (x : X) (hx : x ∈ D.demand i) :
      1 ≤ ∑ c : LocalColumn D i, if dist x (traceCentre c.2) ≤ (k : ℝ) * radius c.1 then
        ul i c else 0 := by
    let d : TaggedDemand D.demand := ⟨i, ⟨x, hx⟩⟩
    have hh := hcover d
    rw [← transposed_weight_eq_incidence u d, Finset.sum_eq_single i] at hh
    · simpa [d, ul] using hh
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro c _
      simp [d, Ne.symm hj]
    · simp
  choose origin horigin using fun i => (D.partPiece i).1
  choose P weight hP hw hunit hdom using fun i =>
    exists_closedBall_cover_mixture tree (origin i) (D.demand i)
      (fun c : LocalColumn D i => traceCentre c.2) (fun c => (k : ℝ) * radius c.1)
      (ul i) (fun c => hu c.1 ⟨i, c.2⟩) (hd i)
  let choices (i : Fin D.parts.length) (v : {v // v ∈ P i}) := Classical.choose (hP i v.1 v.2)
  have hc (i : Fin D.parts.length) (v : {v // v ∈ P i}) :=
    Classical.choose_spec (hP i v.1 v.2)
  refine ⟨P, choices, fun i v => weight i v.1, fun i v => hw i v.1 v.2, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.univ_eq_attach (P i), Finset.sum_attach]
    exact hunit i
  · intro i v x hx
    obtain ⟨c, hmem, hdist⟩ := (hc i v).2 x hx
    exact ⟨c, hmem, by simpa only [columnBall, mem_closedBall, dist_comm] using hdist⟩
  · intro q
    have hlocal (i : Fin D.parts.length) (v : {v // v ∈ P i}) :
        gridTail ((k : ℝ) * mesh) (collect (choices i v) fun c => [columnBall D c]) q =
          ∑ c : LocalColumn D i, if q ≤ c.1 then v.1 c else 0 := by
      rw [tail_collect]
      simp_rw [gridTail, radiusTail, List.map_cons, List.map_nil, List.countP_cons,
        List.countP_nil, physical_grid, columnBall, mul_le_mul_iff_right₀ hk,
        radius_strictMono.le_iff_le]
      rw [← Finset.sum_subset (Finset.subset_univ (choices i v))]
      · apply Finset.sum_congr rfl
        intro c hmem
        have hvc : v.1 c = 1 := by
          have hv := congrFun (hc i v).1 c
          change v.1 c = (if c ∈ choices i v then 1 else 0) at hv
          rwa [ite_eq_left hmem] at hv
        by_cases hq : q ≤ c.1 <;> simp [hq, hvc]
      · intro c _ hmem
        have hvc : v.1 c = 0 := by
          have hv := congrFun (hc i v).1 c
          change v.1 c = (if c ∈ choices i v then 1 else 0) at hv
          rwa [ite_eq_right hmem] at hv
        simp [hvc]
    have hb (i : Fin D.parts.length) :
        (∑ v : {v // v ∈ P i}, weight i v.1 *
          gridTail ((k : ℝ) * mesh) (collect (choices i v) fun c => [columnBall D c]) q) ≤
          ∑ c : LocalColumn D i, if q ≤ c.1 then ul i c else 0 := by
      simp only [hlocal, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro c _
      by_cases hq : q ≤ c.1
      · simp only [hq, ite_true]
        rw [Finset.univ_eq_attach (P i),
          Finset.sum_attach (P i) (fun v => weight i v * v c)]
        exact hdom i c
      · simp [hq]
    calc
      _ ≤ ∑ i, ∑ c : LocalColumn D i, if q ≤ c.1 then ul i c else 0 :=
        Finset.sum_le_sum fun i _ => hb i
      _ = ∑ q' ∈ Finset.Ici q, ∑ c, u q' c := by
        simp only [LocalColumn, Fintype.sum_sigma]
        have hI : Finset.Ici q = Finset.univ.filter (fun j => q ≤ j) := by ext j; simp
        rw [Finset.sum_comm, hI, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : q ≤ j <;> simp [ul, hj]
      _ ≤ _ := (Finset.sum_le_sum fun q' _ => hbudget q').trans (sum_tail_budgets_le k q)


omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma tail_as_bin_count {k : ℕ} (hk : 0 < (k : ℝ))
    (A : List (CoverBall X)) (bin : Fin A.length → Fin bins)
    (hbin : ∀ i, (A.get i).radius = (k : ℝ) * radius (bin i)) (q : Fin bins) :
    ((Finset.univ.filter fun i => q ≤ bin i).card : ℝ) =
      gridTail ((k : ℝ) * mesh) A q := by
  let f (i : Fin A.length) := [A.get i]
  have he : collect Finset.univ f = coverList A.get := by
    exact List.map_eq_flatMap.symm
  rw [← tail_coverList_get _ _ A, ← he, tail_collect, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hh : gridRadius ((k : ℝ) * mesh) q ≤ A[i.val].radius ↔ q ≤ bin i := by
    change gridRadius ((k : ℝ) * mesh) q ≤ (A.get i).radius ↔ q ≤ bin i
    rw [physical_grid, hbin, mul_le_mul_iff_right₀ hk, radius_strictMono.le_iff_le]
  simp [f, gridTail, radiusTail, hh]

end Burning.FixedMesh.RoundingInduction

namespace Burning.FixedMesh

open Set Metric BGW.ContinuumTrees CoverNormalization TailCountReduction RoundingInduction
open scoped BigOperators

attribute [local instance] Family.fintypeI Family.fintypeDemand Family.fintypeOption

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Simultaneous rounding of a feasible fixed-mesh fractional cover, followed
by one mesh step of enlargement and matching to the burning radii. -/
theorem MeshDecomposition.covers_of_fractionalCover
    {S : Set X} {k : ℕ} (D : MeshDecomposition S k) (h : TreeMetric X)
    (hk : minRank ≤ k) (hS : S.Nonempty) (hfrac : D.FractionalCover) : Covers S k := by
  classical
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k from lt_of_lt_of_le (by norm_num [minRank]) hk)
  let z := (k : ℝ) * mesh
  let r := (k : ℝ) * outerRadius
  let L := (k : ℝ) * (3 * pieceLength)
  have hz : 0 < z := mul_pos hkpos mesh_pos
  have hr : 0 < r := mul_pos hkpos outerRadius_pos
  have hL : 0 < L := mul_pos hkpos (by norm_num [pieceLength])
  obtain ⟨n, sample, hs⟩ := exists_uniform_samples D
  obtain ⟨P, choices, w, hw, hunit, hcover, htail⟩ := exists_column_mixtures D h hkpos hfrac
  let raw i v := collect (choices i v) fun c => [columnBall D c]
  have hraw (i : Fin D.parts.length) (v : {v // v ∈ P i}) (a : CoverBall X) (ha : a ∈ raw i v) :
      ∃ c ∈ choices i v, a = columnBall D c := by
    obtain ⟨c, hc, ha⟩ := mem_collect.mp ha
    exact ⟨c, hc, List.mem_singleton.mp ha⟩
  have hdem (i : Fin D.parts.length) : (D.demand i : Set X) ⊆ span (sample i) := by
    rw [hs i]
    exact D.demand_subset i
  have hnormalized (i : Fin D.parts.length) :
      normalizedLength (D.parts.get i) k = spanLength (sample i) / k := by
    rw [← hs i, normalizedLength, lengthReal_span h]
  have hlength (i : Fin D.parts.length) : spanLength (sample i) ≤ L := by
    have hh := D.length_upper i
    rw [hnormalized i] at hh
    simpa only [L, mul_comm] using (div_le_iff₀ hkpos).mp hh
  have hpos (i : Fin D.parts.length) : 0 < spanLength (sample i) := by
    have hh := D.length_lower i
    rw [hnormalized i] at hh
    exact (mul_pos (by norm_num [pieceLength]) hkpos).trans_le ((le_div_iff₀ hkpos).mp hh)
  have hgeom (i : Fin D.parts.length) (v : {v // v ∈ P i}) (a : CoverBall X) (ha : a ∈ raw i v) :
      a.centre ∈ span (sample i) ∧ (0 < a.radius ∧ a.radius ≤ r) ∧
        ∃ q : Fin bins, a.radius = gridRadius z q := by
    obtain ⟨c, _, rfl⟩ := hraw i v a ha
    rw [hs i]
    exact ⟨BinnedBallCertificate.traceCentre_mem c.2,
      ⟨mul_pos hkpos (radius_pos c.1), mul_le_mul_of_nonneg_left (radius_le_outerRadius c.1) hkpos.le⟩,
      c.1, (physical_grid k c.1).symm⟩
  have hnorm (i : Fin D.parts.length) (v : {v // v ∈ P i}) :=
    exists_normalized_radius_sublist h (sample i) (hdem i) (raw i v) hr
      (fun a ha => (hgeom i v a ha).1) (fun a ha => (hgeom i v a ha).2.1)
      (fun x hx => by
        obtain ⟨c, hc, hd⟩ := hcover i v x hx
        exact ⟨columnBall D c, mem_collect.mpr ⟨c, hc, by simp⟩, hd⟩)
  choose normalized hcentre hradius hcovered hsum hsub using hnorm
  have hgrid (i : Fin D.parts.length) (v : {v // v ∈ P i}) (a : CoverBall X)
      (ha : a ∈ normalized i v) : ∃ q : Fin bins, a.radius = gridRadius z q := by
    obtain ⟨old, hold, he⟩ := List.mem_map.mp ((hsub i v).subset (List.mem_map_of_mem ha))
    simpa only [← he] using (hgeom i v old hold).2.2
  let F : Family S n bins z r L := {
    I := ULift.{u} (Fin D.parts.length)
    fintypeI := inferInstance
    Demand i := {x // x ∈ D.demand i.down}
    fintypeDemand _i := inferInstance
    Option i := {v // v ∈ P i.down}
    fintypeOption _i := inferInstance
    sample i := sample i.down
    demand _i x := x.1
    cover i := normalized i.down
    weight i := w i.down
    subset i := by
      rw [hs i.down]
      exact D.assembly.subset_of_mem _ (List.get_mem _ _)
    positive i := hpos i.down
    length_le i := hlength i.down
    demand_mem i d := hdem i.down d.2
    centre_mem i := hcentre i.down
    radius_mem i := hradius i.down
    grid i := hgrid i.down
    covers i v d := hcovered i.down v d.1 d.2
    normalized i v := (hsum i.down v).trans (add_le_add (hlength i.down) le_rfl)
    nonnegative i := hw i.down
    unit i := hunit i.down }
  have hinit (q : Fin bins) : F.expected q ≤ (k : ℝ) * (outerRadius - radius q + mesh) := by
    calc
      F.expected q = ∑ i : Fin D.parts.length, ∑ v, w i v * gridTail z (normalized i v) q :=
        Equiv.sum_comp (Equiv.ulift : ULift.{u} (Fin D.parts.length) ≃ Fin D.parts.length)
          (fun i => ∑ v, w i v * gridTail z (normalized i v) q)
      _ ≤ _ := le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => by
        apply mul_le_mul_of_nonneg_left _ (hw i v)
        change (radiusTail (gridRadius z q) (normalized i v) : ℝ) ≤
          radiusTail (gridRadius z q) (raw i v)
        exact_mod_cast (hsub i v).countP_le (p := fun s => decide (gridRadius z q ≤ s))) (htail q)
  have hmax : ∃ q : Fin bins, r = gridRadius z q := by
    have hb : 0 < bins := by norm_num [bins]
    let q : Fin bins := ⟨bins - 1, by omega⟩
    refine ⟨q, ?_⟩
    change (k : ℝ) * outerRadius = gridRadius ((k : ℝ) * mesh) q
    have hq : (q.val : ℝ) + 1 = bins := by exact_mod_cast (show q.val + 1 = bins by dsimp [q]; omega)
    rw [physical_grid, radius, hq, bins_mul_mesh]
  have hdepth : L / (2 : ℝ)^51 ≤ 2 * r := by
    have he := mul_le_mul_of_nonneg_left cover_depth.1 hkpos.le
    simpa only [L, r, mul_div_assoc, mul_assoc, mul_left_comm] using he
  have hQ : 0 < activeBound := by norm_num [activeBound]
  let loss : ℝ := 52 * (activeBound : ℝ) +
    (4 * L + 102 * r) / (z * activeBound)
  have finish (G : Family S n bins z r L) (hG : Fintype.card G.I ≤ activeBound) :
      ∃ A : List (CoverBall X), G.Accepts A ∧ ∀ q, gridTail z A q ≤ G.expected q + loss := by
    obtain ⟨A, hA, ht⟩ := exists_length_halving_induction h hz hr hQ hL.le hmax 51 hdepth G hG
    refine ⟨A, hA, fun q => (ht q).trans ?_⟩
    have hdiff : 0 ≤ L / (2 : ℝ)^51 := by positivity
    have hdenom : 0 ≤ z * (activeBound : ℝ) := mul_nonneg hz.le (Nat.cast_nonneg _)
    have hdiv : (4 * (L - L / (2 : ℝ)^51) + 102 * r) / (z * activeBound) ≤
        (4 * L + 102 * r) / (z * activeBound) :=
      div_le_div_of_nonneg_right (by linarith) hdenom
    norm_num only [Nat.cast_ofNat, loss] at *
    linarith only [hdiv]
  let J := D.parts.length
  have hcard : Fintype.card F.I ≤ 2^J * activeBound := by
    change Fintype.card (ULift.{u} (Fin D.parts.length)) ≤ _
    rw [Fintype.card_ulift, Fintype.card_fin]
    exact (Nat.lt_two_pow_self (n := J)).le.trans (Nat.le_mul_of_pos_right _ hQ)
  obtain ⟨A, hA, ht⟩ := exists_rounding_after_count_reduction hz (by linarith) hQ finish J F hcard
  have herr : loss + 8 * (L + r) / (z * activeBound) = roundingError := by
    dsimp [loss, L, r, z, roundingError]
    have hmesh := mesh_pos.ne'
    have hactive : (activeBound : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
    ring
  have hbound (q : Fin bins) :
      gridTail z A q ≤ (k : ℝ) * (outerRadius - radius q + mesh) + roundingError := by
    have hnonneg : 0 ≤ 8 * (L + r) / (z * (activeBound : ℝ)) := by positivity
    have hgeom := mul_le_of_le_one_right hnonneg
      (sub_le_self 1 (by positivity : 0 ≤ 1 / (2 : ℝ)^J))
    linarith only [hinit q, ht q, herr, hgeom]
  choose bin hbin using fun i : Fin A.length => (hA.1 _ (List.get_mem A i)).2
  have hphys (i : Fin A.length) : (A.get i).radius = (k : ℝ) * radius (bin i) :=
    (hbin i).trans (physical_grid k (bin i))
  refine covers_of_rounded_net hk hS (fun i => (A.get i).centre) bin
    (fun i => (hA.1 _ (List.get_mem A i)).1) ?_ ?_
  · intro x hx
    rw [D.assembly.eq_iUnion_get] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hyx⟩ := D.demand_net i x hi
    obtain ⟨a, ha, _, hay⟩ := hA.2 (⟨i⟩ : F.I) ⟨y, hy⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨j, y, hay.trans_eq (hphys j), hyx⟩
  · intro q
    exact (tail_as_bin_count hkpos A bin hphys q).trans_le (hbound q)

end Burning.FixedMesh

/-
The geometric length-halving round for finite distributions of local covers.

The normalized child covers are accompanied by the allocated parent-ball lists.
The latter are grid-valued envelopes for the normalized lists' tail counts, and
are the lists to which the abstract simultaneous-rounding compressor applies.
-/
module

public import Burning.Explicit.RoundingIteration

@[expose] public section

namespace Burning.RoundingMarginals

open Set Metric BGW.ContinuumTrees
open scoped BigOperators ENNReal

open CoverNormalization TailCountReduction

noncomputable def coverList {X B : Type*} [Fintype B]
    (balls : B → CoverBall X) : List (CoverBall X) := by
  classical
  exact Finset.univ.toList.map balls

noncomputable def allocatedCover {X B : Type*} [Fintype B]
    (alloc : B → Option (Set X)) (E : Set X) (balls : B → CoverBall X) :
    List (CoverBall X) := by
  classical
  exact coverList fun b : {b // alloc b = some E} => balls b.1

private lemma radiusTail_eq_list_sum {X : Type*} (balls : List (CoverBall X)) (q : ℝ) :
    (radiusTail q balls : ℝ) =
      (balls.map fun a => if q ≤ a.radius then (1 : ℝ) else 0).sum := by
  induction balls with
  | nil => simp [radiusTail]
  | cons a balls ih =>
      simp only [radiusTail] at ih ⊢
      simp only [List.map_cons, List.countP_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [ih]
      by_cases h : q ≤ a.radius <;> simp [h, add_comm]

private lemma gridTail_coverList {X B : Type*} [Fintype B]
    (z : ℝ) {b : ℕ} (q : Fin b) (balls : B → CoverBall X) :
    gridTail z (coverList balls) q =
      ∑ j, if gridRadius z q ≤ (balls j).radius then (1 : ℝ) else 0 := by
  change (radiusTail (gridRadius z q) (coverList balls) : ℝ) = _
  rw [radiusTail_eq_list_sum]
  simp [coverList, List.map_map]

private lemma gridTail_allocatedCover {X B : Type*} [Fintype B]
    (alloc : B → Option (Set X)) (E : Set X) (balls : B → CoverBall X)
    (z : ℝ) {b : ℕ} (q : Fin b) :
    gridTail z (allocatedCover alloc E balls) q =
      ∑ j : {j // alloc j = some E},
        if gridRadius z q ≤ (balls j.1).radius then (1 : ℝ) else 0 := by
  classical
  rw [allocatedCover, gridTail_coverList]

lemma sum_gridTail_allocatedCover_le {X B : Type*} [Fintype B]
    (alloc : B → Option (Set X)) (labels : Finset (Set X)) (balls : B → CoverBall X)
    (z : ℝ) {b : ℕ} (q : Fin b) :
    (∑ E : {E // E ∈ labels}, gridTail z (allocatedCover alloc E.1 balls) q) ≤
      gridTail z (coverList balls) q := by
  classical
  simp only [gridTail_allocatedCover, gridTail_coverList]
  let f : B → ℝ := fun j => if gridRadius z q ≤ (balls j).radius then 1 else 0
  have hf : ∀ j, 0 ≤ f j := by intro j; dsimp [f]; split <;> norm_num
  have hsub (E : {E // E ∈ labels}) :
      (∑ j : {j // alloc j = some E.1}, f j.1) =
        ∑ j, if alloc j = some E.1 then f j else 0 := by
    calc
      (∑ j : {j // alloc j = some E.1}, f j.1) =
          ∑ j ∈ Finset.univ.subtype (fun j => alloc j = some E.1), f j := by simp
      _ = ∑ j ∈ Finset.univ.filter (fun j => alloc j = some E.1), f j :=
        Finset.sum_subtype_eq_sum_filter _
      _ = _ := by simp only [Finset.sum_filter]
  change (∑ E : {E // E ∈ labels}, ∑ j : {j // alloc j = some E.1}, f j.1) ≤ ∑ j, f j
  simp_rw [hsub]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : ∃ E : {E // E ∈ labels}, alloc j = some E.1
  · obtain ⟨E, hE⟩ := h
    rw [Finset.sum_eq_single E]
    · simp [hE]
    · intro E' hE' hne
      have hne' : alloc j ≠ some E'.1 := by
        rw [hE]
        intro heq
        apply hne
        apply Subtype.ext
        exact Option.some.inj heq.symm
      simp [hne']
    · simp
  · push Not at h
    have hz : (∑ E : {E // E ∈ labels}, if alloc j = some E.1 then f j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro E hE
      simp [h E]
    rw [hz]
    exact hf j

lemma expected_grid_radiusSum_le {I X : Type*} [Fintype I]
    {C : I → Type*} [∀ i, Fintype (C i)] {b : ℕ} {z L r : ℝ} (hz : 0 < z)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ covers i j → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((covers i j).map CoverBall.radius).sum ≤ L + r) :
    z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (covers i j) k) ≤
      (Fintype.card I : ℝ) * (L + r) := by
  have hone (i : I) (j : C i) :
      z * (∑ k : Fin b, gridTail z (covers i j) k) =
        ((covers i j).map CoverBall.radius).sum :=
    grid_tail_radiusSum hz (covers i j) (hgrid i j)
  calc
    z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (covers i j) k) =
        ∑ i, ∑ j, w i j * (z * ∑ k : Fin b, gridTail z (covers i j) k) := by
      simp only [Finset.mul_sum]
      calc
        (∑ k : Fin b, ∑ i, ∑ j, z * (w i j * gridTail z (covers i j) k)) =
            ∑ i, ∑ k : Fin b, ∑ j, z * (w i j * gridTail z (covers i j) k) :=
          Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k : Fin b, z * (w i j * gridTail z (covers i j) k) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k : Fin b, w i j * (z * gridTail z (covers i j) k) := by
          congr 1 with i
          congr 1 with j
          congr 1 with k
          ring
    _ = ∑ i, ∑ j, w i j * ((covers i j).map CoverBall.radius).sum := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hone]
    _ ≤ ∑ i, ∑ j, w i j * (L + r) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hnormalized i j) (hw i j)
    _ = (Fintype.card I : ℝ) * (L + r) := by
      calc
        (∑ i, ∑ j, w i j * (L + r)) = ∑ i, (∑ j, w i j) * (L + r) := by
          congr 1 with i
          rw [Finset.sum_mul]
        _ = (Fintype.card I : ℝ) * (L + r) := by simp [hunit, mul_add]

lemma mem_coverList {X B : Type*} [Fintype B]
    (balls : B → CoverBall X) (b : B) : balls b ∈ coverList balls := by
  classical
  simp [coverList]

/-- All geometric and distributional output of one splitting stage, before the
extreme-point compressor is applied. -/
structure LengthHalvingChildren {I X : Type*} [Fintype I] [MetricSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    {n b Q : ℕ} (sample : (i : I) → Fin (n + 1) → X)
    (demand : (i : I) → D i → X)
    (balls : (i : I) → (j : C i) → B i j → CoverBall X)
    (w : (i : I) → C i → ℝ) (L r z : ℝ) where
  centroid : I → X
  allocation : (i : I) → ((j : C i) × B i j) → Option (Set X)
  childSample : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) → Fin (n + 1) → X
  childCover : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) → C c.1 → List (CoverBall X)
  childEnvelope : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) → C c.1 → List (CoverBall X)
  centroid_mem : ∀ i, centroid i ∈ span (sample i)
  child_span : ∀ c, span (sample c.1) ∩ insert (centroid c.1) c.2.1 = span (childSample c)
  child_length : ∀ c, spanLength (childSample c) ≤ spanLength (sample c.1) / 2
  child_length_bound : ∀ c, spanLength (childSample c) ≤ L / 2
  child_centre : ∀ c j a, a ∈ childCover c j → a.centre ∈ span (childSample c)
  child_radius : ∀ c j a, a ∈ childCover c j → 0 < a.radius ∧ a.radius ≤ r
  child_cover : ∀ c j (d : {d : D c.1 //
      r < dist (centroid c.1) (demand c.1 d) ∧ demand c.1 d ∈ c.2.1}),
      ∃ a ∈ childCover c j, dist a.centre (demand c.1 d.1) ≤ a.radius
  child_normalized : ∀ c j, ((childCover c j).map CoverBall.radius).sum ≤ L / 2 + r
  envelope_grid : ∀ c j a, a ∈ childEnvelope c j → ∃ k : Fin b, a.radius = gridRadius z k
  normalized_tail_le : ∀ c j (k : Fin b),
    gridTail z (childCover c j) k ≤ gridTail z (childEnvelope c j) k
  expected_envelope_tail : ∀ (k : Fin b), (∑ c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)},
        ∑ j, w c.1 j * gridTail z (childEnvelope c j) k) ≤
      ∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k
  expected_tail : ∀ (k : Fin b), (∑ c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)},
        ∑ j, w c.1 j * gridTail z (childCover c j) k) ≤
      ∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k
  preSplit : z * (∑ k : Fin b, ∑ c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)},
        ∑ j, w c.1 j * gridTail z (childEnvelope c j) k) ≤ (Q : ℝ) * (L + r)

/-- Construct the normalized child distributions of one geometric splitting
stage.  Their option types and weights are exactly those of the parent. -/
noncomputable def lengthHalvingChildrenWithGrid {I X : Type*} [Fintype I]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    (tree : TreeMetric X) {n b Q : ℕ} (sample : (i : I) → Fin (n + 1) → X)
    (demand : (i : I) → D i → X)
    (balls : (i : I) → (j : C i) → B i j → CoverBall X)
    (w : (i : I) → C i → ℝ) {L r z : ℝ}
    (hz : 0 < z) (hr0 : 0 < r) (hLr : 0 < L + r)
    (hcard : Fintype.card I ≤ Q)
    (hpos : ∀ i, 0 < spanLength (sample i))
    (hlength : ∀ i, spanLength (sample i) ≤ L)
    (hdemands : ∀ i d, demand i d ∈ span (sample i))
    (hcentre : ∀ i j b, (balls i j b).centre ∈ span (sample i))
    (hradius : ∀ i j b, 0 < (balls i j b).radius ∧ (balls i j b).radius ≤ r)
    (hcover : ∀ i j d, ∃ b, dist (balls i j b).centre (demand i d) ≤ (balls i j b).radius)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ coverList (balls i j) → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((coverList (balls i j)).map CoverBall.radius).sum ≤ L + r) :
    {data : LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z //
      ∀ c j a, a ∈ data.childCover c j → ∃ k : Fin b, a.radius = gridRadius z k} := by
  classical
  have hspanNonneg (i : I) : 0 ≤ spanLength (sample i) :=
    Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
  have hmeasurePos (i : I) :
      0 < (RealTree.lengthMeasure X (span (sample i))).toReal := by
    rw [length_span tree, ENNReal.toReal_ofReal (hspanNonneg i)]
    exact hpos i
  have halve (i : I) := exists_geometric_halving_allocation tree (sample i)
    (hmeasurePos i) (demand i)
    (fun b : (j : C i) × B i j => (balls i b.1 b.2).centre)
    (fun b : (j : C i) × B i j => (balls i b.1 b.2).radius) hr0.le
    (fun b => (hradius i b.1 b.2).2)
  choose centroid hcentroid allocation hhalveLength hlabels hallocated hused using halve
  have childSampleExists (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) :=
    exists_span_of_mem_survivingDirectionLabels tree (sample c.1)
      (hcentroid c.1) hr0.le c.2.2
  choose childSample hchildSample using childSampleExists
  let childEnvelope : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) → C c.1 → List (CoverBall X) :=
    fun c j => allocatedCover (fun b => allocation c.1 ⟨j, b⟩) c.2.1 (balls c.1 j)
  have envelope_centre (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) (j : C c.1) :
      ∀ a ∈ childEnvelope c j, a.centre ∈ span (childSample c) := by
    intro a ha
    change a ∈ allocatedCover (fun b => allocation c.1 ⟨j, b⟩) c.2.1 (balls c.1 j) at ha
    simp only [allocatedCover, coverList, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [← hchildSample c]
    exact ⟨hcentre c.1 j b.1, Or.inr (hallocated c.1 ⟨j, b.1⟩ c.2.1 b.2)⟩
  have envelope_radius (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) (j : C c.1) :
      ∀ a ∈ childEnvelope c j, 0 < a.radius ∧ a.radius ≤ r := by
    intro a ha
    change a ∈ allocatedCover (fun b => allocation c.1 ⟨j, b⟩) c.2.1 (balls c.1 j) at ha
    simp only [allocatedCover, coverList, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at ha
    obtain ⟨b, rfl⟩ := ha
    exact hradius c.1 j b.1
  have envelope_cover (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) (j : C c.1)
      (d : {d : D c.1 // r < dist (centroid c.1) (demand c.1 d) ∧ demand c.1 d ∈ c.2.1}) :
      ∃ a ∈ childEnvelope c j, dist a.centre (demand c.1 d.1) ≤ a.radius := by
    obtain ⟨b, hb⟩ := hcover c.1 j d.1
    have hsplit := central_or_same_direction_cover (v := centroid c.1) tree.1 hr0.le
      (hradius c.1 j b).2 hb
    have hqv : demand c.1 d.1 ≠ centroid c.1 := by
      intro heq
      have hdfar := d.2.1
      rw [heq, dist_self] at hdfar
      linarith
    have hqown : demand c.1 d.1 ∈ openTreeDirection (centroid c.1) (demand c.1 d.1) :=
      mem_own_treeDirection hqv
    obtain ⟨a, ha, hEa⟩ := mem_survivingDirectionLabels.mp c.2.2
    have hdmem : demand c.1 d.1 ∈ openTreeDirection (centroid c.1) (demand c.1 a) := by
      rw [← hEa]
      exact d.2.2
    have hEown : c.2.1 = openTreeDirection (centroid c.1) (demand c.1 d.1) :=
      hEa.trans (treeDirection_eq_of_mem tree.1 hdmem)
    have hcopen : (balls c.1 j b).centre ∈ openTreeDirection (centroid c.1) (demand c.1 d.1) := by
      rcases hsplit with hcentral | hsame
      · linarith [d.2.1]
      · exact hsame.2.resolve_left (by
          intro heq
          have hd : dist (centroid c.1) (demand c.1 d.1) ≤ r := by
            calc
              dist (centroid c.1) (demand c.1 d.1) =
                  dist (balls c.1 j b).centre (demand c.1 d.1) :=
                congrArg (fun x => dist x (demand c.1 d.1)) heq.symm
              _ ≤ (balls c.1 j b).radius := hb
              _ ≤ r := (hradius c.1 j b).2
          linarith [d.2.1])
    obtain ⟨E0, hE0⟩ := (hused c.1 ⟨j, b⟩).1 ⟨d.1, d.2.1, hb⟩
    have hcE0 : (balls c.1 j b).centre ∈ E0 := hallocated c.1 ⟨j, b⟩ E0 hE0
    obtain ⟨a', ha', hE0a'⟩ := mem_survivingDirectionLabels.mp (hlabels c.1 ⟨j, b⟩ E0 hE0)
    have hE0centre : E0 = openTreeDirection (centroid c.1) (balls c.1 j b).centre := by
      apply hE0a'.trans
      apply treeDirection_eq_of_mem tree.1
      rwa [← hE0a']
    have hE0own : E0 = openTreeDirection (centroid c.1) (demand c.1 d.1) :=
      hE0centre.trans (treeDirection_eq_of_mem tree.1 hcopen).symm
    have hE0eq : E0 = c.2.1 := hE0own.trans hEown.symm
    rw [hE0eq] at hE0
    refine ⟨balls c.1 j b, ?_, hb⟩
    change balls c.1 j b ∈ allocatedCover (fun b => allocation c.1 ⟨j, b⟩) c.2.1 (balls c.1 j)
    simp only [allocatedCover]
    let b' : {b' : B c.1 j // allocation c.1 ⟨j, b'⟩ = some c.2.1} := ⟨b, hE0⟩
    exact mem_coverList (fun x => balls c.1 j x.1) b'
  let retained (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) : Set X :=
    Set.range fun d : {d : D c.1 //
      r < dist (centroid c.1) (demand c.1 d) ∧ demand c.1 d ∈ c.2.1} => demand c.1 d.1
  have normalize (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) (j : C c.1) :
      ∃ out : List (CoverBall X),
        (∀ b ∈ out, b.centre ∈ span (childSample c)) ∧
        (∀ b ∈ out, 0 < b.radius ∧ b.radius ≤ r) ∧
        (∀ x ∈ retained c, ∃ b ∈ out, dist b.centre x ≤ b.radius) ∧
        (out.map CoverBall.radius).sum ≤ spanLength (childSample c) + r ∧
        (out.map CoverBall.radius).Sublist ((childEnvelope c j).map CoverBall.radius) := by
    have hretained : retained c ⊆ span (childSample c) := by
      rintro x ⟨d, rfl⟩
      rw [← hchildSample c]
      exact ⟨hdemands c.1 d.1, Or.inr d.2.2⟩
    have hrawcover : ∀ x ∈ retained c, ∃ a ∈ childEnvelope c j,
        dist a.centre x ≤ a.radius := by
      rintro x ⟨d, rfl⟩
      exact envelope_cover c j d
    exact exists_normalized_radius_sublist tree (childSample c) hretained (childEnvelope c j)
      hr0 (envelope_centre c j) (envelope_radius c j) hrawcover
  choose childCover hchildCentre hchildRadius hchildCover hchildSum hchildTail using normalize
  have childLength (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) :
      spanLength (childSample c) ≤ spanLength (sample c.1) / 2 := by
    obtain ⟨d, hd, hEd⟩ := mem_survivingDirectionLabels.mp c.2.2
    have hbound := hhalveLength c.1 (demand c.1 d) (hdemands c.1 d)
    rw [← hEd, hchildSample c] at hbound
    calc
      spanLength (childSample c) =
          (RealTree.lengthMeasure X (span (childSample c))).toReal := by
        rw [length_span tree, ENNReal.toReal_ofReal]
        exact Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
      _ ≤ (RealTree.lengthMeasure X (span (sample c.1))).toReal / 2 := hbound
      _ = spanLength (sample c.1) / 2 := by
        rw [length_span tree, ENNReal.toReal_ofReal (hspanNonneg c.1)]
  have childLengthBound (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) :
      spanLength (childSample c) ≤ L / 2 := by
    have h := (childLength c).trans (div_le_div_of_nonneg_right (hlength c.1) (by norm_num : (0 : ℝ) ≤ 2))
    exact h
  have envelopeTail (i : I) (j : C i) (k : Fin b) :
      (∑ E : {E : Set X // E ∈ survivingDirectionLabels (centroid i) r (demand i)},
        gridTail z (childEnvelope ⟨i, E⟩ j) k) ≤ gridTail z (coverList (balls i j)) k := by
    exact sum_gridTail_allocatedCover_le
      (fun b => allocation i ⟨j, b⟩) (survivingDirectionLabels (centroid i) r (demand i))
      (balls i j) z k
  have envelopeGrid (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) (j : C c.1)
      (a : CoverBall X) (ha : a ∈ childEnvelope c j) :
      ∃ k : Fin b, a.radius = gridRadius z k := by
    change a ∈ allocatedCover (fun b => allocation c.1 ⟨j, b⟩) c.2.1 (balls c.1 j) at ha
    simp only [allocatedCover, coverList, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at ha
    obtain ⟨b, rfl⟩ := ha
    exact hgrid c.1 j (balls c.1 j b.1) (mem_coverList _ b.1)
  have normalizedTail (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)}) (j : C c.1) (k : Fin b) :
      gridTail z (childCover c j) k ≤ gridTail z (childEnvelope c j) k := by
    change (radiusTail (gridRadius z k) (childCover c j) : ℝ) ≤
      radiusTail (gridRadius z k) (childEnvelope c j)
    exact_mod_cast (hchildTail c j).countP_le (p := fun s => decide (gridRadius z k ≤ s))
  have expectedEnvelope (k : Fin b) :
      (∑ c : (i : I) × {E : Set X //
        E ∈ survivingDirectionLabels (centroid i) r (demand i)},
          ∑ j, w c.1 j * gridTail z (childEnvelope c j) k) ≤
        ∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k := by
    rw [Fintype.sum_sigma]
    change (∑ i, ∑ E : {E : Set X // E ∈ survivingDirectionLabels (centroid i) r (demand i)},
      ∑ j, w i j * gridTail z (childEnvelope ⟨i, E⟩ j) k) ≤ _
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (envelopeTail i j k) (hw i j)
  have expectedNormalized (k : Fin b) :
      (∑ c : (i : I) × {E : Set X //
        E ∈ survivingDirectionLabels (centroid i) r (demand i)},
          ∑ j, w c.1 j * gridTail z (childCover c j) k) ≤
        ∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k := by
    apply le_trans ?_ (expectedEnvelope k)
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro E hE
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (normalizedTail ⟨i, E⟩ j k) (hw i j)
  have preSplit : z * (∑ k : Fin b, ∑ c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (centroid i) r (demand i)},
        ∑ j, w c.1 j * gridTail z (childEnvelope c j) k) ≤ (Q : ℝ) * (L + r) := by
    calc
      z * (∑ k : Fin b, ∑ c : (i : I) × {E : Set X //
          E ∈ survivingDirectionLabels (centroid i) r (demand i)},
            ∑ j, w c.1 j * gridTail z (childEnvelope c j) k) ≤
          z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k) := by
        apply mul_le_mul_of_nonneg_left _ hz.le
        exact Finset.sum_le_sum fun k hk => expectedEnvelope k
      _ ≤ (Fintype.card I : ℝ) * (L + r) :=
        expected_grid_radiusSum_le hz (fun i j => coverList (balls i j)) w hw hunit hgrid hnormalized
      _ ≤ (Q : ℝ) * (L + r) := by
        apply mul_le_mul_of_nonneg_right _ hLr.le
        exact_mod_cast hcard
  refine ⟨{
    centroid := centroid
    allocation := allocation
    childSample := childSample
    childCover := childCover
    childEnvelope := childEnvelope
    centroid_mem := hcentroid
    child_span := hchildSample
    child_length := childLength
    child_length_bound := childLengthBound
    child_centre := hchildCentre
    child_radius := hchildRadius
    child_cover := ?_
    child_normalized := ?_
    envelope_grid := envelopeGrid
    normalized_tail_le := normalizedTail
    expected_envelope_tail := expectedEnvelope
    expected_tail := expectedNormalized
    preSplit := preSplit }, ?_⟩
  · intro c j d
    obtain ⟨x, hx, hdist⟩ := hchildCover c j (demand c.1 d.1) ⟨d, rfl⟩
    exact ⟨x, hx, hdist⟩
  · intro c j
    apply (hchildSum c j).trans
    linarith [childLengthBound c]
  · intro c j a ha
    obtain ⟨old, hold, heq⟩ := List.mem_map.mp
      ((hchildTail c j).subset (List.mem_map_of_mem ha))
    simpa only [← heq] using envelopeGrid c j old hold

/-- Construct the normalized child distributions of one geometric splitting
stage.  Their option types and weights are exactly those of the parent. -/
noncomputable def lengthHalvingChildren {I X : Type*} [Fintype I]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    (tree : TreeMetric X) {n b Q : ℕ} (sample : (i : I) → Fin (n + 1) → X)
    (demand : (i : I) → D i → X)
    (balls : (i : I) → (j : C i) → B i j → CoverBall X)
    (w : (i : I) → C i → ℝ) {L r z : ℝ}
    (hz : 0 < z) (hr0 : 0 < r) (hLr : 0 < L + r)
    (hcard : Fintype.card I ≤ Q)
    (hpos : ∀ i, 0 < spanLength (sample i))
    (hlength : ∀ i, spanLength (sample i) ≤ L)
    (hdemands : ∀ i d, demand i d ∈ span (sample i))
    (hcentre : ∀ i j b, (balls i j b).centre ∈ span (sample i))
    (hradius : ∀ i j b, 0 < (balls i j b).radius ∧ (balls i j b).radius ≤ r)
    (hcover : ∀ i j d, ∃ b, dist (balls i j b).centre (demand i d) ≤ (balls i j b).radius)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ coverList (balls i j) → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((coverList (balls i j)).map CoverBall.radius).sum ≤ L + r) :
    LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z :=
  (lengthHalvingChildrenWithGrid tree sample demand balls w hz hr0 hLr hcard hpos hlength
    hdemands hcentre hradius hcover hw hunit hgrid hnormalized).1

/-- The extreme-point compression of a child distribution stage.  `fixed`
is the compressor's frozen envelope count; the active sum uses the normalized
child lists and the compressed weights. -/
structure CompressedLengthHalvingChildren {I X : Type*} [Fintype I] [MetricSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    {n b Q : ℕ} {sample : (i : I) → Fin (n + 1) → X}
    {demand : (i : I) → D i → X}
    {balls : (i : I) → (j : C i) → B i j → CoverBall X}
    {w : (i : I) → C i → ℝ} {L r z : ℝ}
    (data : LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z)
    (setAside : Fin b → ℝ) where
  compressed : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (data.centroid i) r (demand i)}) → C c.1 → ℝ
  mixed : Finset ((i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (data.centroid i) r (demand i)})
  choice : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (data.centroid i) r (demand i)}) → C c.1
  fixed : Fin b → ℝ
  nonnegative : ∀ c j, 0 ≤ compressed c j
  unit : ∀ c, ∑ j, compressed c j = 1
  card_mixed : mixed.card ≤ Q
  choice_one : ∀ c, c ∉ mixed → compressed c (choice c) = 1
  choice_unique : ∀ c, c ∉ mixed → ∀ j, j ≠ choice c → compressed c j = 0
  frozen : ((c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (data.centroid i) r (demand i)}) → C c.1 → ℝ) → ℝ
  accounting : ∀ tail : (c : (i : I) × {E : Set X //
      E ∈ survivingDirectionLabels (data.centroid i) r (demand i)}) → C c.1 → ℝ,
      (∑ c, ∑ j, compressed c j * tail c j) =
        frozen tail + ∑ c ∈ mixed, ∑ j, compressed c j * tail c j
  tail_error : ∀ k : Fin b, setAside k + (fixed k +
      ∑ c : mixed, ∑ j, compressed c.1 j * gridTail z (data.childCover c.1 j) k) ≤
        setAside k + ((∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k) +
          2 * (L + r) / (z * Q))

/-- Apply the checked extreme-point compressor to the allocated grid-valued
child envelopes, then transfer its conclusion to the normalized child lists. -/
noncomputable def compressLengthHalvingChildrenWithFrozen {I X : Type*} [Fintype I] [MetricSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    {n b Q : ℕ} (hQ : 0 < Q) {sample : (i : I) → Fin (n + 1) → X}
    {demand : (i : I) → D i → X}
    {balls : (i : I) → (j : C i) → B i j → CoverBall X}
    {w : (i : I) → C i → ℝ} {L r z : ℝ}
    (hz : 0 < z) (hLr : 0 < L + r) (hw : ∀ i j, 0 ≤ w i j)
    (hunit : ∀ i, ∑ j, w i j = 1)
    (data : LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z)
    (setAside : Fin b → ℝ) :
    {result : CompressedLengthHalvingChildren data setAside // ∀ k, result.fixed k =
      (by classical exact ∑ c ∈ result.mixedᶜ, gridTail z (data.childEnvelope c (result.choice c)) k)} := by
  classical
  let parentTail : Fin b → ℝ := fun k =>
    ∑ i, ∑ j, w i j * gridTail z (coverList (balls i j)) k
  choose compressed mixed choice fixedEnvelope hnonneg hunit' hmixed
    hone hunique haccount hfixed herror using
      RoundingIteration.exists_length_halving_compression_with_frozen hQ hz hLr data.childEnvelope
        (fun c j => w c.1 j) (fun c j => hw c.1 j) (fun c => hunit c.1)
        data.preSplit parentTail setAside (fun k => data.expected_envelope_tail k)
  refine ⟨{
    compressed := compressed
    mixed := mixed
    choice := choice
    fixed := fixedEnvelope
    nonnegative := hnonneg
    unit := hunit'
    card_mixed := hmixed
    choice_one := hone
    choice_unique := hunique
    frozen := fun tail => ∑ c ∈ mixedᶜ, tail c (choice c)
    accounting := haccount
    tail_error := ?_ }, hfixed⟩
  intro k
  have hactive : (∑ c : mixed,
        ∑ j, compressed c.1 j * gridTail z (data.childCover c.1 j) k) ≤
      ∑ c : mixed, ∑ j, compressed c.1 j * gridTail z (data.childEnvelope c.1 j) k := by
    apply Finset.sum_le_sum
    intro c hc
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (data.normalized_tail_le c.1 j k) (hnonneg c.1 j)
  calc
    setAside k + (fixedEnvelope k +
        ∑ c : mixed, ∑ j, compressed c.1 j * gridTail z (data.childCover c.1 j) k) ≤
        setAside k + (fixedEnvelope k +
          ∑ c : mixed, ∑ j, compressed c.1 j * gridTail z (data.childEnvelope c.1 j) k) :=
      add_le_add le_rfl (add_le_add le_rfl hactive)
    _ ≤ setAside k + (parentTail k + 2 * (L + r) / (z * Q)) := herror k

/-- Apply the checked extreme-point compressor to the allocated grid-valued
child envelopes, then transfer its conclusion to the normalized child lists. -/
noncomputable def compressLengthHalvingChildren {I X : Type*} [Fintype I] [MetricSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    {n b Q : ℕ} (hQ : 0 < Q) {sample : (i : I) → Fin (n + 1) → X}
    {demand : (i : I) → D i → X}
    {balls : (i : I) → (j : C i) → B i j → CoverBall X}
    {w : (i : I) → C i → ℝ} {L r z : ℝ}
    (hz : 0 < z) (hLr : 0 < L + r) (hw : ∀ i j, 0 ≤ w i j)
    (hunit : ∀ i, ∑ j, w i j = 1)
    (data : LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z)
    (setAside : Fin b → ℝ) : CompressedLengthHalvingChildren data setAside :=
  (compressLengthHalvingChildrenWithFrozen hQ hz hLr hw hunit data setAside).1

/-- One complete geometric length-halving round: split at centroids, discard
centrally covered demands, normalize every retained child cover, and compress
all child distributions simultaneously. -/
noncomputable def geometricLengthHalvingRound {I X : Type*} [Fintype I]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    (tree : TreeMetric X) {n b Q : ℕ} (hQ : 0 < Q)
    (sample : (i : I) → Fin (n + 1) → X)
    (demand : (i : I) → D i → X)
    (balls : (i : I) → (j : C i) → B i j → CoverBall X)
    (w : (i : I) → C i → ℝ) {L r z : ℝ}
    (hz : 0 < z) (hr0 : 0 < r) (hLr : 0 < L + r)
    (hcard : Fintype.card I ≤ Q)
    (hpos : ∀ i, 0 < spanLength (sample i))
    (hlength : ∀ i, spanLength (sample i) ≤ L)
    (hdemands : ∀ i d, demand i d ∈ span (sample i))
    (hcentre : ∀ i j b, (balls i j b).centre ∈ span (sample i))
    (hradius : ∀ i j b, 0 < (balls i j b).radius ∧ (balls i j b).radius ≤ r)
    (hcover : ∀ i j d, ∃ b, dist (balls i j b).centre (demand i d) ≤ (balls i j b).radius)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ coverList (balls i j) → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((coverList (balls i j)).map CoverBall.radius).sum ≤ L + r)
    (setAside : Fin b → ℝ) :
    Σ data : LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z,
      CompressedLengthHalvingChildren data setAside := by
  let data := lengthHalvingChildren tree sample demand balls w hz hr0 hLr hcard hpos hlength
    hdemands hcentre hradius hcover hw hunit hgrid hnormalized
  exact ⟨data, compressLengthHalvingChildren hQ hz hLr hw hunit data setAside⟩

/-- A geometric round with grid membership and the frozen tail equation. -/
noncomputable def geometricLengthHalvingRoundWithGrid {I X : Type*} [Fintype I]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {D C : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (C i)]
    {B : (i : I) → C i → Type*} [∀ i j, Fintype (B i j)]
    (tree : TreeMetric X) {n b Q : ℕ} (hQ : 0 < Q)
    (sample : (i : I) → Fin (n + 1) → X)
    (demand : (i : I) → D i → X)
    (balls : (i : I) → (j : C i) → B i j → CoverBall X)
    (w : (i : I) → C i → ℝ) {L r z : ℝ}
    (hz : 0 < z) (hr0 : 0 < r) (hLr : 0 < L + r)
    (hcard : Fintype.card I ≤ Q)
    (hpos : ∀ i, 0 < spanLength (sample i))
    (hlength : ∀ i, spanLength (sample i) ≤ L)
    (hdemands : ∀ i d, demand i d ∈ span (sample i))
    (hcentre : ∀ i j b, (balls i j b).centre ∈ span (sample i))
    (hradius : ∀ i j b, 0 < (balls i j b).radius ∧ (balls i j b).radius ≤ r)
    (hcover : ∀ i j d, ∃ b, dist (balls i j b).centre (demand i d) ≤ (balls i j b).radius)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hgrid : ∀ i j a, a ∈ coverList (balls i j) → ∃ k : Fin b, a.radius = gridRadius z k)
    (hnormalized : ∀ i j, ((coverList (balls i j)).map CoverBall.radius).sum ≤ L + r)
    (setAside : Fin b → ℝ) :
    Σ data : {data : LengthHalvingChildren (b := b) (Q := Q) sample demand balls w L r z //
      ∀ c j a, a ∈ data.childCover c j → ∃ k : Fin b, a.radius = gridRadius z k},
      {result : CompressedLengthHalvingChildren data.1 setAside // ∀ k, result.fixed k =
        (by
          classical
          exact ∑ c ∈ result.mixedᶜ, gridTail z (data.1.childEnvelope c (result.choice c)) k)} := by
  let data := lengthHalvingChildrenWithGrid tree sample demand balls w hz hr0 hLr hcard hpos hlength
    hdemands hcentre hradius hcover hw hunit hgrid hnormalized
  exact ⟨data, compressLengthHalvingChildrenWithFrozen hQ hz hLr hw hunit data.1 setAside⟩

end Burning.RoundingMarginals

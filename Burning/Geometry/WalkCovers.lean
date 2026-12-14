module

public import Burning.Geometry.Tour
public import Mathlib.Data.Fintype.BigOperators

public section

namespace Burning

open Set Metric
open scoped BigOperators

variable {X : Type*} [MetricSpace X]

/-- A cover of the given demands with centres in the allowed set, using
only the indicated labels. -/
structure AllocatedCover {k : ℕ} (allowed demands : Set X) (labels : Finset (Fin k)) where
  centre : labels → X
  centre_mem : ∀ j, centre j ∈ allowed
  cover : ∀ x ∈ demands, ∃ j : labels, dist (centre j) x ≤ (j.val.val : ℝ) + 1 / 2

private theorem exists_ordered_time_centres {m : ℕ} (hm : 0 < m) {T : ℝ}
    (hT : 0 ≤ T) (radius : Fin m → ℝ) (hr : ∀ j, 0 ≤ radius j)
    (hlen : T ≤ ∑ j, 2 * radius j) :
    ∃ c : Fin m → ℝ, (∀ j, c j ∈ Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ j, |c j - t| ≤ radius j := by
  let front (i : ℕ) := ∑ j : Fin m, if j.val < i then 2 * radius j else 0
  have hzero : front 0 = 0 := by simp [front]
  have htotal : front m = ∑ j, 2 * radius j := by simp [front]
  have hfront (i : ℕ) : 0 ≤ front i := by
    exact Finset.sum_nonneg fun j _ => by split <;> linarith [hr j]
  have hstep (i : Fin m) : front (i.val + 1) = front i.val + 2 * radius i := by
    classical
    calc
      _ = ∑ j : Fin m, ((if j.val < i.val then 2 * radius j else 0) +
            if j = i then 2 * radius j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j.val < i.val
        · have h' : j ≠ i := fun e => (ne_of_lt h) (congrArg Fin.val e)
          simp only [ite_eq_left (show j.val < i.val + 1 from by omega), ite_eq_left h,
            ite_eq_right h', add_zero]
        · by_cases h' : j = i
          · subst j
            simp
          · have hv : j.val ≠ i.val := mt Fin.ext h'
            simp only [ite_eq_right h, ite_eq_right h',
              ite_eq_right (show ¬ j.val < i.val + 1 from by omega), add_zero]
      _ = _ := by simp [Finset.sum_add_distrib, front]
  let centre (i : Fin m) := min T (front i.val + radius i)
  refine ⟨centre, fun i => ⟨le_min hT (add_nonneg (hfront i.val) (hr i)), min_le_left _ _⟩, ?_⟩
  intro t ht
  have hin : t ≤ front ((m - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega), htotal]
    exact ht.2.trans hlen
  have hex : ∃ i : ℕ, t ≤ front (i + 1) := ⟨m - 1, hin⟩
  let j : Fin m := ⟨Nat.find hex, (Nat.find_min' hex hin).trans_lt (by omega)⟩
  have hupper : t ≤ front (j.val + 1) := Nat.find_spec hex
  have hlower : front j.val ≤ t := by
    by_cases hz : j.val = 0
    · rw [hz, hzero]
      exact ht.1
    · have hprev : ¬ t ≤ front (j.val - 1 + 1) :=
        Nat.find_min hex (show j.val - 1 < j.val from by omega)
      rw [Nat.sub_add_cancel (by omega)] at hprev
      exact (lt_of_not_ge hprev).le
  rw [hstep] at hupper
  refine ⟨j, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h : t - radius j ≤ centre j :=
      le_min (by linarith [ht.2, hr j]) (by linarith)
    linarith
  · have h : centre j ≤ front j.val + radius j := min_le_right _ _
    linarith

/-- Cut a time interval into bands of the assigned widths. The last band
may be clipped while its centre is kept within the interval. -/
theorem exists_time_centres_of_sum_widths {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : ℝ} (hT : 0 ≤ T) (radius : ι → ℝ) (hr : ∀ j, 0 ≤ radius j)
    (hlen : T ≤ ∑ j, 2 * radius j) :
    ∃ c : ι → ℝ, (∀ j, c j ∈ Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ j, |c j - t| ≤ radius j := by
  classical
  let e := Fintype.equivFin ι
  have hsum : T ≤ ∑ j, 2 * radius (e.symm j) :=
    hlen.trans_eq (Equiv.sum_comp e.symm (fun i => 2 * radius i)).symm
  obtain ⟨c, hc, hcover⟩ :=
    exists_ordered_time_centres Fintype.card_pos hT (fun j => radius (e.symm j)) (fun j => hr _) hsum
  refine ⟨c ∘ e, fun j => hc _, fun t ht => ?_⟩
  obtain ⟨j, hj⟩ := hcover t ht
  exact ⟨e.symm j, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj⟩

/-- The allocated radii cover the image of a unit-speed (or slower) walk
once their total widths reach its duration. -/
theorem allocatedCover_timedWalk {k : ℕ} {labels : Finset (Fin k)} (hne : labels.Nonempty)
    {T : ℝ} (hT : 0 ≤ T) {walk : ℝ → X} (hw : LipschitzWith 1 walk) {allowed : Set X}
    (hmap : Set.MapsTo walk (Icc 0 T) allowed)
    (hlen : T ≤ ∑ j ∈ labels, (2 * j.val + 1 : ℝ)) :
    Nonempty (AllocatedCover allowed (walk '' Icc 0 T) labels) := by
  let : Nonempty labels := hne.to_subtype
  let radius (j : labels) : ℝ := (j.val.val : ℝ) + 1 / 2
  have hsum : T ≤ ∑ j : labels, 2 * radius j := by
    rw [← Finset.sum_attach labels] at hlen
    refine hlen.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [radius]
    ring
  obtain ⟨cut, hcut, hcover⟩ :=
    exists_time_centres_of_sum_widths hT radius (fun j => by dsimp [radius]; positivity) hsum
  refine ⟨⟨walk ∘ cut, fun j => hmap (hcut j), ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨j, hj⟩ := hcover t ht
  refine ⟨j, ?_⟩
  exact (by simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hw.dist_le_mul (cut j) t :
    dist (walk (cut j)) (walk t) ≤ |cut j - t|).trans hj

namespace AllocatedCover

/-- Disjoint allocations combine into an allocation on the union of the
demands, with each label retaining its original centre. -/
noncomputable def iUnion {ι : Type*} [Fintype ι] {k : ℕ} {allowed : Set X}
    {demands : ι → Set X} {labels : ι → Finset (Fin k)}
    (hdis : Pairwise fun i j => Disjoint (labels i) (labels j))
    (parts : ∀ i, AllocatedCover allowed (demands i) (labels i)) :
    AllocatedCover allowed (⋃ i, demands i) (Finset.univ.biUnion labels) := by
  classical
  let used := Finset.univ.biUnion labels
  let assign (p : Σ i, labels i) : used :=
    ⟨p.2.val, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, p.2.property⟩⟩
  have hinj : Function.Injective assign := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hab : a.val = b.val := congrArg Subtype.val h
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hab)
    · exact (Finset.disjoint_left.mp (hdis hij) a.property
        (by simpa only [hab] using b.property)).elim
  have hsurj : Function.Surjective assign := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp j.property
    exact ⟨⟨i, ⟨j.val, hi⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective assign ⟨hinj, hsurj⟩
  let point (p : Σ i, labels i) := (parts p.1).centre p.2
  refine ⟨point ∘ e.symm, fun j => (parts (e.symm j).1).centre_mem _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := (parts i).cover x hi
  let p : Σ i, labels i := ⟨i, j⟩
  refine ⟨e p, ?_⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact hj

/-- Fill unused labels at a fixed allowed point to obtain a full cover. -/
theorem complete {k : ℕ} {allowed demands : Set X} {labels : Finset (Fin k)}
    (allocation : AllocatedCover allowed demands labels) (hne : allowed.Nonempty)
    (hcovered : allowed ⊆ demands) : Covers allowed k := by
  classical
  obtain ⟨base, hbase⟩ := hne
  let centre (j : Fin k) := if hj : j ∈ labels then allocation.centre ⟨j, hj⟩ else base
  refine ⟨centre, ?_, ?_⟩
  · intro j
    dsimp only [centre]
    split
    · exact allocation.centre_mem _
    · exact hbase
  · intro x hx
    obtain ⟨j, hj⟩ := allocation.cover x (hcovered hx)
    refine ⟨j.val, ?_⟩
    dsimp only [centre]
    rw [dite_eq_left j.property]
    exact hj

end AllocatedCover

/-- Complete several timed walks with disjoint label sets, preserving the
individual allocations. -/
theorem allocatedCover_disjoint_timedWalks {ι : Type*} [Fintype ι] {k : ℕ}
    {T : ι → ℝ} {walk : ι → ℝ → X} {labels : ι → Finset (Fin k)} {allowed : Set X}
    (hdis : Pairwise fun i j => Disjoint (labels i) (labels j))
    (hne : ∀ i, (labels i).Nonempty) (hT : ∀ i, 0 ≤ T i)
    (hw : ∀ i, LipschitzWith 1 (walk i))
    (hmap : ∀ i, Set.MapsTo (walk i) (Icc 0 (T i)) allowed)
    (hlen : ∀ i, T i ≤ ∑ j ∈ labels i, (2 * j.val + 1 : ℝ)) :
    Nonempty (AllocatedCover allowed (⋃ i, walk i '' Icc 0 (T i)) (Finset.univ.biUnion labels)) := by
  classical
  let part (i : ι) := Classical.choice (allocatedCover_timedWalk (hne i) (hT i) (hw i) (hmap i) (hlen i))
  exact ⟨AllocatedCover.iUnion hdis part⟩

/-- A family of timed walks covering the allowed set yields a cover with
all the prescribed half-integer radii. -/
theorem covers_of_disjoint_timedWalks {ι : Type*} [Fintype ι] {k : ℕ}
    {T : ι → ℝ} {walk : ι → ℝ → X} {labels : ι → Finset (Fin k)} {allowed : Set X}
    (hallowed : allowed.Nonempty) (hcovered : allowed ⊆ ⋃ i, walk i '' Icc 0 (T i))
    (hdis : Pairwise fun i j => Disjoint (labels i) (labels j))
    (hne : ∀ i, (labels i).Nonempty) (hT : ∀ i, 0 ≤ T i)
    (hw : ∀ i, LipschitzWith 1 (walk i))
    (hmap : ∀ i, Set.MapsTo (walk i) (Icc 0 (T i)) allowed)
    (hlen : ∀ i, T i ≤ ∑ j ∈ labels i, (2 * j.val + 1 : ℝ)) :
    Covers allowed k := by
  obtain ⟨allocation⟩ := allocatedCover_disjoint_timedWalks hdis hne hT hw hmap hlen
  exact allocation.complete hallowed hcovered

end Burning

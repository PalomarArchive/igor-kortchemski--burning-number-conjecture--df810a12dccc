module

public import Burning.Geometry.OriginalPrivateTrees

public section

namespace Burning.PendantExtension

open Set Metric BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)

attribute [local instance] metricSpace

variable {X ι : Type*} [MetricSpace X] (base : ι → X) (ell : ι → ℝ)

private theorem tip_facing_distance (i : ι) (hi : 0 < ell i) {z : Carrier base ell}
    (hz : z ≠ tip base ell i hi) : ∃ t₀ ∈ Ico 0 (ell i),
      ∀ t (ht : 0 < t) (ht' : t ≤ ell i), t₀ ≤ t →
        dist z (tip base ell i hi) =
          dist z (newPoint base ell i t ht ht') + dist (newPoint base ell i t ht ht') (tip base ell i hi) := by
  classical
  rcases z with z | ⟨j, ⟨u, hu, huel⟩⟩
  · refine ⟨0, ⟨le_rfl, hi⟩, fun t ht ht' _ ↦ ?_⟩
    change dist (old base ell z) (tip base ell i hi) =
      dist (old base ell z) (newPoint base ell i t ht ht') +
        dist (newPoint base ell i t ht ht') (newPoint base ell i (ell i) hi le_rfl)
    rw [dist_old_tip, dist_old_newPoint', dist_newPoint_same', abs_of_nonpos (sub_nonpos.mpr ht')]
    ring
  · by_cases hj : j = i
    · subst j
      have hu' : u < ell i := lt_of_le_of_ne huel (fun he ↦ hz (by subst u; rfl))
      refine ⟨u, ⟨hu.le, hu'⟩, fun t ht ht' hut ↦ ?_⟩
      change dist (newPoint base ell i u hu huel) (newPoint base ell i (ell i) hi le_rfl) =
        dist (newPoint base ell i u hu huel) (newPoint base ell i t ht ht') +
          dist (newPoint base ell i t ht ht') (newPoint base ell i (ell i) hi le_rfl)
      rw [dist_newPoint_same', dist_newPoint_same', dist_newPoint_same',
        abs_of_nonpos (sub_nonpos.mpr huel), abs_of_nonpos (sub_nonpos.mpr hut), abs_of_nonpos (sub_nonpos.mpr ht')]
      ring
    · refine ⟨0, ⟨le_rfl, hi⟩, fun t ht ht' _ ↦ ?_⟩
      change dist (newPoint base ell j u hu huel) (newPoint base ell i (ell i) hi le_rfl) =
        dist (newPoint base ell j u hu huel) (newPoint base ell i t ht ht') +
          dist (newPoint base ell i t ht ht') (newPoint base ell i (ell i) hi le_rfl)
      rw [dist_newPoint_ne' base ell hj, dist_newPoint_ne' base ell hj, dist_newPoint_same',
        abs_of_nonpos (sub_nonpos.mpr ht')]
      ring

/-- A positive-height pendant tip remains a leaf in every set that contains it. -/
theorem tip_mem_leaves_of_mem (i : ι) (hi : 0 < ell i) {U : Set (Carrier base ell)}
    (hu : tip base ell i hi ∈ U) : tip base ell i hi ∈ leaves U := by
  refine ⟨hu, fun a _ b _ hab ↦ ?_⟩
  by_contra! hne
  obtain ⟨u, hu, hlegA⟩ := tip_facing_distance base ell i hi hne.1.symm
  obtain ⟨v, hv, hlegB⟩ := tip_facing_distance base ell i hi hne.2.symm
  let t := (max u v + ell i) / 2
  have hmax : max u v < ell i := max_lt hu.2 hv.2
  have ht₀ : 0 < t := by dsimp [t]; linarith [le_max_left u v, hu.1]
  have ht : t < ell i := by dsimp [t]; linarith
  have hut : u ≤ t := (le_max_left u v).trans (by dsimp [t]; linarith)
  have hvt : v ≤ t := (le_max_right u v).trans (by dsimp [t]; linarith)
  let p := newPoint base ell i t ht₀ ht.le
  have hp : 0 < dist p (tip base ell i hi) := by
    change 0 < dist (newPoint base ell i t ht₀ ht.le) (newPoint base ell i (ell i) hi le_rfl)
    rw [dist_newPoint_same', abs_of_nonpos (sub_nonpos.mpr ht.le)]
    linarith
  have hA := hlegA t ht₀ ht.le hut
  have hB := hlegB t ht₀ ht.le hvt
  change dist a (tip base ell i hi) = dist a p + dist p (tip base ell i hi) at hA
  change dist b (tip base ell i hi) = dist b p + dist p (tip base ell i hi) at hB
  linarith [dist_triangle a p b, dist_comm (tip base ell i hi) b, dist_comm p b]

private def attachment : Carrier base ell → X
  | Sum.inl x => x
  | Sum.inr ⟨j, _⟩ => base j

variable [CompactSpace X] [CompactSpace (Carrier base ell)]

/-- A mark at an old leaf stays a leaf if no positive pendant is attached at
that leaf. Together with positive tips, this certifies all raised marks. -/
theorem grownMark_mem_leaves (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    {S : Set X} (hS : IsCompact S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hbase : ∀ i, base i ∈ S) (hbaseInj : Function.Injective base)
    {U : Set (Carrier base ell)} (hU : U ⊆ (old base ell '' S) ∪ ⋃ j, arm base ell j)
    (i : ι) (hmem : grownMark base ell i ∈ U) (hLeaf : ¬ 0 < ell i → base i ∈ leaves S) :
    grownMark base ell i ∈ leaves U := by
  classical
  by_cases hi : 0 < ell i
  · rw [show grownMark base ell i = tip base ell i hi by simp [grownMark, hi]] at hmem ⊢
    exact tip_mem_leaves_of_mem base ell i hi hmem
  let T := old base ell '' S
  have hT : IsCompact T := hS.image (isometry_old base ell).continuous
  have hTv := image_old_segment_closed base ell tree grown hconv
  have hTne : T.Nonempty := ⟨old base ell (base i), mem_image_of_mem _ (hbase i)⟩
  let p := treeProjection grown hT hTne hTv
  have hAttach {z : Carrier base ell} (hz : z ∈ U) : attachment base ell z ∈ S := by
    rcases z with z | ⟨j, t⟩
    · rcases hU hz with h | h
      · obtain ⟨v, hv, he⟩ := h
        have he' : v = z := Sum.inl.inj he
        exact he' ▸ hv
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        have he : z = base j := eq_base_of_old_mem_arm base ell hj
        change z ∈ S
        rw [he]
        exact hbase j
    · exact hbase j
  have hproj {z : Carrier base ell} (hz : z ∈ U) : p z = old base ell (attachment base ell z) := by
    let b := old base ell (attachment base ell z)
    have hb : b ∈ T := mem_image_of_mem _ (hAttach hz)
    have hleg (y : Carrier base ell) (hy : y ∈ T) : dist z y = dist z b + dist b y := by
      obtain ⟨v, hv, rfl⟩ := hy
      rcases z with z | ⟨j, ⟨t, ht, hte⟩⟩
      · change dist (old base ell z) (old base ell v) =
          dist (old base ell z) (old base ell z) + dist (old base ell z) (old base ell v)
        rw [dist_self, zero_add]
      · change dist (newPoint base ell j t ht hte) (old base ell v) =
          dist (newPoint base ell j t ht hte) (old base ell (base j)) + dist (old base ell (base j)) (old base ell v)
        rw [dist_newPoint_old', dist_newPoint_old', dist_old, dist_self, zero_add]
        ring
    have h := dist_eq_dist_treeProjection_add_dist grown hT hTne hTv (z := z) hb
    have h' := hleg (p z) (treeProjection_mem grown hT hTne hTv z)
    change dist z b = dist z (p z) + dist (p z) b at h
    exact dist_le_zero.mp (by linarith [dist_comm b (p z)])
  have hId : grownMark base ell i = old base ell (base i) := by simp [grownMark, hi]
  rw [hId] at hmem ⊢
  refine ⟨hmem, fun a ha b hb hz ↦ ?_⟩
  have hp := treeProjection_segment_mem grown hT hTne hTv hz
  change p (old base ell (base i)) ∈ segment (p a) (p b) at hp
  rw [hproj hmem, hproj ha, hproj hb, ← image_old_segment base ell tree grown] at hp
  obtain ⟨q, hq, hqEq⟩ := hp
  have hqEq' : q = base i := Sum.inl.inj hqEq
  rw [hqEq'] at hq
  have hbasis {z : Carrier base ell} (he : base i = attachment base ell z) :
      old base ell (base i) = z := by
    rcases z with z | ⟨j, t⟩
    · exact congrArg (old base ell) he
    · have hji : i = j := hbaseInj he
      exact (hi (hji.symm ▸ t.property.1.trans_le t.property.2)).elim
  exact ((hLeaf hi).2 _ (hAttach ha) _ (hAttach hb) hq).imp hbasis hbasis

omit [CompactSpace X] [CompactSpace (Carrier base ell)] in
/-- Covers with centres in the original embedded tree transport back to the
original metric tree by its isometry. -/
theorem covers_old_image_iff (S : Set X) (k : ℕ) : Covers (old base ell '' S) k ↔ Covers S k := by
  constructor
  · rintro ⟨c, hc, hcov⟩
    choose d hd he using hc
    refine ⟨d, hd, fun x hx ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcov (old base ell x) (mem_image_of_mem _ hx)
    rw [← he j, dist_old] at hj
    exact ⟨j, hj⟩
  · rintro ⟨c, hc, hcov⟩
    refine ⟨fun j ↦ old base ell (c j), fun j ↦ mem_image_of_mem _ (hc j), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa only [dist_old] using hcov x hx

end Burning.PendantExtension

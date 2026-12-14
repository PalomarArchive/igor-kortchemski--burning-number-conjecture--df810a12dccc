module

public import Burning.Geometry.ShallowSweep

public section

namespace Burning

open Finset Set Metric SweepOverlap

namespace ShallowSweepFamily

variable {ι : Type*} [Fintype ι] {H : ℝ} (F : ShallowSweepFamily ι H)

/-- The remaining grafts that could straddle the endpoint for some candidate. -/
@[expose] noncomputable def active (s : Finset ι) (c : ℝ) (labels : Finset ℕ) : Finset ι := by
  classical
  exact s.filter fun i => ∃ j ∈ labels, F.leftEndpoint i < c + oddWidth j ∧
    c + oddWidth j < F.rightEndpoint i

@[simp] theorem mem_active {s : Finset ι} {c : ℝ} {labels : Finset ℕ} {i : ι} :
    i ∈ F.active s c labels ↔ i ∈ s ∧
      ∃ j ∈ labels, F.leftEndpoint i < c + oddWidth j ∧ c + oddWidth j < F.rightEndpoint i := by
  classical
  simp [active]

@[expose] noncomputable def averageOverlap (s : Finset ι) (c : ℝ) (labels : Finset ℕ) (k : ℝ) : ℝ :=
  ∑ i ∈ F.active s c labels, 30 * F.height i * (F.height i + 2) / k

/-- Choosing one common label by averaging charges only the grafts that
could affect some candidate. -/
theorem exists_oddWidth_overlap_le (s : Finset ι) (c : ℝ) (labels : Finset ℕ)
    {k : ℝ} (hk : 0 < k) (hcard : k / 30 ≤ labels.card) :
    ∃ j ∈ labels, c + oddWidth j - F.correctedEndpoint s (c + oddWidth j) ≤
      F.averageOverlap s c labels k := by
  classical
  let cost := fun j => F.overlapCost s (c + oddWidth j)
  have hnonempty : labels.Nonempty := Finset.card_pos.mp (by exact_mod_cast
    (show (0 : ℝ) < labels.card from (by positivity : 0 < k / 30).trans_le hcard))
  have hbound : ∑ j ∈ labels, cost j ≤ labels.card • F.averageOverlap s c labels k := by
    change (∑ j ∈ labels, F.overlapCost s (c + oddWidth j)) ≤ _
    simp only [F.overlapCost_eq_sum_contribution]
    rw [Finset.sum_comm]
    have hactive : ∀ i ∈ s, i ∉ F.active s c labels →
        (∑ j ∈ labels, candidateContribution c (F.position i) (F.height i) (oddWidth j)) = 0 := by
      intro i hi hnot
      apply Finset.sum_eq_zero
      intro j hj
      unfold candidateContribution
      refine ite_eq_right fun hstraddle => hnot (F.mem_active.mpr ⟨hi, j, hj, hstraddle⟩)
    rw [← Finset.sum_subset (fun i hi => (F.mem_active.mp hi).1) hactive]
    simp only [averageOverlap, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ F.height i * (F.height i + 2) :=
        sum_oddWidth_candidateContribution_le _ _ _ _ (F.height_nonneg i)
      _ ≤ (labels.card : ℝ) * (30 * F.height i * (F.height i + 2) / k) := by
        have hfactor : k ≤ (labels.card : ℝ) * 30 := by linarith
        rw [← mul_div_assoc, le_div_iff₀ hk]
        calc
          F.height i * (F.height i + 2) * k ≤
              F.height i * (F.height i + 2) * ((labels.card : ℝ) * 30) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity [F.height_nonneg i])
          _ = _ := by ring
  obtain ⟨j, hj, havg⟩ := exists_cost_le_of_sum_le labels hnonempty cost _ hbound
  exact ⟨j, hj, (F.overlap_le_overlapCost _ _).trans havg⟩

end ShallowSweepFamily

namespace ShallowDiameter

variable {X ι : Type*} [MetricSpace X] [Fintype ι] {S : Set X} {D H : ℝ}

/-- A directed sweep state keeps track of remaining grafts and the occupied labels. -/
structure SweepState (ι : Type*) where
  front : ℝ
  remaining : Finset ι
  used : Finset ℕ

/-- Arithmetic and coverage facts for a sequence of diameter steps in one direction. -/
structure SweepRun (A : ShallowDiameter (ι := ι) S D H) (d k lo hi : ℝ)
    (initial final : SweepState ι) where
  labels : Finset ℕ
  centres : ℕ → X
  charged : ℕ → Finset ι
  starts : ℕ → ℝ
  overlap : ℕ → ℝ
  final_used : final.used = initial.used ∪ labels
  fresh : Disjoint initial.used labels
  lower_le_upper : initial.front ≤ final.front
  final_le_right : final.front ≤ d
  remaining_subset : final.remaining ⊆ initial.remaining
  final_left : ∀ i ∈ final.remaining, final.front ≤ A.toShallowSweepFamily.leftEndpoint i
  centres_mem : ∀ j ∈ labels, centres j ∈ S
  cover : A.remainder initial.remaining initial.front d ⊆
    (⋃ j ∈ labels, closedBall (centres j) (oddWidth j / 2)) ∪
      A.remainder final.remaining final.front d
  advance : (∑ j ∈ labels, oddWidth j) = final.front - initial.front + ∑ j ∈ labels, overlap j
  overlap_nonneg : ∀ j ∈ labels, 0 ≤ overlap j
  overlap_le_height : ∀ j ∈ labels, overlap j ≤ 2 * H
  overlap_le_average : ∀ j ∈ labels, overlap j ≤
      ∑ i ∈ charged j, 30 * A.height i * (A.height i + 2) / k
  charged_subset : ∀ j ∈ labels, charged j ⊆ initial.remaining
  charge_window : ∀ j ∈ labels, ∀ i ∈ charged j,
    A.toShallowSweepFamily.leftEndpoint i - hi < starts j ∧
      starts j < A.toShallowSweepFamily.rightEndpoint i - lo
  width_bounds : ∀ j ∈ labels, oddWidth j ∈ Icc lo hi
  start_bounds : ∀ j ∈ labels,
    initial.front ≤ starts j ∧ starts j + oddWidth j - 2 * H ≤ final.front
  starts_separated : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → lo - 2 * H ≤ |starts i - starts j|

namespace SweepRun

variable {A : ShallowDiameter (ι := ι) S D H} {d k lo hi : ℝ}

/-- Zero steps leave the starting cover and frontier unchanged. -/
def nil (origin : X) (s : SweepState ι) (hfit : s.front ≤ d)
    (hleft : ∀ i ∈ s.remaining, s.front ≤ A.toShallowSweepFamily.leftEndpoint i) :
    SweepRun A d k lo hi s s where
  labels := ∅
  centres := fun _ => origin
  charged := fun _ => ∅
  starts := fun _ => 0
  overlap := fun _ => 0
  final_used := (Finset.union_empty _).symm
  fresh := Finset.disjoint_empty_right _
  lower_le_upper := le_rfl
  final_le_right := hfit
  remaining_subset := Finset.Subset.rfl
  final_left := hleft
  centres_mem := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  cover := Set.subset_union_right
  advance := by simp
  overlap_nonneg := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  overlap_le_height := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  overlap_le_average := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  charged_subset := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  charge_window := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  width_bounds := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  start_bounds := fun _ hj => False.elim (Finset.notMem_empty _ hj)
  starts_separated := fun _ hj => False.elim (Finset.notMem_empty _ hj)

/-- Final state of one left-to-right step. -/
@[expose] noncomputable def afterStep (A : ShallowDiameter (ι := ι) S D H)
    (s : SweepState ι) (j : ℕ) : SweepState ι := by
  let u := s.front + oddWidth j
  exact ⟨A.toShallowSweepFamily.correctedEndpoint s.remaining u,
    A.toShallowSweepFamily.missed s.remaining u, insert j s.used⟩

/-- One step records its interval, ball, active grafts and label. -/
noncomputable def one (s : SweepState ι) (j : ℕ) (allowed : Finset ℕ)
    (hH : 0 ≤ H) (hfront : 0 ≤ s.front) (hback : d ≤ D)
    (hfit : s.front + oddWidth j ≤ d)
    (hleft : ∀ i ∈ s.remaining, s.front ≤ A.toShallowSweepFamily.leftEndpoint i)
    (hfresh : j ∉ s.used) (hwidth : ∀ i ∈ allowed, oddWidth i ∈ Icc lo hi)
    (hj : j ∈ allowed)
    (havg : s.front + oddWidth j - (afterStep A s j).front ≤
      A.toShallowSweepFamily.averageOverlap s.remaining s.front allowed k) :
    SweepRun A d k lo hi s (afterStep A s j) := by
  let F := A.toShallowSweepFamily
  let u := s.front + oddWidth j
  let next := afterStep A s j
  have hw : 0 ≤ oddWidth j := by unfold oddWidth; positivity
  have hstep := F.sweep_step hw hH hleft
  dsimp only at hstep
  have hcover := A.remainder_subset_step hH hfront hback hw hfit hleft
  dsimp only at hcover
  refine {
    labels := {j}
    centres := fun _ => A.line ((s.front + u) / 2)
    charged := fun _ => F.active s.remaining s.front allowed
    starts := fun _ => s.front
    overlap := fun _ => u - next.front
    final_used := by simp [afterStep]
    fresh := by simpa using hfresh
    lower_le_upper := hstep.1
    final_le_right := hstep.2.1.trans hfit
    remaining_subset := F.missed_subset
    final_left := hstep.2.2.1
    centres_mem := fun _ _ => hcover.1
    cover := by simpa [next, afterStep, u] using hcover.2
    advance := by simp [next, afterStep, u]
    overlap_nonneg := fun _ _ => hstep.2.2.2.1
    overlap_le_height := fun _ _ => hstep.2.2.2.2.1
    overlap_le_average := fun _ _ => havg
    charged_subset := fun _ _ _ hi => (F.mem_active.mp hi).1
    charge_window := ?_
    width_bounds := ?_
    start_bounds := ?_
    starts_separated := ?_ }
  · intro l hl i hi
    obtain ⟨_, b, hb, hstraddle⟩ := F.mem_active.mp hi
    have hb' := hwidth b hb
    exact ⟨by linarith [hb'.2, hstraddle.1], by linarith [hb'.1, hstraddle.2]⟩
  · intro l hl
    rw [Finset.mem_singleton.mp hl]
    exact hwidth j hj
  · intro l hl
    rw [Finset.mem_singleton.mp hl]
    refine ⟨le_rfl, ?_⟩
    have h := hstep.2.2.2.2.1
    change u - next.front ≤ 2 * H at h
    dsimp only [u] at h
    linarith
  · intro i hi j' hj' hne
    exact False.elim (hne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj').symm))

open Classical in
private noncomputable def selectOnLabels {α : Type*} (labels : Finset ℕ) (p q : ℕ → α) j :=
  if j ∈ labels then p j else q j

private theorem selectOnLabels_of_mem {α : Type*} {labels : Finset ℕ} (p q : ℕ → α)
    {j : ℕ} (hj : j ∈ labels) : selectOnLabels labels p q j = p j := by
  simp [selectOnLabels, hj]

private theorem selectOnLabels_of_disjoint {α : Type*} {labels others : Finset ℕ} (p q : ℕ → α)
    (hdis : Disjoint labels others) {j : ℕ} (hj : j ∈ others) :
    selectOnLabels labels p q j = q j := by
  have hn : j ∉ labels := fun h => Finset.disjoint_left.mp hdis h hj
  simp [selectOnLabels, hn]

/-- Adjacent runs compose and preserve both the label and the overlap accounting. -/
noncomputable def append {before middle after : SweepState ι}
    (P : SweepRun A d k lo hi before middle) (Q : SweepRun A d k lo hi middle after) :
    SweepRun A d k lo hi before after := by
  classical
  have hdis : Disjoint P.labels Q.labels := Finset.disjoint_left.mpr fun j hp hq =>
    Finset.disjoint_left.mp Q.fresh (by rw [P.final_used]; exact Finset.mem_union_right _ hp) hq
  have hfresh : Disjoint before.used Q.labels := Finset.disjoint_left.mpr fun j hp hq =>
    Finset.disjoint_left.mp Q.fresh (by rw [P.final_used]; exact Finset.mem_union_left _ hp) hq
  have hsum (p q : ℕ → ℝ) :
      (∑ j ∈ P.labels ∪ Q.labels, selectOnLabels P.labels p q j) = ∑ j ∈ P.labels, p j + ∑ j ∈ Q.labels, q j := by
    rw [Finset.sum_union hdis]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ hj => selectOnLabels_of_mem _ _ hj)
      (Finset.sum_congr rfl fun _ hj => selectOnLabels_of_disjoint _ _ hdis hj)
  have hleftStart {i j : ℕ} (hi : i ∈ P.labels) (hj : j ∈ Q.labels) :
      lo - 2 * H ≤ |P.starts i - Q.starts j| := by
    have hb := (P.width_bounds i hi).1
    have hpi := (P.start_bounds i hi).2
    have hqj := (Q.start_bounds j hj).1
    have hgap : lo - 2 * H ≤ Q.starts j - P.starts i := by linarith
    have hass : Q.starts j - P.starts i = -(P.starts i - Q.starts j) := by ring
    exact hgap.trans (hass.symm ▸ neg_le_abs (P.starts i - Q.starts j))
  refine {
    labels := P.labels ∪ Q.labels
    centres := selectOnLabels P.labels P.centres Q.centres
    charged := selectOnLabels P.labels P.charged Q.charged
    starts := selectOnLabels P.labels P.starts Q.starts
    overlap := selectOnLabels P.labels P.overlap Q.overlap
    final_used := by rw [Q.final_used, P.final_used, Finset.union_assoc]
    fresh := Finset.disjoint_union_right.mpr ⟨P.fresh, hfresh⟩
    lower_le_upper := P.lower_le_upper.trans Q.lower_le_upper
    final_le_right := Q.final_le_right
    remaining_subset := Q.remaining_subset.trans P.remaining_subset
    final_left := Q.final_left
    centres_mem := ?_
    cover := ?_
    advance := ?_
    overlap_nonneg := ?_
    overlap_le_height := ?_
    overlap_le_average := ?_
    charged_subset := ?_
    charge_window := ?_
    width_bounds := ?_
    start_bounds := ?_
    starts_separated := ?_ }
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using P.centres_mem j h
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using Q.centres_mem j h
  · intro x hx
    rcases P.cover hx with hp | hm
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      obtain ⟨hj', hxj⟩ := mem_iUnion.mp hj
      exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
        ⟨Finset.mem_union_left _ hj', by simpa only [selectOnLabels_of_mem _ _ hj'] using hxj⟩⟩)
    · rcases Q.cover hm with hq | ha
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hq
        obtain ⟨hj', hxj⟩ := mem_iUnion.mp hj
        exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
          ⟨Finset.mem_union_right _ hj', by simpa only [selectOnLabels_of_disjoint _ _ hdis hj'] using hxj⟩⟩)
      · exact Or.inr ha
  · rw [Finset.sum_union hdis, hsum, P.advance, Q.advance]
    ring
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using P.overlap_nonneg j h
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using Q.overlap_nonneg j h
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using P.overlap_le_height j h
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using Q.overlap_le_height j h
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using P.overlap_le_average j h
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using Q.overlap_le_average j h
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using P.charged_subset j h
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using
        (Q.charged_subset j h).trans P.remaining_subset
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using P.charge_window j h
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using Q.charge_window j h
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact P.width_bounds _ h
    · exact Q.width_bounds _ h
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa only [selectOnLabels_of_mem _ _ h] using
        And.intro (P.start_bounds j h).1 ((P.start_bounds j h).2.trans Q.lower_le_upper)
    · simpa only [selectOnLabels_of_disjoint _ _ hdis h] using
        And.intro (P.lower_le_upper.trans (Q.start_bounds j h).1) (Q.start_bounds j h).2
  · intro i hi' j hj' hne
    rcases Finset.mem_union.mp hi' with hpi | hqi <;>
      rcases Finset.mem_union.mp hj' with hpj | hqj
    · simpa only [selectOnLabels_of_mem _ _ hpi, selectOnLabels_of_mem _ _ hpj] using P.starts_separated i hpi j hpj hne
    · simpa only [selectOnLabels_of_mem _ _ hpi, selectOnLabels_of_disjoint _ _ hdis hqj] using hleftStart hpi hqj
    · rw [selectOnLabels_of_disjoint _ _ hdis hqi, selectOnLabels_of_mem _ _ hpj, abs_sub_comm]
      exact hleftStart hpj hqi
    · simpa only [selectOnLabels_of_disjoint _ _ hdis hqi, selectOnLabels_of_disjoint _ _ hdis hqj] using Q.starts_separated i hqi j hqj hne

@[simp] theorem append_labels {before middle after : SweepState ι}
    (P : SweepRun A d k lo hi before middle) (Q : SweepRun A d k lo hi middle after) :
    (P.append Q).labels = P.labels ∪ Q.labels := by unfold append; simp

theorem append_starts_mem {before middle after : SweepState ι}
    (P : SweepRun A d k lo hi before middle) (Q : SweepRun A d k lo hi middle after)
    {window : Set ℝ} (hP : ∀ j ∈ P.labels, P.starts j ∈ window)
    (hQ : ∀ j ∈ Q.labels, Q.starts j ∈ window) :
    ∀ j ∈ (P.append Q).labels, (P.append Q).starts j ∈ window := by
  intro j hj
  change j ∈ P.labels ∪ Q.labels at hj
  change selectOnLabels P.labels P.starts Q.starts j ∈ window
  rcases Finset.mem_union.mp hj with hp | hq
  · simpa only [selectOnLabels_of_mem _ _ hp] using hP j hp
  · have hdis : Disjoint P.labels Q.labels := Finset.disjoint_left.mpr fun i hp hq =>
      Finset.disjoint_left.mp Q.fresh (by rw [P.final_used]; exact Finset.mem_union_right _ hp) hq
    simpa only [selectOnLabels_of_disjoint _ _ hdis hq] using hQ j hq

/-- A directed sweep reaches its stopping condition if each unfinished state
has a sufficiently large supply of fitting, unused labels. Each chosen ball
satisfies the averaging estimate, and every start lies in the permitted window. -/
theorem exists_run_until_stopped (s : SweepState ι) (stock : Finset ℕ)
    (window : Set ℝ) (stop : SweepState ι → Prop) (valid : SweepState ι → Prop)
    (hk : 0 < k) (hH : 0 ≤ H) (hfrom : 0 ≤ s.front) (hto : d ≤ D)
    (hfit : s.front ≤ d) (hvalid : valid s)
    (hleft : ∀ i ∈ s.remaining, s.front ≤ A.toShallowSweepFamily.leftEndpoint i)
    (hcan : ∀ (t : SweepState ι) (P : SweepRun A d k lo hi s t),
      valid t → P.labels ⊆ stock → (∀ j ∈ P.labels, P.starts j ∈ window) → ¬ stop t →
      t.front ∈ window ∧ ∃ allowed : Finset ℕ,
        allowed ⊆ stock \ t.used ∧ k / 30 ≤ allowed.card ∧
        (∀ j ∈ allowed, oddWidth j ∈ Icc lo hi ∧ t.front + oddWidth j ≤ d ∧
          valid (afterStep A t j))) :
    ∃ t, ∃ P : SweepRun A d k lo hi s t, valid t ∧ stop t ∧
      P.labels ⊆ stock ∧ ∀ j ∈ P.labels, P.starts j ∈ window := by
  classical
  have aux (n : ℕ) : ∀ t : SweepState ι, ∀ P : SweepRun A d k lo hi s t,
      (stock \ t.used).card = n → valid t → P.labels ⊆ stock →
      (∀ j ∈ P.labels, P.starts j ∈ window) →
      ∃ last, ∃ Q : SweepRun A d k lo hi s last, valid last ∧ stop last ∧
        Q.labels ⊆ stock ∧ ∀ j ∈ Q.labels, Q.starts j ∈ window := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t P hcard htvalid hstock hstarts
      by_cases hstop : stop t
      · exact ⟨t, P, htvalid, hstop, hstock, hstarts⟩
      obtain ⟨hstart, allowed, havailable, hsize, hall⟩ := hcan t P htvalid hstock hstarts hstop
      obtain ⟨j, hj, hjavg⟩ := A.toShallowSweepFamily.exists_oddWidth_overlap_le t.remaining
        t.front allowed hk hsize
      have hj' := Finset.mem_sdiff.mp (havailable hj)
      let step := one (A := A) (d := d) (lo := lo) (hi := hi) t j allowed hH
        (hfrom.trans P.lower_le_upper) hto (hall j hj).2.1 P.final_left hj'.2
        (fun i hi => (hall i hi).1) hj hjavg
      have hnext : (stock \ (afterStep A t j).used).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro i hi
          have hi' := Finset.mem_sdiff.mp hi
          exact Finset.mem_sdiff.mpr ⟨hi'.1, fun h => hi'.2 (Finset.mem_insert_of_mem h)⟩
        · intro he
          have : j ∈ stock \ (afterStep A t j).used := he.symm ▸ Finset.mem_sdiff.mpr hj'
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self _ _)
      apply ih _ hnext (afterStep A t j) (P.append step) rfl (hall j hj).2.2
      · rw [append_labels]
        exact Finset.union_subset hstock (Finset.singleton_subset_iff.mpr hj'.1)
      · exact append_starts_mem P step hstarts (fun _ _ => hstart)
  exact aux _ s (nil (A.line s.front) s hfit hleft) rfl hvalid
    (Finset.empty_subset _) (fun _ hj => False.elim (Finset.notMem_empty _ hj))

end SweepRun
end ShallowDiameter
end Burning

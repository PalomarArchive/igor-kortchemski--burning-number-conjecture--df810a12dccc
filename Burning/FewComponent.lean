module

public import Burning.FewComponentHigh
public import Burning.SweepLabels

public section

namespace Burning

open Finset Set Metric MeasureTheory BGW.ContinuumTrees SweepOverlap SweepMultiplicity SweepLabels
open ShallowDiameter ShallowDiameter.SweepRun

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
variable {S : Set X} {D H k : ℝ} {A : ShallowDiameter (ι := ι) S D H}

private structure FrontierCover (S remaining next : Set X) where
  labels : Finset ℕ
  centre : ℕ → X
  centre_mem : ∀ j ∈ labels, centre j ∈ S
  cover : remaining ⊆ (⋃ j ∈ labels, closedBall (centre j) (oddWidth j / 2)) ∪ next

namespace FrontierCover

private noncomputable def compose {S U V W : Set X}
    (P : FrontierCover S U V) (Q : FrontierCover S V W) (hd : Disjoint P.labels Q.labels) :
    FrontierCover S U W := by
  classical
  let centres (j : ℕ) := if j ∈ P.labels then P.centre j else Q.centre j
  have hr {j : ℕ} (hj : j ∈ Q.labels) : centres j = Q.centre j := by
    have hn : j ∉ P.labels := fun h => Finset.disjoint_left.mp hd h hj
    simp [centres, hn]
  refine ⟨P.labels ∪ Q.labels, centres, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hp | hq
    · simpa only [centres, ite_eq_left hp] using P.centre_mem j hp
    · simpa only [hr hq] using Q.centre_mem j hq
  · intro x hx
    rcases P.cover hx with hp | hv
    · obtain ⟨j, h⟩ := mem_iUnion.mp hp
      obtain ⟨hj, hxj⟩ := mem_iUnion.mp h
      exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_union_left _ hj,
        by simpa only [centres, ite_eq_left hj] using hxj⟩⟩)
    · rcases Q.cover hv with hq | hw
      · obtain ⟨j, h⟩ := mem_iUnion.mp hq
        obtain ⟨hj, hxj⟩ := mem_iUnion.mp h
        exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_union_right _ hj,
          by simpa only [hr hj] using hxj⟩⟩)
      · exact Or.inr hw

private def ofRun {d lo hi : ℝ} {s t : SweepState ι} (P : SweepRun A d k lo hi s t) :
    FrontierCover S (A.remainder s.remaining s.front d) (A.remainder t.remaining t.front d) :=
  ⟨P.labels, P.centres, P.centres_mem, P.cover⟩

end FrontierCover

namespace TwoHighSweeps

variable {B : ShallowDiameterBudget A} {high old : Finset ℕ} {L R : ℝ}
variable (P : TwoHighSweeps (k := k) A B high old L R)

private noncomputable def coverAfterHigh :
    FrontierCover S S (A.remainder P.rightState.remaining P.leftState.front (D - P.rightState.front)) := by
  let left := FrontierCover.ofRun P.leftRun
  have hs : A.remainder (startFront (Finset.univ : Finset ι) old).remaining (startFront (Finset.univ : Finset ι) old).front D = S :=
    B.cover
  have hmid : A.reverse.remainder P.leftState.remaining 0 (D - P.leftState.front) =
      A.remainder P.leftState.remaining P.leftState.front D := by
    simpa only [sub_self] using A.reverse_remainder P.leftState.remaining P.leftState.front D
  have hlast : A.reverse.remainder P.rightState.remaining P.rightState.front (D - P.leftState.front) =
      A.remainder P.rightState.remaining P.leftState.front (D - P.rightState.front) := by
    simpa only [sub_sub_cancel] using
      A.reverse_remainder P.rightState.remaining P.leftState.front (D - P.rightState.front)
  let right := FrontierCover.ofRun P.rightRun
  have hright : A.remainder P.leftState.remaining P.leftState.front D ⊆
      (⋃ j ∈ right.labels, closedBall (right.centre j) (oddWidth j / 2)) ∪
        A.remainder P.rightState.remaining P.leftState.front (D - P.rightState.front) := by
    have hh := right.cover
    change A.reverse.remainder P.leftState.remaining 0 (D - P.leftState.front) ⊆
      (⋃ j ∈ right.labels, closedBall (right.centre j) (oddWidth j / 2)) ∪
      A.reverse.remainder P.rightState.remaining P.rightState.front (D - P.leftState.front) at hh
    intro x hx
    rcases hh (show x ∈ A.reverse.remainder P.leftState.remaining 0 (D - P.leftState.front) by
      rwa [hmid]) with hc | hn
    · exact Or.inl hc
    · exact Or.inr (by rwa [← hlast])
  let R : FrontierCover S _ _ := ⟨right.labels, right.centre, right.centre_mem, hright⟩
  let C := left.compose R P.disjoint_runs
  refine ⟨C.labels, C.centre, C.centre_mem, fun x hx => C.cover ?_⟩
  rwa [hs]

private theorem coverAfterHigh_labels : P.coverAfterHigh.labels = P.leftRun.labels ∪ P.rightRun.labels := by
  unfold coverAfterHigh FrontierCover.compose FrontierCover.ofRun
  simp

private theorem remaining_bounds : 0 ≤ P.leftState.front ∧
    P.leftState.front ≤ D - P.rightState.front ∧ D - P.rightState.front ≤ D := by
  refine ⟨P.leftRun.lower_le_upper, ?_, ?_⟩
  · linarith [P.rightRun.final_le_right]
  · have hh : 0 ≤ P.rightState.front := P.rightRun.lower_le_upper
    linarith

private theorem remaining_padded (i : ι) (hi : i ∈ P.rightState.remaining) :
    P.leftState.front ≤ A.toShallowSweepFamily.leftEndpoint i ∧
      A.toShallowSweepFamily.rightEndpoint i ≤ D - P.rightState.front := by
  have hl := P.leftRun.final_left i (P.rightRun.remaining_subset hi)
  have hr := P.rightRun.final_left i hi
  rw [A.reverse_leftEndpoint] at hr
  exact ⟨hl, by linarith⟩

private theorem sum_widths_high :
    (∑ j ∈ P.coverAfterHigh.labels, oddWidth j) = P.leftState.front + P.rightState.front +
      (∑ j ∈ P.leftRun.labels, P.leftRun.overlap j) + ∑ j ∈ P.rightRun.labels, P.rightRun.overlap j := by
  rw [P.coverAfterHigh_labels, Finset.sum_union P.disjoint_runs, P.leftRun.advance, P.rightRun.advance]
  change P.leftState.front - 0 + _ + (P.rightState.front - 0 + _) = _
  ring

private theorem right_charge_separation (a b : ℕ) (ha : a ∈ P.rightRun.labels)
    (hb : b ∈ P.rightRun.labels) (hne : a ≠ b) : k - 2 * H ≤
      |D - P.rightRun.starts a - k - 2 * k - (D - P.rightRun.starts b - k - 2 * k)| := by
  rw [show D - P.rightRun.starts a - k - 2 * k - (D - P.rightRun.starts b - k - 2 * k) =
    P.rightRun.starts b - P.rightRun.starts a by ring, abs_sub_comm]
  exact P.rightRun.starts_separated a ha b hb hne

private theorem overlap_far (hk : (10 : ℝ)^9 ≤ k) (hH : H = k / 256)
    (hLR : L + R = 2 * D / 3) (hd : 5 * k ≤ D - P.leftState.front - P.rightState.front) :
    (∑ j ∈ P.leftRun.labels, P.leftRun.overlap j) + (∑ j ∈ P.rightRun.labels, P.rightRun.overlap j) ≤
      (∑ i, B.length i) / 3 := by
  have hk0 : 0 < k := by norm_num at hk; linarith
  have hl0 : 0 ≤ P.leftState.front := P.leftRun.lower_le_upper
  have hr0 : 0 ≤ P.rightState.front := P.rightRun.lower_le_upper
  have hleft := P.left_stop.resolve_right (by linarith)
  have hright := P.right_stop.resolve_right (by linarith)
  have hD : D - P.leftState.front - P.rightState.front ≤ D / 3 + 2 * H := by
    have hH0 : 0 ≤ H := by rw [hH]; positivity
    linarith
  have hleftEnd (a : ℕ) (ha : a ∈ P.leftRun.labels) (w : ℝ) (_ : k ≤ w) (hw : w ≤ 2 * k) :
      P.leftRun.starts a + w ≤ L + H + 2 * k := by linarith [P.left_starts a ha]
  have hrightEnd (b : ℕ) (hb : b ∈ P.rightRun.labels) (w : ℝ) (hw : k ≤ w) (_ : w ≤ 2 * k) :
      L + D / 3 - H - 2 * k ≤ D - P.rightRun.starts b - k - 2 * k + w := by
    linarith [P.right_starts b hb]
  exact (add_le_add (P.leftRun.sum_overlap_le_possibleCharges hk0 (by linarith))
    (P.rightRun.sum_right_overlap_le_possibleCharges hk0 (by linarith))).trans
    (far_two_high_sweeps_le_energy_div_three P.leftRun.labels P.rightRun.labels P.leftRun.starts
      (fun j => D - P.rightRun.starts j - k - 2 * k) A.position A.height B.length
      L D k H (D - P.leftState.front - P.rightState.front) _ hk hH A.height_nonneg A.height_le
      B.height_le_length rfl hd hD hleftEnd hrightEnd P.leftRun.starts_separated
      (fun a ha b hb hne => P.right_charge_separation a b ha hb hne))

/-- If the high sweeps leave a long middle interval, cover the rest later
by walking its diameter once and each surviving graft twice. -/
theorem exists_long_completion [CompactSpace X] {n K : ℕ} (h : TreeMetric X)
    (sample : Fin (n + 1) → X) (hS : S ⊆ span sample)
    (hk : (10 : ℝ)^9 ≤ k) (hH : H = k / 256) (hLR : L + R = 2 * D / 3)
    (hd : 5 * k ≤ D - P.leftState.front - P.rightState.front)
    (hthird : ∀ s : Finset ι, (∀ i ∈ s, L < A.position i ∧ A.position i < D - R) →
        ∑ i ∈ s, B.length i ≤ (∑ i, B.length i) / 3) :
    ∃ C : FewFinalSweep S K, C.used = P.leftRun.labels ∪ P.rightRun.labels := by
  let left := P.leftState.front
  let right := D - P.rightState.front
  let remains := P.rightState.remaining
  let residual := A.remainder remains left right
  let cost := right - left + 2 * ∑ i ∈ remains, B.length i
  have hk0 : 0 < k := by norm_num at hk; linarith
  have hH0 : 0 < H := by rw [hH]; positivity
  have ⟨hl, hlr, hr⟩ := P.remaining_bounds
  have hthird' : ∑ i ∈ remains, B.length i ≤ (∑ i, B.length i) / 3 := by
    apply hthird
    intro i hi
    have hlstop := P.left_stop.resolve_right (by linarith [show 0 ≤ P.rightState.front from
      P.rightRun.lower_le_upper])
    have hrstop := P.right_stop.resolve_right (by linarith)
    have hp := P.remaining_padded i hi
    change P.leftState.front ≤ A.position i - A.height i ∧
      A.position i + A.height i ≤ D - P.rightState.front at hp
    constructor <;> linarith [A.height_nonneg i, hp.1, hp.2]
  have hpos : ∀ i ∈ remains, A.position i ∈ Icc left right := by
    intro i hi
    have hp := P.remaining_padded i hi
    change P.leftState.front ≤ A.position i - A.height i ∧
      A.position i + A.height i ≤ D - P.rightState.front at hp
    exact ⟨by linarith [A.height_nonneg i, hp.1], by linarith [A.height_nonneg i, hp.2]⟩
  obtain ⟨walk, hwalk, himage⟩ := A.remainder_timedWalk B h sample hS
    (lengthMeasure_ne_top_of_subset_span h sample hS) hl hr hlr hpos
  have hcost : 0 < cost := by
    have hlen : 0 ≤ ∑ i ∈ remains, B.length i := Finset.sum_nonneg fun i _ =>
      (A.height_nonneg i).trans (B.height_le_length i)
    dsimp only [cost, left, right]
    linarith
  let C := P.coverAfterHigh
  refine ⟨⟨C.labels, C.centre, C.centre_mem, residual,
    A.remainder_subset_shallow_tree hl hr, cost, hcost.le, C.cover, ?_, ?_⟩,
    P.coverAfterHigh_labels⟩
  · change (∑ j ∈ P.coverAfterHigh.labels, oddWidth j) + cost ≤ _
    rw [P.sum_widths_high, B.total_length]
    have hoverlap := P.overlap_far hk hH hLR hd
    dsimp only [cost, left, right]
    linarith
  · exact Or.inl ⟨hcost, walk, hwalk, himage⟩

/-- If the high sweeps leave a short interval, apply the low band until
the entire remainder fits in one ball of width below `3k/4`. -/
theorem exists_short_completion {K : ℕ} (hk_eq : k = K)
    (hk : (10 : ℝ)^9 ≤ k) (hH : H = k / 256)
    (hd : D - P.leftState.front - P.rightState.front < 5 * k)
    (low : Finset ℕ) (hdis : Disjoint high low)
    (hwidth : ∀ j ∈ low, oddWidth j ∈ Icc (k / 2) (3 * k / 4))
    (hstock : ∀ taken : Finset ℕ, taken ⊆ low \ old → taken.card ≤ 10 →
      k / 30 ≤ (low \ (old ∪ taken)).card) :
    ∃ C : FewFinalSweep S K, ∃ lowUsed : Finset ℕ,
      C.used = (P.leftRun.labels ∪ P.rightRun.labels) ∪ lowUsed ∧
      lowUsed ⊆ low \ old ∧ lowUsed.card ≤ 10 := by
  have hk0 : 0 < k := by norm_num at hk; linarith
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  let right := D - P.rightState.front
  let s : SweepState ι := ⟨P.leftState.front, P.rightState.remaining, P.rightState.used⟩
  have hd' : right - s.front < 5 * k := by dsimp only [right, s]; linarith
  have ⟨hl, hlr, hr⟩ := P.remaining_bounds
  have hold : old ⊆ P.rightState.used := by rw [P.right_used]; exact Finset.subset_union_left
  have hfre (v : SweepState ι) (V : SweepRun A right k (k / 2) (3 * k / 4) s v)
      (hv : V.labels ⊆ low) : V.labels ⊆ low \ old := by
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨hv hj, fun hj' => Finset.disjoint_left.mp V.fresh (hold hj') hj⟩
  have hright_rem : ∀ i ∈ s.remaining, s.front ≤ A.toShallowSweepFamily.leftEndpoint i :=
    fun i hi => (P.remaining_padded i hi).1
  have hused (v : SweepState ι) (V : SweepRun A right k (k / 2) (3 * k / 4) s v) :
      low \ v.used = low \ (old ∪ V.labels) := by
    ext j
    have he : v.used = (old ∪ (P.leftRun.labels ∪ P.rightRun.labels)) ∪ V.labels := by
      calc
        v.used = P.rightState.used ∪ V.labels := V.final_used
        _ = _ := congrArg (· ∪ V.labels) P.right_used
    rw [he]
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hj, ⟨hjo, _⟩, hjv⟩
      exact ⟨hj, hjo, hjv⟩
    · rintro ⟨hj, hjo, hjv⟩
      have hn : j ∉ P.leftRun.labels ∪ P.rightRun.labels := fun hj' =>
        Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mp (P.used_subset hj')).1 hj
      exact ⟨hj, ⟨hjo, (not_or.mp (Finset.mem_union.not.mp hn))⟩, hjv⟩
  obtain ⟨v, V, hstop, _, hVstock, _⟩ :=
    exists_cutoff_run (A := A) (d := right) (target := right + 1) (margin := 3 * k / 4)
      s low hk0 hH0 le_rfl hl hr hlr hright_rem hwidth (by
        intro v V hv _ _
        rw [hused v V]
        exact hstock _ (hfre v V hv) (V.low_card_le_ten hk0 hH hd'))
  have hnonempty_interval := V.final_le_right
  have hres : right - v.front < 3 * k / 4 := hstop.resolve_left (by linarith)
  have hleft0 : 0 ≤ v.front := hl.trans V.lower_le_upper
  have hfR : ∀ i ∈ v.remaining, A.toShallowSweepFamily.rightEndpoint i ≤ right :=
    fun i hi => (P.remaining_padded i (V.remaining_subset hi)).2
  obtain ⟨z, hz, hzcover⟩ := A.remainder_subset_ball (s := v.remaining) hleft0 hr
    V.final_le_right (w := right - v.front) le_rfl V.final_left hfR
  have hdis' : Disjoint P.coverAfterHigh.labels V.labels := by
    rw [P.coverAfterHigh_labels]
    exact Finset.disjoint_left.mpr fun j hj hj' =>
      Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mp (P.used_subset hj)).1 (hVstock hj')
  let C := P.coverAfterHigh.compose (FrontierCover.ofRun V) hdis'
  have hC : C.labels = P.coverAfterHigh.labels ∪ V.labels := by
    unfold C FrontierCover.compose FrontierCover.ofRun
    simp
  refine ⟨⟨C.labels, C.centre, C.centre_mem, _, A.remainder_subset_shallow_tree hleft0 hr,
    right - v.front, sub_nonneg.mpr V.final_le_right, C.cover, ?_, ?_⟩, V.labels, ?_,
    hfre _ _ hVstock, V.low_card_le_ten hk0 hH hd'⟩
  · rw [hC, Finset.sum_union hdis', P.sum_widths_high, V.advance, B.total_length]
    have he := two_high_low_sweeps_le_energy P.leftRun.labels P.rightRun.labels V.labels
      P.leftRun.starts (fun j => D - P.rightRun.starts j - k - 2 * k) V.starts A.position
      A.height B.length k H _ hk hH A.height_nonneg A.height_le B.height_le_length rfl
      P.leftRun.starts_separated (fun a ha b hb hne => P.right_charge_separation a b ha hb hne)
      V.starts_separated
    have hL := P.leftRun.sum_overlap_le_possibleCharges hk0 (by linarith)
    have hR := P.rightRun.sum_right_overlap_le_possibleCharges hk0 (by linarith)
    have hV := V.sum_overlap_le_possibleCharges hk0 (by linarith)
    have hs := (add_le_add (add_le_add hL hR) hV).trans he
    change _ + (v.front - P.leftState.front + _) + (D - P.rightState.front - v.front) ≤ _
    linarith
  · exact Or.inr ⟨z, hz, hzcover, hk_eq ▸ hres⟩
  · change C.labels = _
    rw [hC, P.coverAfterHigh_labels]

end TwoHighSweeps

/-- Sweep one shallow component with distinct labels from the prescribed
unused high and low bands, saving a residual problem of the claimed cost. -/
theorem exists_component_sweep [CompactSpace X] {K n : ℕ} (h : TreeMetric X)
    (sample : Fin (n + 1) → X) (hS : S ⊆ span sample)
    (B : ShallowDiameterBudget A) (old : Finset ℕ)
    (hk_eq : k = K) (hk : (10 : ℝ)^9 ≤ k) (hH : H = k / 256)
    (hhighStock : ∀ taken : Finset ℕ, taken ⊆ highLabels K \ old →
      (∑ j ∈ taken, oddWidth j) ≤ 2 * D / 3 + 5 * k + 2 * H * taken.card →
      k / 30 ≤ (highLabels K \ (old ∪ taken)).card)
    (hlowStock : ∀ taken : Finset ℕ, taken ⊆ lowLabels K \ old → taken.card ≤ 10 →
      k / 30 ≤ (lowLabels K \ (old ∪ taken)).card) :
    ∃ C : FewFinalSweep S K, ∃ hi lo : Finset ℕ, C.used = hi ∪ lo ∧
      hi ⊆ highLabels K \ old ∧ lo ⊆ lowLabels K \ old ∧
      (∑ j ∈ hi, oddWidth j) ≤ 2 * D / 3 + 5 * k + 2 * H * hi.card ∧ lo.card ≤ 10 := by
  have hk0 : 0 < k := by norm_num at hk; linarith
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hHk : 2 * H ≤ k := by rw [hH]; linarith
  have hhi (j : ℕ) (hj : j ∈ highLabels K) : oddWidth j ∈ Icc k (2 * k) := by
    rw [hk_eq]
    have h := mem_highLabels.mp hj
    have hl : K ≤ 2 * j + 1 := by omega
    have hh : 2 * j + 1 ≤ 2 * K := by omega
    change (K : ℝ) ≤ 2 * (j : ℝ) + 1 ∧ 2 * (j : ℝ) + 1 ≤ 2 * (K : ℝ)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hlo (j : ℕ) (hj : j ∈ lowLabels K) : oddWidth j ∈ Icc (k / 2) (3 * k / 4) := by
    rw [hk_eq]
    exact (mem_lowLabels.mp hj).2
  have hdis : Disjoint (highLabels K) (lowLabels K) := Finset.disjoint_left.mpr fun j hh hl =>
    (not_le_of_gt (show 3 * k / 4 < k by linarith)) ((hhi j hh).1.trans (hlo j hl).2)
  obtain ⟨L, R, hL, hR, hLR, hthird⟩ := exists_light_third A.position B.length B.diameter_nonneg
    (fun i => (A.height_nonneg i).trans (B.height_le_length i))
  obtain ⟨P⟩ := exists_two_high_sweeps A B (highLabels K) old hL hR hLR hk0 hH0 hHk hhi hhighStock
  let hi := P.leftRun.labels ∪ P.rightRun.labels
  by_cases hd : 5 * k ≤ D - P.leftState.front - P.rightState.front
  · obtain ⟨C, hC⟩ := P.exists_long_completion (K := K) h sample hS hk hH hLR hd hthird
    exact ⟨C, hi, ∅, by simpa using hC, P.used_subset, Finset.empty_subset _, P.used_width_le, by simp⟩
  · obtain ⟨C, lo, hC, hlo', hcount⟩ := P.exists_short_completion hk_eq hk hH (lt_of_not_ge hd)
      (lowLabels K) hdis hlo hlowStock
    exact ⟨C, hi, lo, hC, P.used_subset, hlo', P.used_width_le, hcount⟩

end Burning

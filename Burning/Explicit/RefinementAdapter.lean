/-
The finite-list adapter for the refinement statement of §8.2.
-/
module

public import Burning.Explicit.Alternative
public import Burning.Explicit.RefinementTree

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open FixedMesh PriceCalculus
open scoped ENNReal BigOperators

universe u

namespace RefinementAdapter

open ExplicitAlternative
open RefinementTree

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private theorem sum_fin_get {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

private noncomputable def pieceOf (tree : TreeMetric X)
    {parts : List (Set X)} {σ : Fin parts.length → Measure X} {M : ℝ → ℝ}
    (hp : ∀ i, FiniteSpan (parts.get i) ∧ HasPrice (parts.get i) (σ i) M ∧
      pieceLength ≤ ExplicitAlternative.length (parts.get i) ∧
      ExplicitAlternative.length (parts.get i) ≤ 4 * pieceLength ∧
      0 ≤ BalancedRefinement.deficit (σ i) (parts.get i))
    (i : Fin parts.length) (r : X) (hr : r ∈ parts.get i) : RefinementTree.Piece X where
  carrier := parts.get i
  mass := σ i
  root := r
  root_mem := hr
  compact := by
    obtain ⟨n, sample, hs⟩ := (hp i).1
    rw [hs]
    exact RealTree.isCompact_span tree.1
      (fun a b => ((treeMetric_iff X).mp tree a b).1) sample
  mass_finite := by
    let _ : IsFiniteMeasure (σ i) := (hp i).2.1.1
    exact measure_ne_top _ _
  finiteSpan := (hp i).1
  deficit_nonneg := (hp i).2.2.2.2

private theorem exists_rootedPieces (tree : TreeMetric X)
    {parts : List (Set X)} {S : Set X} (ha : PointAssembly parts S)
    {σ : Fin parts.length → Measure X} {M : ℝ → ℝ}
    (hp : ∀ i, FiniteSpan (parts.get i) ∧ HasPrice (parts.get i) (σ i) M ∧
      pieceLength ≤ ExplicitAlternative.length (parts.get i) ∧
      ExplicitAlternative.length (parts.get i) ≤ 4 * pieceLength ∧
      0 ≤ BalancedRefinement.deficit (σ i) (parts.get i)) :
    ∃ f : Fin parts.length → RefinementTree.Piece X,
      (∀ i, (f i).carrier = parts.get i) ∧ (∀ i, (f i).mass = σ i) ∧
      ∃ r, RootedAssembly (List.ofFn f) S r := by
  induction ha with
  | @singleton P hP =>
      let r := Classical.choose hP
      have hr : r ∈ P := Classical.choose_spec hP
      let f : Fin [P].length → RefinementTree.Piece X := fun i =>
        pieceOf tree hp i r (by simpa [Fin.eq_zero i] using hr)
      refine ⟨f, fun _ => rfl, fun _ => rfl, (f 0).root, ?_⟩
      simpa [f, pieceOf, List.ofFn_succ] using RootedAssembly.singleton (f 0)
  | @adjoin parts P Q x tail hinter ih =>
      have hx : x ∈ P := by
        have hx' : x ∈ P ∩ Q := by rw [hinter]; exact mem_singleton x
        exact hx'.1
      let σtail : Fin parts.length → Measure X := fun i => σ i.succ
      have hptail : ∀ i, FiniteSpan (parts.get i) ∧ HasPrice (parts.get i) (σtail i) M ∧
          pieceLength ≤ ExplicitAlternative.length (parts.get i) ∧
          ExplicitAlternative.length (parts.get i) ≤ 4 * pieceLength ∧
          0 ≤ BalancedRefinement.deficit (σtail i) (parts.get i) := fun i => hp i.succ
      obtain ⟨f, hfc, hfm, r, hr⟩ := ih hptail
      let head : RefinementTree.Piece X := pieceOf tree hp 0 x hx
      let g : Fin (P :: parts).length → RefinementTree.Piece X :=
        Fin.cases head f
      refine ⟨g, ?_, ?_, r, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · exact hfc j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · exact hfm j
      · have hg : List.ofFn g = head :: List.ofFn f := by
          rw [List.ofFn_succ]
          rfl
        rw [hg]
        exact RootedAssembly.adjoin hr (by simpa [head, pieceOf] using hinter)


private theorem child_length_lower {p : RefinementTree.Piece X}
    (r : Refinement p) (hp : p.NeedsCut) {q : RefinementTree.Piece X}
    (hq : q ∈ r.children) : p.length / 3 ≤ q.length := by
  have hcard := r.cut_card hp
  have hsum := r.length_sum
  generalize hchildren : r.children = cs at hcard hsum hq
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hcard
  have ha := r.child_length hp a (by rw [hchildren]; simp)
  have hb := r.child_length hp b (by rw [hchildren]; simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> nlinarith

private theorem eight_lt_refineList (rule : ∀ p : RefinementTree.Piece X, Refinement p)
    {ps : List (RefinementTree.Piece X)} (h : ∀ p ∈ ps, 8 < p.length) :
    ∀ q ∈ refineList rule ps, 8 < q.length := by
  intro q hq
  obtain ⟨p, hp, hqc⟩ := List.mem_flatMap.mp hq
  by_cases hcut : p.NeedsCut
  · have hl := child_length_lower (rule p) hcut hqc
    have hp24 := hcut.2
    nlinarith
  · rw [(rule p).uncut hcut] at hqc
    have hqp : q = p := by simpa using hqc
    subst q
    exact h p hp

private theorem eight_lt_iterate (rule : ∀ p : RefinementTree.Piece X, Refinement p)
    {ps : List (RefinementTree.Piece X)} (h : ∀ p ∈ ps, 8 < p.length) (n : ℕ) :
    ∀ q ∈ iterate rule n ps, 8 < q.length := by
  induction n with
  | zero => exact h
  | succ n ih => exact eight_lt_refineList rule ih

private theorem length_le_refineList (rule : ∀ p : RefinementTree.Piece X, Refinement p)
    {ps : List (RefinementTree.Piece X)} (h : ∀ p ∈ ps, p.length ≤ 4 * pieceLength) :
    ∀ q ∈ refineList rule ps, q.length ≤ 4 * pieceLength := by
  intro q hq
  obtain ⟨p, hp, hqc⟩ := List.mem_flatMap.mp hq
  by_cases hcut : p.NeedsCut
  · have hp0 : 0 ≤ p.length := ENNReal.toReal_nonneg
    exact ((rule p).child_length hcut q hqc).trans (by nlinarith [h p hp])
  · rw [(rule p).uncut hcut] at hqc
    have hqp : q = p := by simpa using hqc
    subst q
    exact h p hp

private theorem length_le_iterate (rule : ∀ p : RefinementTree.Piece X, Refinement p)
    {ps : List (RefinementTree.Piece X)} (h : ∀ p ∈ ps, p.length ≤ 4 * pieceLength) (n : ℕ) :
    ∀ q ∈ iterate rule n ps, q.length ≤ 4 * pieceLength := by
  induction n with
  | zero => exact h
  | succ n ih => exact length_le_refineList rule ih

private theorem priced_of_specs {M : ℝ → ℝ} {p : RefinementTree.Piece X}
    {P : Set X} {σ : Measure X} (hc : p.carrier = P) (hm : p.mass = σ)
    (hp : HasPrice P σ M) : p.Priced M := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact hp.1
  · rw [hm, hc]
    apply (Measure.restrict_eq_self_of_ae_mem ?_).symm
    filter_upwards [compl_mem_ae_iff.mpr hp.2.1] with x hx
    simpa using hx
  · intro x hx s hs
    rw [hm]
    exact hp.2.2 x (hc ▸ hx) s hs

private theorem hasPrice_of_priced {M : ℝ → ℝ} {p : RefinementTree.Piece X}
    (hp : p.Priced M) : HasPrice p.carrier p.mass M := by
  refine ⟨hp.1, ?_, hp.2.2⟩
  rw [hp.2.1, Measure.restrict_apply p.compact.isClosed.measurableSet.compl]
  simp


private def mapIndex (qs : List (RefinementTree.Piece X)) :
    Fin (qs.map Piece.carrier).length ≃ Fin qs.length :=
  finCongr (List.length_map (as := qs) (f := Piece.carrier))

private noncomputable def massAfter (qs : List (RefinementTree.Piece X))
    (i : Fin (qs.map Piece.carrier).length) : Measure X :=
  (qs.get (mapIndex qs i)).mass

private theorem get_map_carrier (qs : List (RefinementTree.Piece X))
    (i : Fin (qs.map Piece.carrier).length) :
    (qs.map Piece.carrier).get i = (qs.get (mapIndex qs i)).carrier := by
  simp [mapIndex]

private theorem massAfter_deficit (qs : List (RefinementTree.Piece X))
    (i : Fin (qs.map Piece.carrier).length) :
    BalancedRefinement.deficit (massAfter qs i) ((qs.map Piece.carrier).get i) =
      (qs.get (mapIndex qs i)).deficit := by
  rw [get_map_carrier]
  rfl

private theorem sum_mapIndex (qs : List (RefinementTree.Piece X)) (F : RefinementTree.Piece X → ℝ) :
    (∑ i, F (qs.get (mapIndex qs i))) = ∑ i, F (qs.get i) :=
  Fintype.sum_equiv (mapIndex qs) _ _ (fun _ => rfl)

/-- Section 8.2: refine a finite assembly while retaining one typical piece. -/
theorem refinementInput_aux : RefinementInput.{u} := by
  intro X _ _ _ _ S k parts σ M tree hk hM ha hp hcount hOuter hdef
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨f, hfc, hfm, r, hr⟩ := exists_rootedPieces tree ha hp
  let ps : List (RefinementTree.Piece X) := List.ofFn f
  have ps_length : ps.length = parts.length := by simp [ps]
  have hinitLower : ∀ p ∈ ps, 8 < p.length := by
    simp only [ps, List.forall_mem_ofFn_iff]
    intro i
    change 8 < (RealTree.lengthMeasure X (f i).carrier).toReal
    rw [hfc i]
    exact (by norm_num [pieceLength] : (8 : ℝ) < pieceLength).trans_le (hp i).2.2.1
  have hinitUpper : ∀ p ∈ ps, p.length ≤ 4 * pieceLength := by
    simp only [ps, List.forall_mem_ofFn_iff]
    intro i
    change (RealTree.lengthMeasure X (f i).carrier).toReal ≤ 4 * pieceLength
    rw [hfc i]
    exact (hp i).2.2.2.1
  have hsum0 : RefinementTree.totalDeficit ps ≤ 14 * mesh * k := by
    rw [show RefinementTree.totalDeficit ps =
      ∑ i, BalancedRefinement.deficit (σ i) (parts.get i) by
        simp only [RefinementTree.totalDeficit, ps, List.map_ofFn, List.sum_ofFn,
          Function.comp_def]
        apply Finset.sum_congr rfl
        intro i _
        change BalancedRefinement.deficit (f i).mass (f i).carrier = _
        rw [hfm i, hfc i]]
    exact hdef
  have htotal : (1 - 13 * mesh) * k ≤ ∑ i, ExplicitAlternative.length (parts.get i) := by
    apply hOuter.trans
    apply Finset.sum_le_sum
    intro i _
    have hl : 0 ≤ ExplicitAlternative.length (parts.get i) := ENNReal.toReal_nonneg
    have hr : 0 ≤ 1 - outerRadius := by linarith [outerRadius_lt_one]
    nlinarith [mul_nonneg hr hl]
  obtain ⟨j, hj⟩ := FixedMesh.exists_initial_typical
    (fun i => ExplicitAlternative.length (parts.get i))
    (fun i => BalancedRefinement.deficit (σ i) (parts.get i)) hkR
    (fun i => (hp i).2.2.2.2) hdef (fun i => (hp i).2.2.2.1) htotal
  let p₀ := f j
  have hp₀ : p₀ ∈ ps := by simp [ps, p₀]
  have htyp₀ : p₀.deficit ≤ typicalDeficit := by
    change BalancedRefinement.deficit (f j).mass (f j).carrier ≤ typicalDeficit
    rw [hfm j, hfc j]
    exact hj
  have hprice0 : ∀ p ∈ ps, p.Priced M := by
    simp only [ps, List.forall_mem_ofFn_iff]
    intro i
    exact priced_of_specs (hfc i) (hfm i) (hp i).2.1
  let rule := EightySevenPrice.rule tree hM.1 hM.2.2
  let qs := iterate rule 87 ps
  have hmain := RefinementTreeProofs.eightySeven_refinement_of_price
    tree hM.1 hM.2.2 hkR hr hsum0 hinitUpper (by simpa [ps_length] using hcount)
    hp₀ htyp₀ hprice0
  change PointAssembly (qs.map Piece.carrier) S ∧
    RefinementTree.totalLength qs = RefinementTree.totalLength ps ∧
    RefinementTree.totalDeficit qs ≤ 14 * mesh * k ∧ p₀ ∈ qs ∧
    (qs.length : ℝ) < 7 * shortCoreScale * k ∧
    (∀ q ∈ qs, typicalDeficit < q.deficit → q.length ≤ 24) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin qs.length =>
      typicalDeficit < (qs.get i).deficit), (qs.get i).length) <
        2 * shortCoreScale * k ∧
    (∀ q ∈ qs, q.Priced M) ∧
    (∀ q ∈ qs, ∃ p ∈ ps, q.carrier ⊆ p.carrier ∧ q.mass = p.mass.restrict q.carrier) at hmain
  rcases hmain with ⟨hassembly, hlength, hfinaldef, hmem, _, hbad, hbadSum,
    hprice, horigin⟩
  let refined := qs.map Piece.carrier
  let ν := massAfter qs
  refine ⟨refined, ν, hassembly, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hqmem : qs.get (mapIndex qs i) ∈ qs := List.get_mem _ _
    have hget : refined.get i = (qs.get (mapIndex qs i)).carrier := get_map_carrier qs i
    have hν : ν i = (qs.get (mapIndex qs i)).mass := rfl
    rw [hget, hν]
    exact ⟨(qs.get (mapIndex qs i)).finiteSpan,
      hasPrice_of_priced (hprice _ hqmem),
      eight_lt_iterate rule hinitLower 87 _ hqmem,
      length_le_iterate rule hinitUpper 87 _ hqmem, (qs.get (mapIndex qs i)).nonneg⟩
  · intro i
    obtain ⟨p, hpps, hsub, hm⟩ := horigin (qs.get (mapIndex qs i)) (List.get_mem _ _)
    obtain ⟨jp, hjp⟩ := List.mem_iff_get.mp hpps
    let j := Fin.cast ps_length jp
    have hpj : p = f j := by
      rw [← hjp]
      simp only [ps, j, List.get_ofFn]
    have hget : refined.get i = (qs.get (mapIndex qs i)).carrier := by
      exact get_map_carrier qs i
    have hν : ν i = (qs.get (mapIndex qs i)).mass := rfl
    rw [hpj, hfc j] at hsub
    refine ⟨j, ?_, ?_⟩
    · rw [hget]
      exact hsub
    · rw [hν, hget, hm, hpj, hfm j]
  · calc
      (∑ i, ExplicitAlternative.length (refined.get i)) =
          ∑ i, (qs.get i).length := by
        change (∑ i, ExplicitAlternative.length ((qs.map Piece.carrier).get i)) = _
        have heq (i : Fin (qs.map Piece.carrier).length) :
            ExplicitAlternative.length ((qs.map Piece.carrier).get i) =
              (qs.get (mapIndex qs i)).length := by rw [get_map_carrier]; rfl
        simp_rw [heq]
        exact sum_mapIndex qs Piece.length
      _ = RefinementTree.totalLength qs := by rw [sum_fin_get]; rfl
      _ = RefinementTree.totalLength ps := hlength
      _ = ∑ i, ExplicitAlternative.length (parts.get i) := by
        simp only [RefinementTree.totalLength, ps, List.map_ofFn, List.sum_ofFn,
          Function.comp_def]
        apply Finset.sum_congr rfl
        intro i _
        change ExplicitAlternative.length (f i).carrier = _
        rw [hfc i]
  · have heq : (∑ i, BalancedRefinement.deficit (ν i) (refined.get i)) =
        ∑ i, (qs.get i).deficit := by
      change (∑ i, BalancedRefinement.deficit (massAfter qs i)
        ((qs.map Piece.carrier).get i)) = _
      simp_rw [massAfter_deficit]
      exact sum_mapIndex qs Piece.deficit
    rw [heq, sum_fin_get]
    exact hfinaldef
  · intro i hi
    have hi' : typicalDeficit < (qs.get (mapIndex qs i)).deficit := by
      have hbad_i := (Finset.mem_filter.mp hi).2
      change typicalDeficit < BalancedRefinement.deficit (massAfter qs i)
        ((qs.map Piece.carrier).get i) at hbad_i
      rw [massAfter_deficit] at hbad_i
      exact hbad_i
    rw [show refined.get i = (qs.get (mapIndex qs i)).carrier from get_map_carrier qs i]
    exact hbad _ (List.get_mem _ _) hi'
  · have hscaled : (∑ i ∈ Finset.univ.filter (fun i : Fin qs.length =>
        typicalDeficit < (qs.get i).deficit), outerRadius * (qs.get i).length) <
        2 * shortCoreScale * k := by
      apply (Finset.sum_le_sum ?_).trans_lt hbadSum
      intro i _
      have hl : 0 ≤ (qs.get i).length := ENNReal.toReal_nonneg
      have hr : 0 ≤ 1 - outerRadius := by linarith [outerRadius_lt_one]
      nlinarith [mul_nonneg hr hl]
    have hbad_iff (i : Fin (qs.map Piece.carrier).length) :
        i ∈ badIndices refined ν ↔ typicalDeficit < (qs.get (mapIndex qs i)).deficit := by
      change (i ∈ Finset.univ.filter (fun i =>
        typicalDeficit < BalancedRefinement.deficit (massAfter qs i)
          ((qs.map Piece.carrier).get i))) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, massAfter_deficit]
    have hset : badIndices refined ν = Finset.univ.filter (fun i =>
        typicalDeficit < (qs.get (mapIndex qs i)).deficit) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbad_iff i
    calc
      (∑ i ∈ badIndices refined ν, outerRadius * ExplicitAlternative.length (refined.get i)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (qs.map Piece.carrier).length =>
            typicalDeficit < (qs.get (mapIndex qs i)).deficit),
              outerRadius * (qs.get (mapIndex qs i)).length := by
        rw [hset]
        apply Finset.sum_congr rfl
        intro i _
        rw [show refined.get i = (qs.get (mapIndex qs i)).carrier from get_map_carrier qs i]
        rfl
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin qs.length =>
          typicalDeficit < (qs.get i).deficit), outerRadius * (qs.get i).length := by
        apply Finset.sum_equiv (mapIndex qs)
        · intro i
          simp
        · intro i _
          rfl
      _ < _ := hscaled
  · calc
      (refined.length : ℝ) = (qs.length : ℝ) :=
        congrArg (fun n : ℕ => (n : ℝ)) (List.length_map (as := qs) (f := Piece.carrier))
      _ ≤ (ps.length : ℝ) + 87 * cutRate * k :=
        RefinementTreeProofs.iterate_length_le rule 87 ps (k : ℝ) hsum0
      _ ≤ k / pieceLength + 87 * cutRate * k :=
        add_le_add (by simpa only [ps_length] using hcount) le_rfl
  · obtain ⟨iq, hiq⟩ := List.mem_iff_get.mp hmem
    let i := (mapIndex qs).symm iq
    have hi : qs.get (mapIndex qs i) = p₀ := by simpa [i] using hiq
    have hget : refined.get i = p₀.carrier := by
      rw [show refined.get i = (qs.get (mapIndex qs i)).carrier from get_map_carrier qs i, hi]
    have hν : ν i = p₀.mass := by rw [show ν i = (qs.get (mapIndex qs i)).mass from rfl, hi]
    refine ⟨i, j, ?_, ?_, ?_, ?_⟩
    · rw [hget, show p₀.carrier = parts.get j by exact hfc j]
    · rw [hν, show p₀.mass = σ j by exact hfm j]
    · rw [hget, show p₀.carrier = parts.get j by exact hfc j]
      exact (hp j).2.2.1
    · rw [hget, hν]
      exact htyp₀


end RefinementAdapter

/-- The §8.2 refinement adapter. -/
theorem refinementInput : RefinementInput.{u} :=
  RefinementAdapter.refinementInput_aux

end Burning

module

public import Burning.SeparatedMerge
public import Burning.TreeDecomposition
public import Burning.Geometry.BallTraces

public section

namespace Burning

open Set BGW.ContinuumTrees
open RealTree (segment)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
theorem PointAssembly.compact_segment_closed {parts : List (Set X)} {S : Set X}
    (h : PointAssembly parts S) (h₄ : RealTree.FourPoint X)
    (hp : ∀ P ∈ parts, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P) :
    IsCompact S ∧ ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S := by
  induction h with
  | @singleton P hP => exact hp P (by simp)
  | @adjoin parts P Q a hasm hi ih =>
    obtain ⟨hP, hPconv⟩ := hp P (by simp)
    obtain ⟨hQ, hQconv⟩ := ih (fun R hR => hp R (List.mem_cons_of_mem _ hR))
    have ha : a ∈ P ∩ Q := by rw [hi]; exact mem_singleton _
    refine ⟨hP.union hQ, ?_⟩
    intro x hx y hy z hz
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hPconv x hx y hy hz)
    · exact (segment_subset_union_segments h₄ x y a hz).imp
        (fun hz => hPconv x hx a ha.1 hz) (fun hz => hQconv a ha.2 y hy hz)
    · exact (segment_subset_union_segments h₄ x y a hz).symm.imp
        (fun hz => hPconv a ha.1 y hy hz) (fun hz => hQconv x hx a ha.2 hz)
    · exact Or.inr (hQconv x hx y hy hz)

/-- Gluing compact real subtrees at single points loses at most one separated
mark per gluing. A piece can contribute an empty set. -/
theorem exists_separated_along_assembly (h : TreeMetric X)
    {parts : List (Set X)} {S : Set X} (hasm : PointAssembly parts S)
    (hp : ∀ P ∈ parts, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P)
    (marks : Set X → Finset X) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ P ∈ parts, (↑(marks P) : Set X) ⊆ P ∧
      (↑(marks P) : Set X).Pairwise fun x y => δ ≤ dist x y) :
    ∃ t : Finset X, (↑t : Set X) ⊆ S ∧
      (↑t : Set X).Pairwise (fun x y => δ ≤ dist x y) ∧
      (parts.map fun P => (marks P).card).sum ≤ t.card + (parts.length - 1) := by
  induction hasm with
  | @singleton P hP =>
    obtain ⟨hsub, hsep⟩ := hm P (by simp)
    exact ⟨marks P, hsub, hsep, by simp⟩
  | @adjoin parts P Q a hasm hPQ ih =>
    have hpt R (hR : R ∈ parts) := hp R (List.mem_cons_of_mem _ hR)
    have hmt R (hR : R ∈ parts) := hm R (List.mem_cons_of_mem _ hR)
    obtain ⟨t, htQ, htSep, htCard⟩ := ih hpt hmt
    obtain ⟨hP, hPconv⟩ := hp P (by simp)
    obtain ⟨_, hQconv⟩ := hasm.compact_segment_closed h.1 hpt
    obtain ⟨hmarksP, hmarksSep⟩ := hm P (by simp)
    have ha : a ∈ P ∩ Q := by rw [hPQ]; exact mem_singleton _
    have hcross : ∀ x ∈ marks P, ∀ y ∈ t, dist x y = dist a x + dist a y := by
      intro x hx y hy
      let g := treeProjection h hP ⟨a, ha.1⟩ hPconv y
      have hgP : g ∈ P := treeProjection_mem h hP ⟨a, ha.1⟩ hPconv y
      have hgseg : g ∈ segment y a := (dist_eq_dist_treeProjection_add_dist h hP
        ⟨a, ha.1⟩ hPconv ha.1).symm
      have hga : g = a := by
        have hg : g ∈ P ∩ Q := ⟨hgP, hQconv y (htQ hy) a ha.2 hgseg⟩
        rwa [hPQ] at hg
      have hd : dist y x = dist y g + dist g x :=
        dist_eq_dist_treeProjection_add_dist h hP ⟨a, ha.1⟩ hPconv (hmarksP hx)
      simpa only [dist_comm y x, hga, dist_comm y a, add_comm] using hd
    obtain ⟨u, husub, husep, hucard⟩ := merge_separated a (marks P) t hδ hmarksSep htSep hcross
    have parts_ne : parts ≠ [] := by intro hh; subst parts; cases hasm
    have parts_pos := List.length_pos_iff.mpr parts_ne
    refine ⟨u, ?_, husep, ?_⟩
    · intro x hx
      exact (husub x hx).imp (fun hx => hmarksP hx) (fun hx => htQ hx)
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

end Burning

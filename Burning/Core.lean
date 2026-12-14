module

public import Burning.FiniteGeometry

public section

namespace Burning

open Set BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X]

/-- At least one of the directions from a point on a segment away from its
endpoints is opposite to the direction of any prescribed point. -/
theorem one_endpoint_beyond (h : RealTree.FourPoint X) {a b p : X}
    (hp : p ∈ RealTree.segment a b) (z : X) :
    p ∈ RealTree.segment a z ∨ p ∈ RealTree.segment b z := by
  change dist a p + dist p b = dist a b at hp
  have hh := h a b p z
  rcases le_max_iff.mp hh with h₁ | h₂
  · right
    change dist b p + dist p z = dist b z
    rw [dist_comm b p]
    exact le_antisymm (by linarith) (by linarith [dist_triangle b p z, dist_comm b p])
  · left
    change dist a p + dist p z = dist a z
    have := dist_comm b p
    exact le_antisymm (by linarith) (dist_triangle a p z)

/-- The points with two directions of height at least (a) form a
segment-closed set inside a segment-closed subtree. -/
theorem core_segment_closed {S : Set X} (h : RealTree.FourPoint X) (a : ℝ)
    (hS : ∀ p ∈ S, ∀ q ∈ S, RealTree.segment p q ⊆ S) :
    ∀ p ∈ core S a, ∀ q ∈ core S a, RealTree.segment p q ⊆ core S a := by
  intro p hp q hq z hz
  obtain ⟨hpS, p₁, hp₁, p₂, hp₂, hpp, hpa₁, hpa₂⟩ := hp
  obtain ⟨hqS, q₁, hq₁, q₂, hq₂, hqq, hqa₁, hqa₂⟩ := hq
  have hpq : ∃ x ∈ S, p ∈ RealTree.segment x q ∧ a ≤ dist x p := by
    rcases one_endpoint_beyond h hpp q with hh | hh
    · exact ⟨p₁, hp₁, hh, hpa₁⟩
    · exact ⟨p₂, hp₂, hh, by simpa only [dist_comm p₂ p] using hpa₂⟩
  obtain ⟨x, hxS, hpx, hax⟩ := hpq
  have hqx : ∃ y ∈ S, q ∈ RealTree.segment y x ∧ a ≤ dist q y := by
    rcases one_endpoint_beyond h hqq x with hh | hh
    · exact ⟨q₁, hq₁, hh, by simpa only [dist_comm q q₁] using hqa₁⟩
    · exact ⟨q₂, hq₂, hh, hqa₂⟩
  obtain ⟨y, hyS, hqy, hay⟩ := hqx
  change dist p z + dist z q = dist p q at hz
  change dist x p + dist p q = dist x q at hpx
  change dist y q + dist q x = dist y x at hqy
  rw [dist_comm y q, dist_comm q x, dist_comm y x] at hqy
  have hxz : dist x z = dist x p + dist p z := by
    linarith [dist_triangle x p z, dist_triangle x z q]
  have hzy : dist z y = dist z q + dist q y := by
    linarith [dist_triangle z q y, dist_triangle x z y]
  refine ⟨hS p hpS q hqS hz, x, hxS, y, hyS, ?_, ?_, ?_⟩
  · linarith
  · linarith [dist_nonneg (x := p) (y := z)]
  · linarith [dist_nonneg (x := z) (y := q)]

/-- Core membership is witnessed by a compact family of triples when the
underlying subtree is compact. This includes empty or singleton cores. -/
theorem isCompact_core {S : Set X} (hS : IsCompact S) (a : ℝ) :
    IsCompact (core S a) := by
  let T : Set (X × X × X) :=
    (S ×ˢ (S ×ˢ S)) ∩
      {t | dist t.2.1 t.1 + dist t.1 t.2.2 = dist t.2.1 t.2.2} ∩
      {t | a ≤ dist t.2.1 t.1} ∩ {t | a ≤ dist t.1 t.2.2}
  have c₀ : Continuous (fun t : X × X × X => t.1) := continuous_fst
  have c₁ : Continuous (fun t : X × X × X => t.2.1) :=
    continuous_fst.comp continuous_snd
  have c₂ : Continuous (fun t : X × X × X => t.2.2) :=
    continuous_snd.comp continuous_snd
  have hT : IsCompact T :=
    (((hS.prod (hS.prod hS)).inter_right
      (isClosed_eq ((c₁.dist c₀).add (c₀.dist c₂)) (c₁.dist c₂))).inter_right
      (isClosed_le continuous_const (c₁.dist c₀))).inter_right
      (isClosed_le continuous_const (c₀.dist c₂))
  have himage : Prod.fst '' T = core S a := by
    ext z
    constructor
    · rintro ⟨⟨z', x, y⟩, ⟨⟨⟨⟨hz', hx, hy⟩, hseg⟩, h₁⟩, h₂⟩, rfl⟩
      exact ⟨hz', x, hx, y, hy, hseg, h₁, h₂⟩
    · rintro ⟨hz, x, hx, y, hy, hseg, h₁, h₂⟩
      exact ⟨(z, x, y), ⟨⟨⟨⟨hz, hx, hy⟩, hseg⟩, h₁⟩, h₂⟩, rfl⟩
  rw [← himage]
  exact hT.image c₀

end Burning

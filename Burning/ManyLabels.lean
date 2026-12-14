module

public import Burning.TripleRadii
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Burning.ManyLabels

/-- The block lengths in the order in which the large and small radii are used.
Unused reserve labels are still included in the balance. -/
structure Schedule where
  k : ℕ
  initial : ℕ
  triples : ℕ
  spare : ℕ
  exceptional : ℕ
  leaders : ℕ
  remaining : ℕ
  balance : spare + 2 * triples + remaining + leaders + exceptional + triples + initial = k

inductive Slot (b : Schedule)
  | initial : Fin b.initial → Slot b
  | tripleLarge : Fin b.triples → Slot b
  | exceptional : Fin b.exceptional → Slot b
  | leader : Fin b.leaders → Slot b
  | remaining : Fin b.remaining → Slot b
  | small : Fin (2 * b.triples) → Slot b
  | spare : Fin b.spare → Slot b
  deriving DecidableEq

variable {b : Schedule}

/-- The exact zero-based radius index assigned to each slot. -/
def index : Slot b → ℕ
  | .initial j => b.k - (j.val + 1)
  | .tripleLarge j => b.k - (b.initial + j.val + 1)
  | .exceptional j => b.k - (b.initial + b.triples + j.val + 1)
  | .leader j => b.k - (b.initial + b.triples + b.exceptional + j.val + 1)
  | .remaining j => b.spare + 2 * b.triples + j.val
  | .small j => b.spare + j.val
  | .spare j => j.val

theorem index_lt (s : Slot b) : index s < b.k := by
  have hb := b.balance
  cases s <;> simp only [index] <;> omega

theorem index_injective : Function.Injective (index (b := b)) := by
  intro a c h
  have hb := b.balance
  cases a <;> cases c <;> simp only [index] at h <;>
    first | (congr 1; apply Fin.ext; omega) | omega

/-- All slots, including the potentially unused reserve slots, carry distinct labels. -/
def Schedule.label (b : Schedule) : Slot b ↪ Fin b.k :=
  ⟨fun s => ⟨index s, index_lt s⟩, fun _ _ h => index_injective (congrArg Fin.val h)⟩

@[simp] theorem label_val (s : Slot b) : (b.label s).val = index s := rfl

/-- Any first-stage label is exactly the radius at its descending offset. -/
theorem initial_radius (j : Fin b.initial) :
    ((b.label (.initial j)).val : ℝ) + 1/2 = (b.k : ℝ) - 1/2 - (j.val : ℝ) := by
  have hb := b.balance
  simp only [label_val, index, Nat.cast_sub (show j.val + 1 ≤ b.k by omega), Nat.cast_add, Nat.cast_one]
  ring

theorem tripleLarge_radius (j : Fin b.triples) :
    ((b.label (.tripleLarge j)).val : ℝ) + 1/2 =
      (b.k : ℝ) - 1/2 - (b.initial : ℝ) - (j.val : ℝ) := by
  have hb := b.balance
  simp only [label_val, index, Nat.cast_sub (show b.initial + j.val + 1 ≤ b.k by omega),
    Nat.cast_add, Nat.cast_one]
  ring

theorem exceptional_radius (j : Fin b.exceptional) :
    ((b.label (.exceptional j)).val : ℝ) + 1/2 =
      (b.k : ℝ) - 1/2 - (b.initial : ℝ) - (b.triples : ℝ) - (j.val : ℝ) := by
  have hb := b.balance
  simp only [label_val, index, Nat.cast_sub (show b.initial + b.triples + j.val + 1 ≤ b.k by omega),
    Nat.cast_add, Nat.cast_one]
  ring

theorem leader_radius (j : Fin b.leaders) :
    ((b.label (.leader j)).val : ℝ) + 1/2 =
      (b.k : ℝ) - 1/2 - (b.initial : ℝ) - (b.triples : ℝ) - (b.exceptional : ℝ) - (j.val : ℝ) := by
  have hb := b.balance
  simp only [label_val, index,
    Nat.cast_sub (show b.initial + b.triples + b.exceptional + j.val + 1 ≤ b.k by omega),
    Nat.cast_add, Nat.cast_one]
  ring

/-- The nonleader labels form the remaining interval below the large balls. -/
theorem remaining_index_bounds (j : Fin b.remaining) :
    b.spare + 2*b.triples ≤ (b.label (.remaining j)).val ∧
      (b.label (.remaining j)).val < b.k - b.initial - b.triples - b.exceptional - b.leaders := by
  have hb := b.balance
  simp only [label_val, index]
  omega

/-- A site in a pair group receives one label in each half of the two small
blocks. A compact triple receives two consecutive small labels. -/
def smallOrCompact (compact : Bool) (j : Fin b.triples) (a : Fin 2) : Fin (2*b.triples) :=
  if compact then ⟨2*j.val + a.val, by omega⟩ else
    ⟨j.val + (if a.val = 0 then 0 else b.triples), by split <;> omega⟩

theorem smallOrCompact_injective (compact : Bool) :
    Function.Injective (fun p : Fin b.triples × Fin 2 => smallOrCompact compact p.1 p.2) := by
  rintro ⟨j, a⟩ ⟨j', a'⟩ h
  have he := congrArg Fin.val h
  clear h
  cases compact
  · change j.val + (if a.val = 0 then 0 else b.triples) =
      j'.val + (if a'.val = 0 then 0 else b.triples) at he
    have hj := j.isLt
    have hj' := j'.isLt
    have ha := a.isLt
    have ha' := a'.isLt
    have hg : j.val = j'.val ∧ a.val = a'.val := by
      split_ifs at he <;> omega
    exact Prod.ext (Fin.ext hg.1) (Fin.ext hg.2)
  · change 2*j.val + a.val = 2*j'.val + a'.val at he
    congr 1 <;> apply Fin.ext <;> omega

/-- Only compact triples can use a reserve label. Their first
`ceil(C/2)` small slots receive the largest labels below `C`. -/
def reserveFor (compact : Bool) (i : Fin (2*b.triples)) : Option (Fin b.spare) :=
  if h : compact = true ∧ i.val < TripleRadii.reserveCount b.spare then
    some ⟨b.spare - TripleRadii.reserveCount b.spare + i.val, by
      have hi := h.2
      have hc : TripleRadii.reserveCount b.spare ≤ b.spare := by unfold TripleRadii.reserveCount; omega
      omega⟩
  else none

theorem reserveFor_some_injective {compact : Bool} {i j : Fin (2*b.triples)} {a : Fin b.spare}
    (hi : reserveFor compact i = some a) (hj : reserveFor compact j = some a) : i = j := by
  unfold reserveFor at hi hj
  split at hi <;> split at hj <;> simp_all only [Option.some.injEq, reduceCtorEq]
  apply Fin.ext
  have h := Fin.ext_iff.mp (hi.trans hj.symm)
  change b.spare - TripleRadii.reserveCount b.spare + i.val =
    b.spare - TripleRadii.reserveCount b.spare + j.val at h
  omega

theorem spare_width_of_reserve {compact : Bool} {i : Fin (2*b.triples)} {a : Fin b.spare}
    (hi : reserveFor compact i = some a) :
    (b.spare : ℝ) ≤ 2 * ((b.label (.spare a)).val : ℝ) + 1 := by
  unfold reserveFor at hi
  split at hi
  · injection hi with he
    have hv := congrArg Fin.val he.symm
    have ha : b.spare ≤ 2 * a.val + 1 := by
      change a.val = b.spare - TripleRadii.reserveCount b.spare + i.val at hv
      unfold TripleRadii.reserveCount at hv
      omega
    simpa only [label_val, index, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      using (show (b.spare : ℝ) ≤ ((2 * a.val + 1 : ℕ) : ℝ) by exact_mod_cast ha)
  · contradiction

/-- Each demand gets one primary ball, with a possible spare only on a
small arm of a compact retained triple. -/
inductive Unit (b : Schedule)
  | initial : Fin b.initial → Unit b
  | tripleLarge : Fin b.triples → Unit b
  | tripleSmall : Fin b.triples → Fin 2 → Unit b
  | exceptional : Fin b.exceptional → Unit b
  | leader : Fin b.leaders → Unit b
  | remaining : Fin b.remaining → Unit b
  deriving Fintype

def Unit.primary (compact : Bool) : Unit b → Slot b
  | .initial j => .initial j
  | .tripleLarge j => .tripleLarge j
  | .tripleSmall j a => .small (smallOrCompact compact j a)
  | .exceptional j => .exceptional j
  | .leader j => .leader j
  | .remaining j => .remaining j

def Unit.reserve (compact : Bool) : Unit b → Option (Fin b.spare)
  | .tripleSmall j a => reserveFor compact (smallOrCompact compact j a)
  | _ => none

theorem Unit.primary_injective (compact : Bool) : Function.Injective (Unit.primary (b := b) compact) := by
  intro u v h
  cases u <;> cases v <;> simp only [Unit.primary, Slot.initial.injEq, Slot.tripleLarge.injEq,
      Slot.exceptional.injEq, Slot.leader.injEq, Slot.remaining.injEq, Slot.small.injEq, reduceCtorEq] at h
  all_goals try (subst h; rfl)
  rename_i j a j' a'
  have he := @smallOrCompact_injective b compact (j,a) (j',a') h
  exact congrArg (fun p : Fin b.triples × Fin 2 => Unit.tripleSmall p.1 p.2) he

theorem Unit.reserve_injective_of_some {compact : Bool} {u v : Unit b} {i : Fin b.spare}
    (hu : u.reserve compact = some i) (hv : v.reserve compact = some i) : u = v := by
  cases u <;> cases v <;> simp only [Unit.reserve, reduceCtorEq] at hu hv
  rename_i j a j' a'
  have he := @smallOrCompact_injective b compact (j,a) (j',a') (reserveFor_some_injective hu hv)
  exact congrArg (fun p : Fin b.triples × Fin 2 => Unit.tripleSmall p.1 p.2) he

theorem Unit.primary_ne_spare (compact : Bool) (u : Unit b) (i : Fin b.spare) :
    u.primary compact ≠ .spare i := by cases u <;> simp [Unit.primary]

def Unit.labels (compact : Bool) (u : Unit b) : Finset (Fin b.k) :=
  match u.reserve compact with
  | none => {b.label (u.primary compact)}
  | some i => {b.label (u.primary compact), b.label (.spare i)}

theorem Unit.labels_eq_singleton {compact : Bool} {u : Unit b} (h : u.reserve compact = none) :
    u.labels compact = {b.label (u.primary compact)} := by simp [Unit.labels, h]

theorem Unit.labels_eq_pair {compact : Bool} {u : Unit b} {i : Fin b.spare}
    (h : u.reserve compact = some i) :
    u.labels compact = {b.label (u.primary compact), b.label (.spare i)} := by simp [Unit.labels, h]

theorem Unit.labels_disjoint (compact : Bool) :
    Pairwise fun u v : Unit b => Disjoint (u.labels compact) (v.labels compact) := by
  intro u v huv
  apply Finset.disjoint_left.mpr
  intro j hu hv
  have hm (w : Unit b) (hw : j ∈ w.labels compact) :
      j = b.label (w.primary compact) ∨ ∃ i, w.reserve compact = some i ∧ b.label (.spare i) = j := by
    cases hz : w.reserve compact with
    | none => exact Or.inl (Finset.mem_singleton.mp (w.labels_eq_singleton hz ▸ hw))
    | some i =>
      rcases Finset.mem_insert.mp (w.labels_eq_pair hz ▸ hw) with hi | hi
      · exact Or.inl hi
      · exact Or.inr ⟨i, rfl, (Finset.mem_singleton.mp hi).symm⟩
  rcases hm u hu with he | ⟨i, hi, he⟩ <;> rcases hm v hv with hf | ⟨j', hj, hf⟩
  · exact huv (Unit.primary_injective compact (b.label.injective (he.symm.trans hf)))
  · exact Unit.primary_ne_spare compact u j' (b.label.injective (he.symm.trans hf.symm))
  · exact Unit.primary_ne_spare compact v i (b.label.injective (hf.symm.trans he.symm))
  · have hh := Slot.spare.inj (b.label.injective (he.trans hf.symm))
    exact huv (Unit.reserve_injective_of_some hi (hh.symm ▸ hj))

end Burning.ManyLabels

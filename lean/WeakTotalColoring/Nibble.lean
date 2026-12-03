import WeakTotalColoring.Basic

namespace WeakTotalColoring
namespace Nibble

universe u v

variable {I : Type u}

/-- The two relations between items of the completed host in Section 13. -/
structure Relations (I : Type u) where
  intersects : I → I → Prop
  conflicts : I → I → Prop
  intersects_refl : ∀ i, intersects i i
  intersects_symm : ∀ {i j}, intersects i j → intersects j i
  conflicts_symm : ∀ {i j}, conflicts i j → conflicts j i

variable (R : Relations I)

def Relations.Compatible (i j : I) : Prop := ¬ R.intersects i j ∧ ¬ R.conflicts i j

private theorem Relations.compatible_symm {i j : I} (h : R.Compatible i j) : R.Compatible j i :=
  ⟨fun c => h.1 (R.intersects_symm c), fun c => h.2 (R.conflicts_symm c)⟩

/-- The selected items form a conflict-free matching, and every remaining
item is compatible with every selected item. -/
structure State (R : Relations I) where
  selected : I → Prop
  live : I → Prop
  matching : ∀ {i j}, i ≠ j → selected i → selected j → R.Compatible i j
  live_compatible : ∀ {i j}, selected i → live j → R.Compatible i j

namespace State

variable {R : Relations I}

def initial (live : I → Prop) : State R where
  selected := fun _ => False
  live := live
  matching := fun _ impossible _ => impossible.elim
  live_compatible := fun impossible _ => impossible.elim

variable (state : State R)

theorem not_live_of_selected {i : I} (h : state.selected i) : ¬ state.live i :=
  fun live => (state.live_compatible h live).1 (R.intersects_refl i)

def Proposed (proposal : I → Prop) (i : I) : Prop := state.live i ∧ proposal i

/-- The complement of the paper's set F. -/
def OutsideF (proposal trial : I → Prop) (i : I) : Prop :=
  trial i ∧ ∀ j, R.conflicts i j → ¬ state.Proposed proposal j

def Accepted (proposal trial : I → Prop) (i : I) : Prop :=
  state.Proposed proposal i ∧ state.OutsideF proposal trial i ∧
    ∀ j, i ≠ j → R.intersects i j → ¬ state.Proposed proposal j

def Survives (proposal trial : I → Prop) (i : I) : Prop :=
  state.live i ∧ state.OutsideF proposal trial i ∧
    ∀ j, state.Accepted proposal trial j → ¬ R.intersects j i

/-- The prescribed acceptance and deletion rule preserves the matching invariant. -/
def round (proposal trial : I → Prop) : State R where
  selected := fun i => state.selected i ∨ state.Accepted proposal trial i
  live := state.Survives proposal trial
  matching := by
    intro i j different hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact state.matching different hi hj
    · exact state.live_compatible hi hj.1.1
    · exact R.compatible_symm (state.live_compatible hj hi.1.1)
    · exact ⟨fun overlap => hi.2.2 j different overlap hj.1,
        fun conflict => hi.2.1.2 j conflict hj.1⟩
  live_compatible := by
    intro i j hi hj
    rcases hi with hi | hi
    · exact state.live_compatible hi hj.1
    · exact ⟨hj.2.2 i hi, fun conflict => hj.2.1.2 i (R.conflicts_symm conflict) hi.1⟩

section SlotCounts

variable {Slot : Type v} (incident : I → Slot → Prop) (proposal trial : I → Prop)

def Covered (x : Slot) : Prop := ∃ i, incident i x ∧ state.Accepted proposal trial i

def Disturbed (x : Slot) : Prop :=
  ∃ i, incident i x ∧ state.Proposed proposal i ∧ ¬ state.Accepted proposal trial i

/-- The items counted by A_v in the degree estimate. -/
def CleanAt (x : Slot) (i : I) : Prop :=
  state.live i ∧ incident i x ∧ state.OutsideF proposal trial i ∧
    ∀ z, z ≠ x → incident i z → ∀ j, incident j z → ¬ state.Proposed proposal j

/-- The items counted by B_v in the degree estimate. -/
def DeferredAt (x : Slot) (i : I) : Prop :=
  state.live i ∧ incident i x ∧ ∃ z, z ≠ x ∧ incident i z ∧ state.Disturbed incident proposal trial z

variable (intersection : ∀ i j, R.intersects i j ↔ ∃ x, incident i x ∧ incident j x)

include intersection in
theorem clean_survives {x : Slot} {i : I} (remaining : ¬ state.Covered incident proposal trial x)
    (clean : state.CleanAt incident proposal trial x i) :
    state.Survives proposal trial i ∧ incident i x := by
  refine ⟨⟨clean.1, clean.2.2.1, ?_⟩, clean.2.1⟩
  intro j accepted overlap
  obtain ⟨z, hzj, hzi⟩ := (intersection j i).mp overlap
  classical
  by_cases eq : z = x
  · exact remaining ⟨j, eq ▸ hzj, accepted⟩
  · exact clean.2.2.2 z eq hzi j hzj accepted.1

include intersection in
theorem survivor_is_clean_or_deferred {x : Slot} {i : I}
    (survives : state.Survives proposal trial i) (atSlot : incident i x) :
    state.CleanAt incident proposal trial x i ∨ state.DeferredAt incident proposal trial x i := by
  classical
  by_cases found : ∃ z j, z ≠ x ∧ incident i z ∧ incident j z ∧ state.Proposed proposal j
  · obtain ⟨z, j, zNe, hzi, hzj, proposed⟩ := found
    exact .inr ⟨survives.1, atSlot, z, zNe, hzi, j, hzj, proposed, fun accepted =>
      survives.2.2 j accepted ((intersection j i).mpr ⟨z, hzj, hzi⟩)⟩
  · exact .inl ⟨survives.1, atSlot, survives.2.1, fun z zNe hzi j hzj proposed =>
      found ⟨z, j, zNe, hzi, hzj, proposed⟩⟩

noncomputable def count (items : List I) (mem : I → Prop) : Nat := by
  classical
  exact (items.filter fun i => decide (mem i)).length

private theorem count_mono {p q : I → Prop} (items : List I) (imp : ∀ i, p i → q i) :
    count items p ≤ count items q := by
  classical
  unfold count
  induction items with
  | nil => simp
  | cons i items ih =>
    by_cases hp : p i
    · simp [hp, imp i hp]
      omega
    · by_cases hq : q i <;> simp [hp, hq] <;> omega

private theorem count_union_le (items : List I) (p q : I → Prop) :
    count items (fun i => p i ∨ q i) ≤ count items p + count items q := by
  classical
  unfold count
  induction items with
  | nil => simp
  | cons i items ih =>
    by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq] at ih ⊢ <;> omega

include intersection in
/-- The new degree of an uncovered slot is between A_v and A_v + B_v. -/
theorem degree_window (items : List I) (x : Slot)
    (remaining : ¬ state.Covered incident proposal trial x) :
    let a := count items (state.CleanAt incident proposal trial x)
    let b := count items (state.DeferredAt incident proposal trial x)
    let d := count items (fun i => (state.round proposal trial).live i ∧ incident i x)
    a ≤ d ∧ d ≤ a + b := by
  dsimp only
  constructor
  · exact count_mono items fun _ h => state.clean_survives incident proposal trial intersection remaining h
  · apply Nat.le_trans _ (count_union_le items _ _)
    exact count_mono items fun _ h => state.survivor_is_clean_or_deferred incident proposal trial
      intersection h.1 h.2

end SlotCounts

end State

/-- Only the successful choices of the two types of trial affect the next state. -/
structure RoundInput (I : Type u) where
  proposal : I → Prop
  trial : I → Prop

/-- The output of the procedure over any finite sequence of rounds. -/
def run {R : Relations I} (start : State R) (rounds : List (RoundInput I)) : State R :=
  rounds.foldl (fun state input => state.round input.proposal input.trial) start

theorem run_preserves_selection {R : Relations I} (start : State R) (rounds : List (RoundInput I))
    {i : I} (h : start.selected i) : (run start rounds).selected i := by
  induction rounds generalizing start with
  | nil => exact h
  | cons next rest ih =>
    exact ih (start.round next.proposal next.trial) (.inl h)

end Nibble
end WeakTotalColoring

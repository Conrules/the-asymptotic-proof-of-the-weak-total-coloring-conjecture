import WeakTotalColoringMathlib.EntropySpread
import Mathlib.Data.Fintype.Pi

namespace WeakTotalColoring.Rainbow.BlockReplay

open EntropyReplay
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}

abbrev Value (V : Type u) (C : Type v) := V → Option C
abbrev Mark (B : Type w) (V : Type u) (C : Type v) := B × V × C
abbrev State (B : Type w) (V : Type u) (C : Type v) := Assignment B (Value V C) (Mark B V C)

/-- The choices at a block use disjoint row-color cells. Thus one
actual cell identifies the choice in the current state's family. -/
structure Family (V : Type u) (C : Type v) (Q : Nat) where
  choice : Fin Q ↪ Value V C
  cellDisjoint : ∀ {i j}, i ≠ j → ∀ {x c}, choice i x = some c → choice j x ≠ some c

def values (s : State B V C) : B → Option (Value V C) := fun b => (s b).map Entry.value

variable [DecidableEq B] [Fintype B]

def writeValue (s : B → Option (Value V C)) (b : B) (coloring : Value V C) : B → Option (Value V C) :=
  fun d => if d=b then some coloring else s d

variable {Q : Nat}
variable (select : (B → Option (Value V C)) → B → Option (Family V C Q))
variable (fallback : Fin Q ↪ Value V C)

def familyEntry (s : State B V C) (b : B) (i : Fin Q) : Entry (Value V C) (Mark B V C) :=
  match select (values s) b with
  | none => ⟨fallback i, fun _ => False⟩
  | some f => ⟨f.choice i, fun m => m.1 = b ∧ f.choice i m.2.1 = some m.2.2⟩

def replayRule (next : Finset B → B) : ReplayRule B (Value V C) (Mark B V C) (Fin Q) where
  next s := next (roster s)
  entry := familyEntry select fallback
  value_identifies s b i j same := by
    cases found : select (values s) b with
    | none => exact fallback.injective (by simpa [familyEntry,found] using same)
    | some f => exact f.choice.injective (by simpa [familyEntry,found] using same)
  mark_identifies s b i j m first other := by
    cases found : select (values s) b with
    | none => simp [familyEntry,found] at first
    | some f =>
      by_contra different
      simp only [familyEntry, found] at first other
      exact f.cellDisjoint different first.2 other.2

theorem values_after_write (next : Finset B → B) (s : State B V C) (i : Fin Q)
    (f : Family V C Q) (found : select (values s) (next (roster s)) = some f) :
    values (written (replayRule select fallback next) s i) =
      writeValue (values s) (next (roster s)) (f.choice i) := by
  funext b
  by_cases atNext : b = next (roster s)
  · subst b
    rw [values, show next (roster s) = (replayRule select fallback next).next s from rfl, written_at_next]
    simp [replayRule,familyEntry,found,writeValue]
  · have eq := written_at_other (replayRule select fallback next) s i
      (show b ≠ (replayRule select fallback next).next s from atNext)
    rw [values,eq]
    simp [values,writeValue,atNext]

def marksRecognized (s : State B V C) : Prop :=
  ∀ b entry, s b = some entry → ∀ x c, entry.value x = some c → entry.identifiedBy (b,x,c)

theorem marksRecognized_after_write (next : Finset B → B) (s : State B V C) (i : Fin Q)
    (f : Family V C Q) (found : select (values s) (next (roster s)) = some f)
    (prior : marksRecognized s) :
    marksRecognized (written (replayRule select fallback next) s i) := by
  intro b entry contains x c matchColor
  by_cases atNext : b = (replayRule select fallback next).next s
  · subst b
    rw [written_at_next] at contains
    obtain rfl := Option.some.inj contains
    simp only [replayRule,familyEntry,found] at matchColor ⊢
    exact ⟨trivial,matchColor⟩
  · rw [written_at_other _ _ _ atNext] at contains
    exact prior b entry contains x c matchColor

end
end WeakTotalColoring.Rainbow.BlockReplay

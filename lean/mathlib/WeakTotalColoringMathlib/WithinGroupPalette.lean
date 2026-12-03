import WeakTotalColoring.KempeComponents
import WeakTotalColoring.WithinGroupKernel
import WeakTotalColoringMathlib.PaletteGroups
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

namespace WeakTotalColoring

open BinaryCoordinateMixing WithinGroupKernel
open scoped Classical
noncomputable section

namespace WithinGroupPalette

/-- The ordinary binary labels, together with an extra label when the group has one. -/
def Labels (n : Nat) (extra : Bool) := {a : Label n // extra = true ∨ a.isSome = true}

instance (n : Nat) (extra : Bool) : Fintype (Labels n extra) :=
  inferInstanceAs (Fintype {a : Label n // extra = true ∨ a.isSome = true})

def ordinaryOnly (n : Nat) : Labels n false ≃ Word n where
  toFun a := a.1.get (a.2.resolve_left Bool.false_ne_true)
  invFun w := ⟨some w, Or.inr rfl⟩
  left_inv a := by
    rcases a with ⟨a, ha⟩
    cases a
    · simp at ha
    · rfl
  right_inv _ := rfl

def withExtra (n : Nat) : Labels n true ≃ Label n where
  toFun a := a.1
  invFun a := ⟨a, Or.inl rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_word (n : Nat) : Fintype.card (Word n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

@[simp] theorem card_labels_false (n : Nat) : Fintype.card (Labels n false) = 2 ^ n :=
  (Fintype.card_congr (ordinaryOnly n)).trans (card_word n)

@[simp] theorem card_labels_true (n : Nat) : Fintype.card (Labels n true) = 2 ^ n + 1 := by
  rw [Fintype.card_congr (withExtra n), Fintype.card_option, card_word]

/-- Flip a single binary coordinate. -/
def flipWord {n : Nat} (i : Fin n) (w : Word n) : Word n :=
  fun j => if j = i then !(w j) else w j

@[simp] theorem flipWord_at {n : Nat} (i : Fin n) (w : Word n) : flipWord i w i = !(w i) := by
  simp [flipWord]

theorem flipWord_off {n : Nat} (i j : Fin n) (w : Word n) (different : j ≠ i) :
    flipWord i w j = w j := by
  simp [flipWord, different]

theorem flipWord_involutive {n : Nat} (i : Fin n) : Function.Involutive (flipWord i) := by
  intro w
  funext j
  by_cases h : j = i <;> simp [flipWord, h]

abbrev flipLabel {n : Nat} (i : Fin n) (a : Label n) : Label n := a.map (flipWord i)

theorem flipLabel_involutive {n : Nat} (i : Fin n) : Function.Involutive (flipLabel i) := by
  intro a
  cases a with
  | none => rfl
  | some a => exact congrArg some (flipWord_involutive i a)

variable {k n : Nat} (groups : PaletteGroups k)

def extra (g : Fin groups.count) : Bool := decide (groups.size g = 2 ^ n + 1)

theorem extra_eq_true_iff (g : Fin groups.count) :
    extra (n := n) groups g = true ↔ groups.size g = 2 ^ n + 1 := by
  simp [extra]

variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)

def indexLabels (g : Fin groups.count) : Fin (groups.size g) ≃ Labels n (extra (n := n) groups g) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    rcases size g with small | large
    · simp [extra, small]
    · simp [extra, large])

/-- Identify each global color with its group and its local binary label. -/
def chart : Fin k ≃ (Σ g : Fin groups.count, Labels n (extra (n := n) groups g)) :=
  groups.color.symm.trans (Equiv.sigmaCongrRight (indexLabels groups size))

@[simp] theorem chart_group (c : Fin k) : (chart groups size c).1 = groups.groupOf c := rfl

def label (c : Fin k) : Label n := (chart groups size c).2.1

theorem label_valid (c : Fin k) : extra (n := n) groups (groups.groupOf c) = true ∨
    (label groups size c).isSome = true :=
  (chart groups size c).2.2

theorem label_isSome_of_small (c : Fin k) (small : extra (n := n) groups (groups.groupOf c) = false) :
    (label groups size c).isSome = true :=
  (label_valid groups size c).resolve_left (by simp [small])

def applyLocal (f : (g : Fin groups.count) → Labels n (extra (n := n) groups g) →
    Labels n (extra (n := n) groups g)) (c : Fin k) : Fin k :=
  let a := chart groups size c
  (chart groups size).symm ⟨a.1, f a.1 a.2⟩

@[simp] theorem chart_applyLocal (f : (g : Fin groups.count) → Labels n (extra (n := n) groups g) →
    Labels n (extra (n := n) groups g)) (c : Fin k) :
    chart groups size (applyLocal groups size f c) =
      ⟨(chart groups size c).1, f (chart groups size c).1 (chart groups size c).2⟩ :=
  (chart groups size).apply_symm_apply _

theorem applyLocal_group (f : (g : Fin groups.count) → Labels n (extra (n := n) groups g) →
    Labels n (extra (n := n) groups g)) (c : Fin k) :
    groups.groupOf (applyLocal groups size f c) = groups.groupOf c := by
  simpa only [chart_group] using congrArg Sigma.fst (chart_applyLocal groups size f c)

theorem applyLocal_label (f : (g : Fin groups.count) → Labels n (extra (n := n) groups g) →
    Labels n (extra (n := n) groups g)) (c : Fin k) :
    label groups size (applyLocal groups size f c) =
      (f (chart groups size c).1 (chart groups size c).2).1 := by
  exact congrArg (fun a : Σ g : Fin groups.count, Labels n (extra (n := n) groups g) => a.2.1)
    (chart_applyLocal groups size f c)

theorem applyLocal_involutive (f : (g : Fin groups.count) → Labels n (extra (n := n) groups g) →
    Labels n (extra (n := n) groups g)) (involutive : ∀ g, Function.Involutive (f g)) :
    Function.Involutive (applyLocal groups size f) := by
  intro c
  apply (chart groups size).injective
  rw [chart_applyLocal, chart_applyLocal]
  exact congrArg (Sigma.mk (chart groups size c).1)
    (involutive (chart groups size c).1 (chart groups size c).2)

def localFlip (second : Bool) (i : Fin n) (g : Fin groups.count)
    (a : Labels n (extra (n := n) groups g)) : Labels n (extra (n := n) groups g) :=
  ⟨if second = true ∧ extra (n := n) groups g = false then a.1 else flipLabel i a.1, by
    split
    · exact a.2
    · simpa [Option.isSome_map] using a.2⟩

/-- A fair round flips its coordinate in every ordinary group on the first pass,
and only in groups with an extra color on the second pass. -/
def partner (second : Bool) (i : Fin n) : Fin k → Fin k :=
  applyLocal groups size (localFlip groups second i)

theorem partner_involutive (second : Bool) (i : Fin n) :
    Function.Involutive (partner groups size second i) := by
  apply applyLocal_involutive
  intro g a
  apply Subtype.ext
  by_cases h : second = true ∧ extra (n := n) groups g = false
  · simp [localFlip, h]
  · simpa [localFlip, h] using flipLabel_involutive i a.1

theorem partner_group (second : Bool) (i : Fin n) (c : Fin k) :
    groups.groupOf (partner groups size second i c) = groups.groupOf c :=
  applyLocal_group groups size _ c

theorem partner_label (second : Bool) (i : Fin n) (c : Fin k) :
    label groups size (partner groups size second i c) =
      if second = true ∧ extra (n := n) groups (groups.groupOf c) = false
      then label groups size c else flipLabel i (label groups size c) := by
  rw [partner, applyLocal_label]
  rfl

def localExchange (designated : Word n) (g : Fin groups.count)
    (a : Labels n (extra (n := n) groups g)) : Labels n (extra (n := n) groups g) :=
  ⟨if extra (n := n) groups g = true then exchange designated a.1 else a.1, by
    split
    · exact Or.inl ‹_›
    · exact a.2⟩

/-- Interchange the extra label with the designated ordinary label in each large group. -/
def interchange (designated : Word n) : Fin k → Fin k :=
  applyLocal groups size (localExchange groups designated)

theorem interchange_involutive (designated : Word n) :
    Function.Involutive (interchange groups size designated) := by
  apply applyLocal_involutive
  intro g a
  apply Subtype.ext
  by_cases h : extra (n := n) groups g = true
  · simpa [localExchange, h] using exchange_involutive designated a.1
  · simp [localExchange, h]

theorem interchange_group (designated : Word n) (c : Fin k) :
    groups.groupOf (interchange groups size designated c) = groups.groupOf c :=
  applyLocal_group groups size _ c

theorem interchange_label (designated : Word n) (c : Fin k) :
    label groups size (interchange groups size designated c) =
      if extra (n := n) groups (groups.groupOf c) = true then exchange designated (label groups size c)
      else label groups size c := by
  rw [interchange, applyLocal_label]
  rfl

end WithinGroupPalette

namespace EdgeColoring

variable {V : Type u} {G : Graph V} {D : Nat}

/-- Relabel every edge by the same color permutation. -/
def relabel (old : EdgeColoring G (Fin (D+1))) (perm : Equiv.Perm (Fin (D+1))) :
    EdgeColoring G (Fin (D+1)) where
  color x y edge := perm (old.color x y edge)
  symm x y edge := congrArg perm (old.symm x y edge)
  proper := by
    intro v x y vx vy different same
    exact old.proper v x y vx vy different (perm.injective same)

theorem relabel_missingColor (old : EdgeColoring G (Fin (D+1))) (perm : Equiv.Perm (Fin (D+1)))
    (regular : G.Regular D) (x : V) :
    (old.relabel perm).missingColor regular x = perm (old.missingColor regular x) := by
  symm
  apply (old.relabel perm).eq_missingColor_of_isMissing regular
  intro e incident same
  exact old.missingColor_isMissing regular x e incident (perm.injective same)

end EdgeColoring

end
end WeakTotalColoring

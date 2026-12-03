import WeakTotalColoringMathlib.DenseUnitFootprints
import WeakTotalColoringMathlib.EntropySpread
import Mathlib.Data.Fintype.Sum

namespace WeakTotalColoring.DenseAssignments

open EntropyReplay
open scoped Classical BigOperators
noncomputable section

universe u v w a z
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Fintype B]

abbrev UnitAssignment (U : Type a) (C : Type v) :=
  EntropyReplay.Assignment U C (UnitMark U C)

def unitColors (s : UnitAssignment U C) : U → Option C :=
  fun u => (s u).map Entry.value

def setUnitColor (colors : U → Option C) (v : U) (c : C) : U → Option C :=
  fun u => if u = v then some c else colors u

def unitReplayRule {Q : Nat} (next : Finset U → U) (choices : (U → Option C) → U → Fin Q ↪ C) :
    ReplayRule U C (UnitMark U C) (Fin Q) where
  next s := next (roster s)
  entry s v i :=
    let c := (choices (unitColors s) v) i
    ⟨c, fun mark => mark = (v,c)⟩
  value_identifies s v _ _ equal := (choices (unitColors s) v).injective equal
  mark_identifies s v _ _ _ first other :=
    (choices (unitColors s) v).injective (congrArg Prod.snd (first.symm.trans other))

omit [DecidableEq C] [Fintype C] in
theorem write_unitColors {Q : Nat} (next : Finset U → U) (choices : (U → Option C) → U → Fin Q ↪ C)
    (s : UnitAssignment U C) (i : Fin Q) :
    unitColors (written (unitReplayRule next choices) s i) =
      setUnitColor (unitColors s) (next (roster s)) ((choices (unitColors s) (next (roster s))) i) := by
  funext u
  by_cases target : u = next (roster s)
  · subst u
    rw [unitColors, show next (roster s) = (unitReplayRule next choices).next s by rfl, written_at_next]
    simp [unitReplayRule, setUnitColor]
  · have other := written_at_other (unitReplayRule next choices) s i
      (show u ≠ (unitReplayRule next choices).next s from target)
    rw [unitColors, other]
    simp [setUnitColor, target, unitColors]

variable (G : Graph V) (blocks : B → Finset V) (missing : V → C)
variable (light : B → V → Prop) (layout : UnitLayout U V)

def optionMarks {T : Type z} (weight : T → UnitMark U C → Nat) (t : T) :
    Finset (UnitMark U C) := Finset.univ.filter (fun m => 0 < weight t m)

def optionContributor {T : Type z} (weight : T → UnitMark U C → Nat)
    (t : T) (v : U) (entry : Entry C (UnitMark U C)) : Option (UnitMark U C) :=
  let m := (v,entry.value)
  if entry.identifiedBy m ∧ 0 < weight t m then some m else none

omit [DecidableEq U] [DecidableEq C] in
theorem optionContributor_valid {T : Type z} (weight : T → UnitMark U C → Nat)
    {t : T} {v : U} {e : Entry C (UnitMark U C)} {m : UnitMark U C}
    (entry : optionContributor weight t v e = some m) :
    m.1 = v ∧ e.identifiedBy m ∧ m ∈ optionMarks weight t := by
  dsimp only [optionContributor] at entry
  split at entry
  · rename_i good
    obtain ⟨key, weight⟩ := good
    have exactM := Option.some.inj entry
    subst m
    exact ⟨rfl, key, Finset.mem_filter.mpr ⟨Finset.mem_univ _,weight⟩⟩
  · cases entry

def entriesIdentified (s : UnitAssignment U C) : Prop :=
  ∀ v e, s v = some e → e.identifiedBy (v,e.value)

def optionScore {T : Type z} (weight : T → UnitMark U C → Nat) (s : U → Option C) (t : T) : Nat :=
  ∑ v, (s v).elim 0 (fun c => weight t (v,c))

omit [DecidableEq U] [DecidableEq C] [Fintype C] in
theorem option_entry_score {T : Type z} (weight : T → UnitMark U C → Nat)
    (s : UnitAssignment U C) (identified : entriesIdentified s) (t : T) :
    weightedScore (optionContributor weight) weight s t = optionScore weight (unitColors s) t := by
  apply Finset.sum_congr rfl
  intro v _
  cases entry : s v with
  | none => simp [scoreTerm, assignedMark, unitColors, entry]
  | some e =>
    have key := identified v e entry
    by_cases positive : 0 < weight t (v,e.value)
    · simp [scoreTerm, assignedMark, optionContributor, unitColors, entry, key, positive]
    · have zero : weight t (v,e.value)=0 := by omega
      simp [scoreTerm, assignedMark, optionContributor, unitColors, entry, key, zero]

def unitContributor := optionContributor (unitWeight G blocks missing light layout)

def unitScore := optionScore (unitWeight G blocks missing light layout)

omit [DecidableEq U] [DecidableEq C] [Fintype B] in
theorem unitContributor_valid {t : UnitTest B C} {v : U} {e : Entry C (UnitMark U C)} {m : UnitMark U C}
    (entry : unitContributor G blocks missing light layout t v e = some m) :
    m.1 = v ∧ e.identifiedBy m ∧ m ∈ allUnitMarks G blocks missing light layout t :=
  optionContributor_valid (unitWeight G blocks missing light layout) entry

omit [DecidableEq U] [DecidableEq C] [Fintype C] [Fintype B] in
theorem entry_score (s : UnitAssignment U C) (identified : entriesIdentified s) (t : UnitTest B C) :
    weightedScore (unitContributor G blocks missing light layout)
      (unitWeight G blocks missing light layout) s t =
    unitScore G blocks missing light layout (unitColors s) t :=
  option_entry_score (unitWeight G blocks missing light layout) s identified t

omit [DecidableEq C] [Fintype C] in
theorem entriesIdentified_after_write {Q : Nat} (next : Finset U → U)
    (choices : (U → Option C) → U → Fin Q ↪ C) (s : UnitAssignment U C) (i : Fin Q)
    (prior : entriesIdentified s) : entriesIdentified (written (unitReplayRule next choices) s i) := by
  intro v e written
  by_cases same : v = (unitReplayRule next choices).next s
  · subst v
    rw [written_at_next] at written
    obtain rfl := Option.some.inj written
    rfl
  · rw [written_at_other _ _ _ same] at written
    exact prior v e written

end
end WeakTotalColoring.DenseAssignments

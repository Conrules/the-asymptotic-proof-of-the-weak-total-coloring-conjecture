import WeakTotalColoring.BinaryCoordinateMixing

namespace WeakTotalColoring.WithinGroupKernel

open BinaryCoordinateMixing FiniteProbability
open scoped Classical

abbrev Label (n : Nat) := Option (Word n)

/-- One binary pass is uniform on the ordinary labels, and fixes the extra label. -/
def binaryPass {n : Nat} : Label n → FiniteProbability (Label n)
  | none => point none
  | some a => (RandomCut.law n).map (fun flips => some (xorWord a flips))

/-- The deterministic interchange between the two binary passes. -/
noncomputable def exchange {n : Nat} (designated : Word n) : Label n → Label n
  | none => some designated
  | some a => open Classical in if a = designated then none else some a

theorem exchange_involutive {n : Nat} (d : Word n) (a : Label n) : exchange d (exchange d a) = a := by
  cases a with
  | none => simp [exchange]
  | some a => by_cases he : a = d <;> simp [exchange, he]

noncomputable def twoPass {n : Nat} (d : Word n) (a : Label n) : FiniteProbability (Label n) :=
  (binaryPass a).bind (fun b => binaryPass (exchange d b))

noncomputable def massAt {A : Type} (P : FiniteProbability A) (a : A) : Rat :=
  P.mass (fun b => @decide (b = a) (Classical.propDecidable _))

@[simp] theorem binaryPass_extra {n : Nat} (a : Label n) :
    massAt (binaryPass a) none = if a = none then 1 else 0 := by
  cases a <;> simp [binaryPass, massAt, mass_const]

theorem binaryPass_ordinary {n : Nat} (a : Label n) (c : Word n) :
    massAt (binaryPass a) (some c) = if a = none then 0 else remainingWeight n := by
  cases a with
  | none => simp [binaryPass, massAt]
  | some a =>
    simp only [binaryPass, massAt, mass_map, Option.some_ne_none, if_false]
    have eq : (fun flips => @decide (some (xorWord a flips) = some c) (Classical.propDecidable _)) =
        fun flips => sameWord (xorWord a flips) c := by
      funext flips
      apply Bool.eq_iff_iff.mpr
      simp
    rw [eq, fairXorWord_mass]

private theorem exchange_eq_none_iff {n : Nat} (d : Word n) (b : Label n) :
    exchange d b = none ↔ b = some d := by
  cases b with
  | none => simp [exchange]
  | some b => by_cases h : b = d <;> simp [exchange, h]

private theorem massAt_bind {A B : Type} (P : FiniteProbability A) (K : A → FiniteProbability B) (c : B) :
    massAt (P.bind K) c = P.expectation (fun a => massAt (K a) c) := by
  classical
  simp only [massAt, ← expectation_indicator, expectation_bind]

theorem twoPass_extra {n : Nat} (d : Word n) (a : Label n) :
    massAt (twoPass d a) none = if a = none then 0 else remainingWeight n := by
  unfold twoPass
  rw [massAt_bind]
  simp only [binaryPass_extra, exchange_eq_none_iff]
  have eq : (fun b : Label n => if b = some d then (1 : Rat) else 0) =
      (fun b => if @decide (b = some d) (Classical.propDecidable _) then 1 else 0) := by
    funext b
    by_cases h : b = some d <;> simp [h]
  rw [eq, expectation_indicator]
  exact binaryPass_ordinary a d

theorem twoPass_ordinary {n : Nat} (d : Word n) (a : Label n) (c : Word n) :
    massAt (twoPass d a) (some c) =
      if a = none then remainingWeight n else (1 - remainingWeight n) * remainingWeight n := by
  classical
  unfold twoPass
  rw [massAt_bind]
  simp only [binaryPass_ordinary, exchange_eq_none_iff]
  have eq : (fun b : Label n => if b = some d then (0 : Rat) else remainingWeight n) =
      (fun b => (if !(@decide (b = some d) (Classical.propDecidable _)) then (1 : Rat) else 0) * remainingWeight n) := by
    funext b
    by_cases h : b = some d <;> simp [h]
  rw [eq, expectation_mul_right, expectation_indicator, mass_not]
  change (1 - massAt (binaryPass a) (some d)) * remainingWeight n = _
  rw [binaryPass_ordinary]
  by_cases h : a = none
  · simp [h, show (1 : Rat) - 0 = 1 by grind, Rat.one_mul]
  · simp [h]

end WeakTotalColoring.WithinGroupKernel

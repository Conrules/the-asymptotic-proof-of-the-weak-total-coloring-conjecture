import WeakTotalColoringMathlib.WithinGroupInitialization
import WeakTotalColoringMathlib.WithinGroupPalette
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel
open scoped Classical
noncomputable section

variable {n : Nat}

/-- Agreement in the coordinates already processed by the binary pass. -/
def Agree (r : Nat) (a c : Word n) : Prop :=
  ∀ i : Fin n, i.val < r → a i = c i

theorem agree_zero (a c : Word n) : Agree 0 a c := fun _ h => (Nat.not_lt_zero _ h).elim

theorem agree_all (a c : Word n) : Agree n a c ↔ a = c := by
  constructor
  · intro h
    funext i
    exact h i i.isLt
  · rintro rfl _ _
    rfl

theorem agree_succ (i : Fin n) (a c : Word n) :
    Agree (i.val+1) a c ↔ Agree i.val a c ∧ a i = c i := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (Nat.lt_succ_self _)⟩
  · rintro ⟨agrees, last⟩ j hj
    by_cases same : j = i
    · simpa only [same] using last
    · have different : j.val ≠ i.val := fun eq => same (Fin.ext eq)
      exact agrees j (by omega)

theorem agree_flip (i : Fin n) (a c : Word n) :
    Agree i.val (flipWord i a) c ↔ Agree i.val a c := by
  have unchanged (j : Fin n) (hj : j.val < i.val) : flipWord i a j = a j :=
    flipWord_off _ _ _ (fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h))
  exact ⟨fun h j hj => (unchanged j hj).symm.trans (h j hj),
    fun h j hj => (unchanged j hj).trans (h j hj)⟩

theorem agree_succ_flip (i : Fin n) (a c : Word n) :
    Agree (i.val+1) (flipWord i a) c ↔ Agree i.val a c ∧ a i ≠ c i := by
  rw [agree_succ, agree_flip, flipWord_at]
  cases a i <;> cases c i <;> simp

abbrev weight (r : Nat) : ℝ := (remainingWeight r : ℝ)

theorem weight_pos (r : Nat) : 0 < weight r := by
  rw [weight, remainingWeight_real_eq]
  positivity

theorem weight_le_one (r : Nat) : weight r ≤ 1 := by
  rw [weight, remainingWeight_real_eq]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using (show (1 : ℝ) ≤ (↑(2 ^ r : Nat) : ℝ) by exact_mod_cast Nat.one_le_pow r 2 (by decide))

theorem weight_halve (i : Fin n) : weight (n-i.val) = weight (n-(i.val+1))/2 := by
  have h := i.isLt
  have parts : n-i.val = n-(i.val+1)+1 := by omega
  rw [parts]
  simp only [weight, remainingWeight_succ, Rat.cast_div, Rat.cast_ofNat]

/-- The probability of a final ordinary label after the remaining coordinates are randomized. -/
def ordinaryKernel (r : Nat) (c a : Word n) : ℝ :=
  if Agree r a c then weight (n-r) else 0

theorem ordinaryKernel_range (r : Nat) (c a : Word n) :
    0 ≤ ordinaryKernel r c a ∧ ordinaryKernel r c a ≤ 1 := by
  by_cases same : Agree r a c
  · simp only [ordinaryKernel, if_pos same]
    exact ⟨(weight_pos (n-r)).le, weight_le_one (n-r)⟩
  · simp [ordinaryKernel, same]

theorem ordinaryKernel_initial (c a : Word n) :
    ordinaryKernel 0 c a = weight n := by
  simp [ordinaryKernel, agree_zero]

theorem ordinaryKernel_terminal (c a : Word n) :
    ordinaryKernel n c a = if a = c then 1 else 0 := by
  simp [ordinaryKernel, agree_all, weight]

theorem ordinaryKernel_round (i : Fin n) (c a : Word n) :
    ordinaryKernel i.val c a =
      (ordinaryKernel (i.val+1) c a + ordinaryKernel (i.val+1) c (flipWord i a))/2 := by
  by_cases agrees : Agree i.val a c
  · by_cases same : a i = c i
    · have first := (agree_succ i a c).mpr ⟨agrees, same⟩
      have other := fun h => ((agree_succ_flip i a c).mp h).2 same
      simpa only [ordinaryKernel, if_pos agrees, if_pos first, if_neg other, add_zero] using weight_halve i
    · have first := fun h => same ((agree_succ i a c).mp h).2
      have other := (agree_succ_flip i a c).mpr ⟨agrees, same⟩
      simpa only [ordinaryKernel, if_pos agrees, if_neg first, if_pos other, zero_add] using weight_halve i
  · have first := fun h => agrees ((agree_succ i a c).mp h).1
    have other := fun h => agrees ((agree_succ_flip i a c).mp h).1
    simp only [ordinaryKernel, if_neg agrees, if_neg first, if_neg other, zero_add, zero_div]

/-- One pass keeps the extra label fixed and applies the binary kernel to the ordinary labels. -/
def passKernel (r : Nat) : Label n → Label n → ℝ
  | none, none => 1
  | some c, some a => ordinaryKernel r c a
  | _, _ => 0

theorem passKernel_range (r : Nat) (c a : Label n) :
    0 ≤ passKernel r c a ∧ passKernel r c a ≤ 1 := by
  cases c <;> cases a <;> simp [passKernel, ordinaryKernel_range]

theorem passKernel_terminal (c a : Label n) :
    passKernel n c a = if a = c then 1 else 0 := by
  cases c <;> cases a <;> simp [passKernel, ordinaryKernel_terminal]

theorem passKernel_round (i : Fin n) (c a : Label n) :
    passKernel i.val c a =
      (passKernel (i.val+1) c a + passKernel (i.val+1) c (flipLabel i a))/2 := by
  cases c <;> cases a <;> simp [passKernel, ordinaryKernel_round]

/-- In a large group, the first pass only distinguishes the probability that
the current label reaches the designated ordinary label at the interchange. -/
def firstExtraKernel (d : Word n) (r : Nat) (c a : Label n) : ℝ :=
  match c with
  | none => passKernel r (some d) a
  | some _ => (1 - passKernel r (some d) a)*weight n

theorem firstExtraKernel_range (d : Word n) (r : Nat) (c a : Label n) :
    0 ≤ firstExtraKernel d r c a ∧ firstExtraKernel d r c a ≤ 1 := by
  have p := passKernel_range r (some d) a
  cases c with
  | none => exact p
  | some c =>
    simp only [firstExtraKernel]
    have left : 0 ≤ 1-passKernel r (some d) a := sub_nonneg.mpr p.2
    exact ⟨mul_nonneg left (weight_pos n).le,
      (mul_le_of_le_one_right left (weight_le_one n)).trans (sub_le_self _ p.1)⟩

theorem firstExtraKernel_round (d : Word n) (i : Fin n) (c a : Label n) :
    firstExtraKernel d i.val c a =
      (firstExtraKernel d (i.val+1) c a + firstExtraKernel d (i.val+1) c (flipLabel i a))/2 := by
  cases c with
  | none => exact passKernel_round i (some d) a
  | some c =>
    simp only [firstExtraKernel]
    rw [passKernel_round i (some d) a]
    ring

/-- Across the deterministic interchange the before-kernel is evaluated at the exchanged label. -/
theorem firstExtraKernel_end (d : Word n) (c a : Label n) :
    firstExtraKernel d n c a = passKernel 0 c (exchange d a) := by
  cases a with
  | none => cases c <;> simp [firstExtraKernel, passKernel, exchange, ordinaryKernel_initial]
  | some a =>
    by_cases designated : a = d <;> cases c <;>
      simp [firstExtraKernel, passKernel, exchange, ordinaryKernel_initial, ordinaryKernel_terminal,
        designated]

theorem firstExtraKernel_initial (d : Word n) (c a : Label n) :
    firstExtraKernel d 0 c a = (massAt (twoPass d a) c : ℝ) := by
  cases c with
  | none =>
    rw [twoPass_extra]
    cases a <;> simp [firstExtraKernel, passKernel, ordinaryKernel_initial]
  | some c =>
    rw [twoPass_ordinary]
    cases a <;> simp [firstExtraKernel, passKernel, ordinaryKernel_initial]

end
end WeakTotalColoring.WithinGroupPalette

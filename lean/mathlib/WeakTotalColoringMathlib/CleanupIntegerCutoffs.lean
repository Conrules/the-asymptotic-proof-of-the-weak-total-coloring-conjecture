import Mathlib.Algebra.Order.Floor.Semiring
import WeakTotalColoringMathlib.CleanupMeanRates

namespace WeakTotalColoring.CleanupSampling

noncomputable section

/-- Round the sampled slot cutoffs to integers and keep the Chernoff slack. -/
theorem cleanup_slot_cutoffs {γ : ℝ} (_γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (d : Nat)
    (margin : (6 : ℝ) ≤ γ * (d : ℝ)) :
    let lo := ⌈(1 - γ / 2) * (d : ℝ)⌉₊
    let hi := ⌊(1 + γ / 2) * (d : ℝ)⌋₊
    (lo : ℝ) ≤ (1 - γ / 3) * (d : ℝ) ∧
      (1 + γ / 3) * (d : ℝ) ≤ (hi : ℝ) := by
  have nonneg : 0 ≤ (1 - γ / 2) * (d : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have lower := Nat.ceil_lt_add_one nonneg
  have upper := Nat.lt_floor_add_one ((1 + γ / 2) * (d : ℝ))
  constructor <;> linarith only [lower, upper, margin]

/-- The second degree completion puts every degree in the initial window. -/
theorem filled_degree_window {γ : ℝ} (γ0 : 0 ≤ γ) (_γ1 : γ ≤ 1) (d degree : Nat)
    (upper : degree ≤ ⌊(1 + γ / 2) * (d : ℝ)⌋₊) :
    let low := ⌈(1 - γ / 2) * (d : ℝ)⌉₊
    let completed := if degree < low then d else degree
    (1 - γ) * (d : ℝ) ≤ (completed : ℝ) ∧
      (completed : ℝ) ≤ (1 + γ) * (d : ℝ) := by
  let low := ⌈(1 - γ / 2) * (d : ℝ)⌉₊
  have d0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have buffer : 0 ≤ γ * (d : ℝ) := mul_nonneg γ0 d0
  change (1 - γ) * (d : ℝ) ≤ ((if degree < low then d else degree : Nat) : ℝ) ∧ _
  by_cases missing : degree < low
  · rw [if_pos missing]
    constructor <;> linarith only [buffer]
  · rw [if_neg missing]
    have lo : (1 - γ / 2) * (d : ℝ) ≤ (degree : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_not_gt missing)
    have hi : (degree : ℝ) ≤ (1 + γ / 2) * (d : ℝ) :=
      (by exact_mod_cast upper : (degree : ℝ) ≤ (⌊(1 + γ / 2) * (d : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    constructor <;> linarith only [buffer, lo, hi]

end
end WeakTotalColoring.CleanupSampling

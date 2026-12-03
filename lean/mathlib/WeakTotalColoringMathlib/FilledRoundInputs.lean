import WeakTotalColoring.FillLowSlots
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential

namespace WeakTotalColoring.ConflictCleanup

open DegreeCompletion

universe u v
variable {S : Type u} {I : Type v} {H : MultiHypergraph S I}

theorem filled_slot_degree_band (sample : ConflictCleanup H) {k d : Nat} (zero : Fin k)
    {γ : ℝ} (γ0 : 0 ≤ γ)
    (degreeCap : sample.degreeLimit = ⌊(1+γ/2)*(d : ℝ)⌋₊)
    (s : CopiedSlot S k d) :
    let F := sample.filledHost zero d ⌈(1-γ/2)*(d : ℝ)⌉₊
    F.degree s ≤ ⌊(1+γ/2)*(d : ℝ)⌋₊ ∧
      (d : ℝ)*(1-γ) ≤ (F.degree s : ℝ) ∧ (F.degree s : ℝ) ≤ (d : ℝ)*(1+γ) := by
  have d0 : 0 ≤ (d : ℝ) := by positivity
  have threshold : ⌈(1-γ/2)*(d : ℝ)⌉₊ ≤ d := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg γ0 d0])
  have dCap : d ≤ ⌊(1+γ/2)*(d : ℝ)⌋₊ := Nat.le_floor (by nlinarith only [mul_nonneg γ0 d0])
  have countCap :
      (sample.filledHost zero d ⌈(1-γ/2)*(d : ℝ)⌉₊).degree s ≤ ⌊(1+γ/2)*(d : ℝ)⌋₊ := by
    rw [sample.filledHost_degree zero threshold]
    split
    · exact dCap
    · exact (sample.retained_degree_le s.1).trans_eq degreeCap
  have low :
      (1-γ/2)*(d : ℝ) ≤ ((sample.filledHost zero d ⌈(1-γ/2)*(d : ℝ)⌉₊).degree s : ℝ) := by
    rw [sample.filledHost_degree zero threshold]
    split
    · nlinarith only [mul_nonneg γ0 d0]
    · rename_i notLow
      have h : (⌈(1-γ/2)*(d : ℝ)⌉₊ : ℝ) ≤ (sample.retained.degree s.1 : ℝ) := by
        exact_mod_cast Nat.le_of_not_gt notLow
      exact (Nat.le_ceil _).trans h
  have capReal : ((sample.filledHost zero d ⌈(1-γ/2)*(d : ℝ)⌉₊).degree s : ℝ) ≤
      (⌊(1+γ/2)*(d : ℝ)⌋₊ : ℝ) := by exact_mod_cast countCap
  refine ⟨countCap, ?_, ?_⟩
  · nlinarith only [low, mul_nonneg γ0 d0]
  · have hf := Nat.floor_le (show 0 ≤ (1+γ/2)*(d : ℝ) by positivity)
    nlinarith only [hf, capReal, mul_nonneg γ0 d0]

theorem filled_slot_degree_positive (sample : ConflictCleanup H) {k d : Nat} (zero : Fin k)
    {γ : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (d0 : 0 < d)
    (s : CopiedSlot S k d) :
    0 < (sample.filledHost zero d ⌈(1-γ/2)*(d : ℝ)⌉₊).degree s := by
  have D0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have threshold : ⌈(1-γ/2)*(d : ℝ)⌉₊ ≤ d := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg γ0 D0.le])
  rw [sample.filledHost_degree zero threshold]
  split
  · exact d0
  · rename_i notLow
    have pos : 0 < (1-γ/2)*(d : ℝ) := mul_pos (by linarith) D0
    exact (Nat.one_le_ceil_iff.mpr pos).trans (Nat.le_of_not_gt notLow)

theorem filled_static_neighbor_cap (k d : Nat) {γ w : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (w0 : 0 ≤ w) :
    ((k*⌊(1+γ/2)*(d : ℝ)⌋₊ + ⌊w*(d : ℝ)⌋₊ : Nat) : ℝ) ≤ (2*(k : ℝ)+w)*(d : ℝ) := by
  push_cast
  have cap := Nat.floor_le (show 0 ≤ (1+γ/2)*(d : ℝ) by positivity)
  have scaled := mul_le_mul_of_nonneg_right (show 1+γ/2 ≤ 2 by linarith) (Nat.cast_nonneg d)
  have slots := mul_le_mul_of_nonneg_left (cap.trans scaled) (show 0 ≤ (k : ℝ) by positivity)
  have conflict := Nat.floor_le (show 0 ≤ w*(d : ℝ) by positivity)
  nlinarith only [slots, conflict]

end WeakTotalColoring.ConflictCleanup

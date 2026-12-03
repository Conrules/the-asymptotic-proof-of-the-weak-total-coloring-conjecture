import WeakTotalColoringMathlib.KempeAbsence
import WeakTotalColoringMathlib.OldColoringPotentials
import WeakTotalColoringMathlib.ReserveMissingLoad

namespace WeakTotalColoring.OldColoringBasic

open GraphFinsets MissingColorStats
open scoped Classical BigOperators

noncomputable section

universe u v
variable {V : Type u} {G : Graph V} {D : Nat}

/-- The linear potential `W_t` with the diagonal omitted. -/
def overlapWeight (G : Graph V) (x y : V) : ℝ :=
  if y = x then 0 else (G.codegree x y : ℝ)

def codegreePotential [DecidableEq V] (G : Graph V) (p : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.vertices.toFinset, overlapWeight G x y * p y

theorem codegreePotential_terminal [DecidableEq V] (missing : V → Fin (D + 1)) (x : V) :
    codegreePotential G (fun y => if missing y = missing x then 1 else 0) x =
      ∑ v ∈ neighbors G x, (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : Nat) : ℝ) := by
  rw [ReserveTargetTests.missingLoad_real_eq_codegreeSum]
  unfold codegreePotential
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : y = x <;> by_cases hc : missing y = missing x <;> simp [overlapWeight, he, hc]

/-- Terminal tests imply both missing-color conclusions and the exact
arc-weight inequalities. This statement records the interface between
the simultaneous rounds and the fractional construction. -/
theorem terminal_bounds [DecidableEq V] {T : Type v} (regular : G.Regular D) (missing : V → Fin (D + 1))
    (group : Fin (D + 1) → T) (active : V → Finset V)
    (adjacent : ∀ v y, y ∈ active v → G.Adj v y)
    (groupNeighbors : ∀ x,
      ((neighbors G x).filter (fun y => group (missing y) = group (missing x))).card ≤ groupNeighborCap)
    (codegreeTest : ∀ x, codegreePotential G (fun y => if missing y = missing x then 1 else 0) x ≤ 1.001 * D)
    (occupancy : ∀ x, (0.631 : ℝ) * D + groupNeighborCap ≤
      KempeOccupancy.potential G active (fun y => if missing y = missing x then 1 else 0) x)
    (absence : ∀ x, KempeAbsence.potential (G := G) (fun c y => if missing y = c then 1 else 0) x ≤ 0.608 * D) :
    ∀ x, (ReserveTargetTests.missingRow (G := G) missing x (missing x)).length ≤ groupNeighborCap ∧
      (∑ v ∈ neighbors G x, (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : Nat) : ℝ)) ≤
        1.001 * D ∧
      (1.01079 : ℚ) * D ≤ tailWeight G missing active x + centerWeight G missing active x ∧
      tailWeight G missing active x ≤ (0.99 : ℚ) * D := by
  intro x
  have near : (matchingLeaves G missing x (missing x)).card ≤ groupNeighborCap :=
    (same_missing_count_le_group G missing group x).trans (groupNeighbors x)
  have hAbs := absence x
  rw [KempeAbsence.potential_terminal] at hAbs
  have available : (0.39 : ℚ) * D ≤ (availableColors G missing x).card := by
    apply available_ge_of_absent_le (D := D) G missing (Fintype.card_fin _) x
    convert hAbs using 3
    ext c
    simp
  have exactWeight := weight_bounds_of_terminal G missing active regular adjacent x
    (by
      convert occupancy x using 2
      funext y
      by_cases he : missing y = missing x <;> simp [he]) near available
  refine ⟨?_, ?_, exactWeight⟩
  · rw [ReserveTargetTests.missingRow_length_eq_filter_card]
    convert near using 2
    ext y
    simp [matchingLeaves, mem_neighbors]
  · rw [← codegreePotential_terminal]
    exact codegreeTest x

end

end WeakTotalColoring.OldColoringBasic

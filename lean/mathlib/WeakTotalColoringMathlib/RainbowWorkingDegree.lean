import WeakTotalColoringMathlib.NibbleBinaryPlan
import WeakTotalColoringMathlib.DyadicDegreeScale

namespace WeakTotalColoring.Rainbow.Layered

open Talagrand.NibbleConcentration
noncomputable section

/-- A dyadic working degree for independent thinning. -/
abbrev workingDegree (D : Nat) : Nat := dyadicDegreeRoot D 16

theorem workingDegree_pos (D : Nat) : 0 < workingDegree D := dyadicDegreeRoot_pos D 16

theorem workingDegree_band {D : Nat} (positive : 0 < D) :
    workingDegree D^16 ≤ D ∧ D ≤ 2^16*workingDegree D^16 := by
  obtain ⟨low, high⟩ := dyadicDegreeRoot_power_bounds positive (scale := 16) (by decide)
  exact ⟨low, high.le⟩

theorem workingDegree_eventually_ge (cutoff : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, cutoff ≤ workingDegree D :=
  eventually_dyadicDegreeRoot_ge 16 cutoff (by decide)

theorem workingDegree_log_bounds (D : Nat) :
    binaryScale (workingDegree D) ≤ binaryScale D ∧ binaryScale D ≤ 16*binaryScale (workingDegree D) := by
  unfold binaryScale workingDegree dyadicDegreeRoot
  rw [Nat.log2_two_pow]
  omega

theorem workingDegree_deficit_le (r D : Nat) :
    (D : ℝ)/(binaryScale (workingDegree D) : ℝ)^r ≤
      (16 : ℝ)^r * ((D : ℝ)/(binaryScale D : ℝ)^r) := by
  let L := (binaryScale (workingDegree D) : ℝ)
  let B := (binaryScale D : ℝ)
  have L0 : 0 < L := Nat.cast_pos.mpr (binaryScale_pos _)
  have B0 : 0 < B := Nat.cast_pos.mpr (binaryScale_pos _)
  have maxB : B ≤ 16*L := by
    change (binaryScale D : ℝ) ≤ 16*(binaryScale (workingDegree D) : ℝ)
    exact_mod_cast (workingDegree_log_bounds D).2
  have inv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) D)
    (show 0 < B^r by positivity) (pow_le_pow_left₀ B0.le maxB r)
  change (D : ℝ)/L^r ≤ (16 : ℝ)^r*((D : ℝ)/B^r)
  calc
    _ = (16 : ℝ)^r * ((D : ℝ)/(16*L)^r) := by rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left inv (by positivity)

end
end WeakTotalColoring.Rainbow.Layered

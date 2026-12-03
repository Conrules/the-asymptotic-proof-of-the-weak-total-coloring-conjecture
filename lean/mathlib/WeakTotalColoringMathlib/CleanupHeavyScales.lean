import Mathlib.Algebra.Order.Floor.Semiring
import WeakTotalColoringMathlib.CleanupParameterMargins

namespace WeakTotalColoring.CleanupSampling

noncomputable section

/-- The heavy-item double counts give constant caps when codegree is
at most a sufficiently small multiple of the degree. The integer
thresholds here also meet the sampling cutoff θD. -/
theorem exists_heavy_cutoff_scales {θ : ℝ} (θ0 : 0 < θ) (b k rowFactor : Nat) (b0 : 0 < b) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ heavyCap heavySlotCap D₀ : Nat, 0 < D₀ ∧
      ∀ D : Nat, D₀ ≤ D →
      let upper := ⌊θ * (D : ℝ)⌋₊
      let T := ⌊θ * (D : ℝ) / (2 * (b : ℝ))⌋₊
      let B := ⌊μ * (D : ℝ)⌋₊
      0 < T ∧ b * T ≤ upper ∧
        2 * (rowFactor * D * b) * B ≤ T * T ∧
        2 * (rowFactor * D * b) ≤ heavyCap * T ∧
        b * D * k ≤ heavySlotCap * (upper + 1) ∧
        (upper : ℝ) ≤ θ * (D : ℝ) := by
  let c := θ / (4 * (b : ℝ))
  have bR : 0 < (b : ℝ) := by exact_mod_cast b0
  have c0 : 0 < c := by dsimp [c]; positivity
  let u := (rowFactor : ℝ) * (b : ℝ)
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  let μ := c ^ 2 / (2 * (u + 1))
  have μ0 : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨heavyCap, partners⟩ := exists_nat_gt (2 * u / c)
  obtain ⟨heavySlotCap, slots⟩ := exists_nat_gt ((b : ℝ) * (k : ℝ) / θ)
  obtain ⟨lower, large⟩ := exists_nat_gt (1 / c)
  refine ⟨μ, μ0, heavyCap, heavySlotCap, lower + 1, by omega, ?_⟩
  intro D hD
  have D0 : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have minimum : 1 ≤ c * (D : ℝ) := by
    have cast : (lower : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show lower ≤ D by omega)
    exact ((div_le_iff₀ c0).mp (large.le.trans cast)).trans_eq (mul_comm _ _)
  let upper := ⌊θ * (D : ℝ)⌋₊
  let T := ⌊θ * (D : ℝ) / (2 * (b : ℝ))⌋₊
  let B := ⌊μ * (D : ℝ)⌋₊
  have split : θ * (D : ℝ) / (2 * (b : ℝ)) = 2 * (c * (D : ℝ)) := by
    dsimp [c]
    field_simp [bR.ne']
    ring
  have lT : c * (D : ℝ) ≤ (T : ℝ) := by
    have floor := Nat.lt_floor_add_one (θ * (D : ℝ) / (2 * (b : ℝ)))
    change θ * (D : ℝ) / (2 * (b : ℝ)) < (T : ℝ) + 1 at floor
    rw [split] at floor
    linarith only [floor, minimum]
  have uT : (T : ℝ) ≤ θ * (D : ℝ) / (2 * (b : ℝ)) := Nat.floor_le (by positivity)
  have boundT : 0 < T := by
    exact_mod_cast (mul_pos c0 D0).trans_le lT
  have upB : (B : ℝ) ≤ μ * (D : ℝ) := Nat.floor_le (by positivity)
  have up : (upper : ℝ) ≤ θ * (D : ℝ) := Nat.floor_le (by positivity)
  have upNext : θ * (D : ℝ) ≤ (upper : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have floorCut : b * T ≤ upper := by
    apply Nat.le_floor
    have scaled := mul_le_mul_of_nonneg_left uT bR.le
    have rhs : (b : ℝ) * (θ * (D : ℝ) / (2 * (b : ℝ))) = θ * (D : ℝ) / 2 := by field_simp
    rw [rhs] at scaled
    have nn : 0 ≤ θ * (D : ℝ) := by positivity
    push_cast
    linarith only [scaled, nn]
  have smallMu : (2 * u) * μ ≤ c ^ 2 := by
    calc
      _ ≤ (2 * (u + 1)) * μ := mul_le_mul_of_nonneg_right (by linarith) μ0.le
      _ = _ := by dsimp [μ]; field_simp
  have smallCodegree : 2 * (rowFactor * D * b) * B ≤ T * T := by
    have real : (2 : ℝ) * ((rowFactor : ℝ) * (D : ℝ) * (b : ℝ)) * (B : ℝ) ≤ (T : ℝ) * (T : ℝ) := by
      calc
        _ ≤ 2 * ((rowFactor : ℝ) * (D : ℝ) * (b : ℝ)) * (μ * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left upB (by positivity)
        _ = ((2 * u) * μ) * (D : ℝ) ^ 2 := by dsimp [u]; ring
        _ ≤ c ^ 2 * (D : ℝ) ^ 2 := mul_le_mul_of_nonneg_right smallMu (by positivity)
        _ = (c * (D : ℝ)) * (c * (D : ℝ)) := by ring
        _ ≤ _ := mul_le_mul lT lT (by positivity) (Nat.cast_nonneg _)
    exact_mod_cast real
  have partnerCapacity : 2 * (rowFactor * D * b) ≤ heavyCap * T := by
    have scale := (div_le_iff₀ c0).mp partners.le
    have real : (2 : ℝ) * ((rowFactor : ℝ) * (D : ℝ) * (b : ℝ)) ≤ (heavyCap : ℝ) * (T : ℝ) := by
      calc
        _ = (2 * u) * (D : ℝ) := by dsimp [u]; ring
        _ ≤ ((heavyCap : ℝ) * c) * (D : ℝ) := mul_le_mul_of_nonneg_right scale D0.le
        _ = (heavyCap : ℝ) * (c * (D : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lT (Nat.cast_nonneg _)
    exact_mod_cast real
  have slotCapacity : b * D * k ≤ heavySlotCap * (upper + 1) := by
    have scale := (div_le_iff₀ θ0).mp slots.le
    have real : (b : ℝ) * (D : ℝ) * (k : ℝ) ≤ (heavySlotCap : ℝ) * ((upper : ℝ) + 1) := by
      calc
        _ = ((b : ℝ) * (k : ℝ)) * (D : ℝ) := by ring
        _ ≤ ((heavySlotCap : ℝ) * θ) * (D : ℝ) := mul_le_mul_of_nonneg_right scale D0.le
        _ = (heavySlotCap : ℝ) * (θ * (D : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left upNext (Nat.cast_nonneg _)
    exact_mod_cast real
  exact ⟨boundT, floorCut, smallCodegree, partnerCapacity, slotCapacity, up⟩

end
end WeakTotalColoring.CleanupSampling

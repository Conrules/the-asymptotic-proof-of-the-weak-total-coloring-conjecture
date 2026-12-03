import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.OptionTable

noncomputable section

variable {ρ z : ℚ}

/-- The ideal one-round update of either fractional load. -/
def loadStep (ρ z : ℚ) : ℚ := z * (1 - ρ) / (1 - ρ * z)

theorem one_sub_loadStep (ρ z : ℚ) (good : 0 < 1 - ρ * z) :
    1 - loadStep ρ z = (1 - z) / (1 - ρ * z) := by
  let den := 1 - ρ * z
  have h : den ≠ 0 := good.ne'
  change 1 - z * (1 - ρ) / den = (1 - z) / den
  apply (eq_div_iff h).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ h]
  unfold den
  ring

/-- Integer trimming loses at most one option. After renormalizing the
resulting positive row, the reciprocal weight has the stated explicit cap. -/
theorem trim_weight_upper {oldSize minSize : Nat} {factor : ℚ}
    (minPos : 0 < minSize) (minLe : minSize ≤ oldSize)
    (positive : 0 < factor - 1 / (minSize : ℚ)) :
    let newSize := ⌊(oldSize : ℚ) * factor⌋₊
    0 < newSize ∧
      1 / (newSize : ℚ) ≤ (1 / (oldSize : ℚ)) / (factor - 1 / (minSize : ℚ)) := by
  let cap := factor - 1 / (minSize : ℚ)
  let newSize := ⌊(oldSize : ℚ) * factor⌋₊
  have oldPos : (0 : ℚ) < oldSize := by exact_mod_cast minPos.trans_le minLe
  have minPosRat : (0 : ℚ) < minSize := by exact_mod_cast minPos
  have base : (minSize : ℚ) ≤ oldSize := by exact_mod_cast minLe
  have mayLose : (oldSize : ℚ) * factor < (newSize : ℚ) + 1 :=
    Nat.lt_floor_add_one ((oldSize : ℚ) * factor)
  have enough : 1 ≤ (oldSize : ℚ) / (minSize : ℚ) :=
    (le_div_iff₀ minPosRat).mpr (by simpa only [one_mul] using base)
  have size : (oldSize : ℚ) * cap ≤ newSize := by
    have eq : (oldSize : ℚ) * cap = (oldSize : ℚ) * factor - (oldSize : ℚ) / minSize := by
      dsimp [cap]
      ring
    rw [eq]
    linarith only [mayLose, enough]
  have newPos : (0 : ℚ) < newSize := (mul_pos oldPos positive).trans_le size
  refine ⟨by exact_mod_cast newPos, ?_⟩
  change (1 : ℚ) / newSize ≤ (1 / (oldSize : ℚ)) / cap
  apply (div_le_div_of_nonneg_left zero_le_one (mul_pos oldPos positive) size).trans_eq
  rw [div_div]

theorem trimmed_load_bound {E : Type*} (options kept : Finset E) (subset : kept ⊆ options)
    (oldWeight newWeight : E → ℚ) {cap : ℚ} (positive : 0 < cap)
    (nonneg : ∀ e ∈ options, 0 ≤ oldWeight e)
    (weight : ∀ e ∈ kept, newWeight e ≤ oldWeight e / cap) :
    ∑ e ∈ kept, newWeight e ≤ (∑ e ∈ options, oldWeight e) / cap := by
  calc
    _ ≤ ∑ e ∈ kept, oldWeight e / cap := Finset.sum_le_sum weight
    _ ≤ ∑ e ∈ options, oldWeight e / cap := Finset.sum_le_sum_of_subset_of_nonneg subset
      (fun e he _ => div_nonneg (nonneg e he) positive.le)
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Explicit additive error in the load recurrence after a round and
renormalization. The denominator loss includes any trimming and rounding. -/
theorem normalized_load_recurrence {ρ z b eta loss floor : ℚ}
    (rho0 : 0 ≤ ρ) (rho1 : ρ < 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (eta0 : 0 ≤ eta) (loss0 : 0 ≤ loss) (positive : 0 < floor)
    (nominalLower : floor ≤ (1 - ρ * z) * b) (small : 2 * loss ≤ floor) :
    z * b * (1 - ρ + eta) / ((1 - ρ * z) * b - loss) ≤
      loadStep ρ z + 2 * eta / floor + 2 * loss / floor ^ 2 := by
  let a := 1 - ρ * z
  let T := a * b
  let main := z * b * (1 - ρ)
  let extra := z * b * eta
  have t0 : 0 < T := positive.trans_le nominalLower
  have a0 : 0 < a := by
    have h := mul_le_mul_of_nonneg_left z1 rho0
    dsimp [a]
    linarith
  have bPos : 0 < b := by
    by_contra! h
    have zero : b = 0 := le_antisymm h b0
    simp [T, zero] at t0
  have den : 0 < T - loss := by linarith only [nominalLower, small, positive]
  have denLower : floor / 2 ≤ T - loss := by linarith only [nominalLower, small]
  have base : 0 ≤ z * b := mul_nonneg z0 b0
  have base1 : z * b ≤ 1 := by simpa only [one_mul] using mul_le_mul z1 b1 b0 zero_le_one
  have main1 : main ≤ 1 := by
    have h := mul_le_mul base1 (show 1 - ρ ≤ 1 by linarith) (show 0 ≤ 1 - ρ by linarith) zero_le_one
    simpa [main] using h
  have extra1 : extra ≤ eta := by simpa only [extra, one_mul] using mul_le_mul_of_nonneg_right base1 eta0
  have extraBound : extra / (T - loss) ≤ 2 * eta / floor := by
    calc
      _ ≤ eta / (T - loss) := div_le_div_of_nonneg_right extra1 den.le
      _ ≤ eta / (floor / 2) := div_le_div_of_nonneg_left eta0 (by positivity) denLower
      _ = _ := by ring
  have denomProduct : floor ^ 2 / 2 ≤ T * (T - loss) := by
    calc
      _ = floor * (floor / 2) := by ring
      _ ≤ _ := mul_le_mul nominalLower denLower (by positivity) t0.le
  have lossBound : main * loss / (T * (T - loss)) ≤ 2 * loss / floor ^ 2 := by
    have h : main * loss ≤ loss := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right main1 loss0)
    calc
      _ ≤ loss / (T * (T - loss)) :=
        div_le_div_of_nonneg_right h (mul_nonneg t0.le den.le)
      _ ≤ loss / (floor ^ 2 / 2) := div_le_div_of_nonneg_left loss0 (by positivity) denomProduct
      _ = _ := by ring
  have ideal : main / T = loadStep ρ z := by
    change z * b * (1 - ρ) / (a * b) = z * (1 - ρ) / a
    field_simp [a0.ne', bPos.ne']
  have split : z * b * (1 - ρ + eta) / ((1 - ρ * z) * b - loss) =
      main / T + extra / (T - loss) + main * loss / (T * (T - loss)) := by
    change z * b * (1 - ρ + eta) / (T - loss) = _
    field_simp [t0.ne', den.ne']
    unfold T main extra
    ring
  rw [split, ideal]
  exact add_le_add (add_le_add le_rfl extraBound) lossBound

/-- Once below one, the slack grows geometrically until the load hits
the terminal threshold, provided the additive normalization error is
small compared with the starting slack. -/
theorem load_slack_growth {ρ threshold s next error : ℚ}
    (rho0 : 0 < ρ) (rho1 : ρ < 1) (thresh0 : 0 < threshold) (threshLe : threshold ≤ z)
    (z1 : z ≤ 1 - s) (s0 : 0 < s)
    (update : next ≤ loadStep ρ z + error)
    (small : error ≤ ((1 / (1 - ρ * threshold) - 1) / 2) * s) :
    (1 + (1 / (1 - ρ * threshold) - 1) / 2) * (1 - z) ≤ 1 - next := by
  let factor := 1 / (1 - ρ * threshold)
  have zBound : z ≤ 1 := by linarith
  have den : 0 < 1 - ρ * z := by
    have h := mul_le_mul_of_nonneg_left zBound rho0.le
    linarith
  have denLarger : 1 - ρ * z ≤ 1 - ρ * threshold := by
    linarith only [mul_le_mul_of_nonneg_left threshLe rho0.le]
  have denominator : 0 < 1 - ρ * threshold := den.trans_le denLarger
  have belowOne : 1 - ρ * threshold ≤ 1 := by
    linarith only [(mul_pos rho0 thresh0).le]
  have factorOne : 1 ≤ factor := (le_div_iff₀ denominator).mpr (by simpa using belowOne)
  have comparison : factor * (1 - z) ≤ (1 - z) / (1 - ρ * z) := by
    dsimp [factor]
    rw [show 1 / (1 - ρ * threshold) * (1 - z) = (1 - z) / (1 - ρ * threshold) by ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr zBound) den denLarger
  have allowance : ((factor - 1) / 2) * s ≤ ((factor - 1) / 2) * (1 - z) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have errorUpper : error ≤ ((factor - 1) / 2) * (1 - z) := small.trans allowance
  have nextBound : (1 - z) / (1 - ρ * z) - error ≤ 1 - next := by
    rw [← one_sub_loadStep ρ z den]
    linarith
  calc
    _ = factor * (1 - z) - ((factor - 1) / 2) * (1 - z) := by change (1 + (factor - 1) / 2) * _ = _; ring
    _ ≤ (1 - z) / (1 - ρ * z) - error := sub_le_sub comparison errorUpper
    _ ≤ _ := nextBound

end

end WeakTotalColoring.OptionTable


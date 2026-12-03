import WeakTotalColoringMathlib.OptionLoadRecurrence

namespace WeakTotalColoring.OptionTable

noncomputable section

/-- The factor by which the slack grows in each nonterminal narrowing round. -/
def slackMultiplier (ρ level : ℚ) : ℚ := 1 + (1 / (1 - ρ * level) - 1) / 2

theorem slackMultiplier_gt_one {ρ level : ℚ}
    (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (level0 : 0 < level) (level1 : level ≤ 1) :
    1 < slackMultiplier ρ level := by
  have denominator : 0 < 1 - ρ * level := by
    linarith only [ρ1, mul_le_mul_of_nonneg_left level1 ρ0.le,
      show ρ * 1 = ρ by ring]
  have below : 1 - ρ * level < 1 := by linarith only [mul_pos ρ0 level0]
  have greater : (1 : ℚ) < 1 / (1 - ρ * level) :=
    (lt_div_iff₀ denominator).mpr (by simpa only [one_mul] using below)
  unfold slackMultiplier
  linarith

/-- Given the recurrence in every nonterminal round, a fixed number of
rounds suffices once its geometric slack bound exceeds the terminal slack. -/
theorem option_load_hits_threshold (load : Nat → ℚ) (rounds : Nat)
    {ρ level startSlack error : ℚ}
    (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (level0 : 0 < level) (level1 : level ≤ 1)
    (slack0 : 0 < startSlack) (initial : load 0 ≤ 1 - startSlack)
    (smallError : error ≤ ((1 / (1 - ρ * level) - 1) / 2) * startSlack)
    (step : ∀ t < rounds, level ≤ load t → load (t + 1) ≤ loadStep ρ (load t) + error)
    (enough : 1 - level < (slackMultiplier ρ level) ^ rounds * startSlack) :
    ∃ t ≤ rounds, load t < level := by
  let factor := slackMultiplier ρ level
  change 1 - level < factor ^ rounds * startSlack at enough
  have f1 : 1 ≤ factor := (slackMultiplier_gt_one ρ0 ρ1 level0 level1).le
  by_contra! missing
  have inertia (t : Nat) (tLe : t ≤ rounds) : factor ^ t * startSlack ≤ 1 - load t := by
    induction t with
    | zero => simp only [pow_zero, one_mul]; linarith only [initial]
    | succ t ih =>
      have tLt : t < rounds := by omega
      have grow := ih tLt.le
      have lower : startSlack ≤ 1 - load t := by
        have factorPow : 1 ≤ factor ^ t := one_le_pow₀ f1
        exact (show startSlack ≤ factor ^ t * startSlack by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right factorPow slack0.le).trans grow
      have h := load_slack_growth ρ0 ρ1 level0 (missing t tLt.le) (by linarith only [lower])
        slack0 (step t tLt (missing t tLt.le)) smallError
      change factor * (1 - load t) ≤ 1 - load (t + 1) at h
      rw [pow_succ']
      exact (show factor * factor ^ t * startSlack ≤ factor * (1 - load t) by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left grow (zero_le_one.trans f1)).trans h
  linarith only [inertia rounds le_rfl, missing rounds le_rfl, enough]

/-- The ideal load update is monotone on valid loads. -/
theorem loadStep_mono {ρ x y : ℚ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1)
    (order : x ≤ y) (top : y ≤ 1) : loadStep ρ x ≤ loadStep ρ y := by
  have dx : 0 < 1 - ρ * x := by
    have h := mul_le_mul_of_nonneg_left (order.trans top) ρ0
    linarith
  have dy : 0 < 1 - ρ * y := by
    have h := mul_le_mul_of_nonneg_left top ρ0
    linarith
  have diff : loadStep ρ y - loadStep ρ x = (y - x) * (1 - ρ) / ((1 - ρ * y) * (1 - ρ * x)) := by
    let a := 1 - ρ * x
    let b := 1 - ρ * y
    have ea : a ≠ 0 := dx.ne'
    have eb : b ≠ 0 := dy.ne'
    change y * (1 - ρ) / b - x * (1 - ρ) / a = (y - x) * (1 - ρ) / (b * a)
    field_simp [ea, eb]
    unfold a b
    ring
  apply sub_nonneg.mp
  rw [diff]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr order) (by linarith)) (mul_nonneg dy.le dx.le)

/-- A load that has reached the threshold stays there while the other
load catches up, under the same recurrence and a fixed error budget. -/
theorem option_load_below_threshold_stays {ρ level z next error : ℚ}
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) (level1 : level ≤ 1) (below : z ≤ level)
    (step : next ≤ loadStep ρ z + error) (small : error ≤ level - loadStep ρ level) :
    next ≤ level := by
  have h := loadStep_mono ρ0 ρ1 below level1
  linarith only [h, step, small]

end

end WeakTotalColoring.OptionTable


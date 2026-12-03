import WeakTotalColoringMathlib.NibbleRateBounds

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

private theorem scaled_proposal_budget {k h γ ε w : ℝ}
    (step : SmallRoundParameters k h γ ε w) : ε*(2*k+w) ≤ 3*γ/1000 := by
  have h := mul_le_mul_of_nonneg_left (show 2*k+w ≤ 2*(k+w+w^2+1) by
    nlinarith [step.conflict_nonneg, sq_nonneg w]) step.epsilon_nonneg
  linarith only [h, step.epsilon_scale, step.gamma_nonneg]

/-- The slot's next degree is in the paper's widened degree window as
soon as both local counts satisfy the stated mean and deviation bounds. -/
theorem slot_degree_window_of_means {k h γ ε w h' A B EA EB d : ℝ}
    (step : SmallRoundParameters k h γ ε w) (height_loss : h/2 ≤ h')
    (degree_window : A ≤ d ∧ d ≤ A+B)
    (clean_mean : h'*(1-γ)*(1-2*k*γ*ε) ≤ EA ∧ EA ≤ h'*(1+γ)*(1+2*k*γ*ε))
    (deferred_mean : EB ≤ 4*k*(2*k+w)*ε^2*h)
    (clean_dev : |A-EA| ≤ γ*ε*h'/4) (deferred_dev : |B-EB| ≤ γ*ε*h'/4) :
    h'*(1-γ*(1+20*k*ε)) ≤ d ∧ d ≤ h'*(1+γ*(1+20*k*ε)) := by
  have k0 : 0 ≤ k := by linarith [step.rank]
  have γ0 := step.gamma_nonneg
  have ε0 := step.epsilon_nonneg
  have w0 := step.conflict_nonneg
  have h'0 : 0 ≤ h' := by linarith [step.height_pos]
  have γ_le_one : γ ≤ 1 := by linarith [step.gamma_le]
  have t_small := mul_le_mul_of_nonneg_right step.rank (show 0 ≤ γ*ε*h' by positivity)
  rw [one_mul] at t_small
  have perturbation0 : 0 ≤ k*γ*ε*h' := by positivity
  have widen_lower : h'*(1-γ) - 2*k*γ*ε*h' ≤ h'*(1-γ)*(1-2*k*γ*ε) := by
    have cross := mul_nonneg γ0 (show 0 ≤ 2*k*γ*ε*h' by positivity)
    linarith only [cross]
  have widen_upper : h'*(1+γ)*(1+2*k*γ*ε) ≤ h'*(1+γ) + 4*k*γ*ε*h' := by
    have cross := mul_le_mul_of_nonneg_right (show 1+γ ≤ 2 by linarith)
      (show 0 ≤ 2*k*γ*ε*h' by positivity)
    linarith only [cross]
  have deferred_small : EB ≤ (24/1000)*k*γ*ε*h' := by
    calc
      _ ≤ 4*k*(2*k+w)*ε^2*h := deferred_mean
      _ ≤ 4*k*(2*k+w)*ε^2*(2*h') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε*(2*k+w))*(8*k*ε*h') := by ring
      _ ≤ (3*γ/1000)*(8*k*ε*h') :=
        mul_le_mul_of_nonneg_right (scaled_proposal_budget step) (by positivity)
      _ = _ := by ring
  constructor
  · linarith only [degree_window.1, clean_mean.1, (abs_le.mp clean_dev).1,
      widen_lower, t_small, perturbation0]
  · linarith only [degree_window.2, clean_mean.2, (abs_le.mp clean_dev).2, (abs_le.mp deferred_dev).2,
      widen_upper, deferred_small, t_small, perturbation0]

/-- The next conflict degree has the factor 1−ε/2 of the manuscript
after summing the clean and deferred upper bounds and two deviations. -/
theorem item_degree_window_of_means {k h γ ε w h' A B EA EB d : ℝ}
    (step : SmallRoundParameters k h γ ε w) (height_loss : h/2 ≤ h')
    (degree_window : d ≤ A+B)
    (clean_mean : EA ≤ (1-(19/20)*ε)*w*h')
    (deferred_mean : EB ≤ 2*k*(2*k+w)*w*ε^2*h)
    (clean_dev : |A-EA| ≤ ε*w*h'/16) (deferred_dev : |B-EB| ≤ ε*w*h'/16) :
    d ≤ (1-ε/2)*w*h' := by
  have k0 : 0 ≤ k := by linarith [step.rank]
  have ε0 := step.epsilon_nonneg
  have w0 := step.conflict_nonneg
  have h'0 : 0 ≤ h' := by linarith [step.height_pos]
  have scale0 : 0 ≤ ε*w*h' := by positivity
  have deferred_small : EB ≤ (12/100000)*ε*w*h' := by
    calc
      _ ≤ 2*k*(2*k+w)*w*ε^2*h := deferred_mean
      _ ≤ 2*k*(2*k+w)*w*ε^2*(2*h') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε*(2*k+w))*(4*k*ε*w*h') := by ring
      _ ≤ (3*γ/1000)*(4*k*ε*w*h') :=
        mul_le_mul_of_nonneg_right (scaled_proposal_budget step) (by positivity)
      _ = (k*γ)*((12/1000)*ε*w*h') := by ring
      _ ≤ (1/100)*((12/1000)*ε*w*h') :=
        mul_le_mul_of_nonneg_right step.rank_gamma (by positivity)
      _ = _ := by ring
  linarith only [degree_window, clean_mean, deferred_small, (abs_le.mp clean_dev).2,
    (abs_le.mp deferred_dev).2, scale0]

end
end WeakTotalColoring.Talagrand.NibbleConcentration

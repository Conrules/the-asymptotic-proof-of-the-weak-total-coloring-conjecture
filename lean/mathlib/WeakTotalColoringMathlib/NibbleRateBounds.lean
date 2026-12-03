import Mathlib.Analysis.Complex.Exponential

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

/-- Exponential bounds on a single failed Bernoulli trial, using a
quadratic allowance that stays valid up to one half. -/
theorem one_sub_exp_bounds {u : ℝ} (u0 : 0 ≤ u) (u_half : u ≤ 1/2) :
    Real.exp (-(u+2*u^2)) ≤ 1-u ∧ 1-u ≤ Real.exp (-u) := by
  constructor
  · rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hProduct := mul_nonneg (mul_nonneg u0 u0) (show 0 ≤ 1 - 2*u by linarith)
    calc
      1 ≤ (1-u) * (1+u+2*u^2) := by nlinarith only [hProduct]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u+2*u^2)])
        (by linarith)
  · linarith [Real.add_one_le_exp (-u)]

private theorem exp_small_le_one_add_two {u : ℝ} (u0 : 0 ≤ u) (u_half : u ≤ 1/2) :
    Real.exp u ≤ 1 + 2*u := by
  calc
    _ ≤ 1/(1-u) := by
      apply (le_div_iff₀ (show 0 < 1-u by linarith)).mpr
      have h := (one_sub_exp_bounds u0 u_half).2
      rw [Real.exp_neg] at h
      calc
        _ ≤ Real.exp u * (Real.exp u)⁻¹ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    _ ≤ _ := by
      apply (div_le_iff₀ (show 0 < 1-u by linarith)).mpr
      nlinarith only [mul_nonneg u0 (show 0 ≤ 1-2*u by linarith)]

/-- For a clean test with one calibrated loss factor and j distinct
unproposed coordinates, separate the first-order rate from the
quadratic allowance. -/
theorem calibrated_factor_exp_bounds (j : Nat) {p loss : ℝ}
    (p0 : 0 ≤ p) (p_half : p ≤ 1/2) (loss0 : 0 ≤ loss) (loss_half : loss ≤ 1/2) :
    Real.exp (-((j : ℝ)*p+loss)-2*((j : ℝ)*p^2+loss^2)) ≤ (1-p)^j*(1-loss) ∧
      (1-p)^j*(1-loss) ≤ Real.exp (-((j : ℝ)*p+loss)) := by
  obtain ⟨pLower, pUpper⟩ := one_sub_exp_bounds p0 p_half
  obtain ⟨lossLower, lossUpper⟩ := one_sub_exp_bounds loss0 loss_half
  constructor
  · have exponent : -((j : ℝ)*p+loss)-2*((j : ℝ)*p^2+loss^2) =
        (j : ℝ)*(-(p+2*p^2)) + (-(loss+2*loss^2)) := by ring
    rw [exponent, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le pLower _) lossLower
      (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  · have exponent : -((j : ℝ)*p+loss) = (j : ℝ)*(-p) + (-loss) := by ring
    rw [exponent, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) pUpper _) lossUpper
      (by linarith) (pow_nonneg (Real.exp_pos _).le _)

/-- The three numerical hypotheses labelled (*) in Section 13, after
multiplying by the positive denominators. -/
structure SmallRoundParameters (k h γ ε w : ℝ) : Prop where
  rank : 1 ≤ k
  height_pos : 0 < h
  gamma_nonneg : 0 ≤ γ
  epsilon_nonneg : 0 ≤ ε
  conflict_nonneg : 0 ≤ w
  rank_gamma : k * γ ≤ 1 / 100
  epsilon_scale : ε * (k+w+w^2+1) ≤ γ/1000
  overlap_scale : 2*k^2+2*k+2 ≤ (γ/10)*h

namespace SmallRoundParameters

variable {k h γ ε w : ℝ}

theorem of_manuscript (rank : 1 ≤ k) (height_pos : 0 < h) (γ0 : 0 ≤ γ) (ε0 : 0 ≤ ε)
    (w0 : 0 ≤ w) (small_gamma : γ ≤ 1/(100*k))
    (small_epsilon : ε ≤ γ/(1000*(k+w+w^2+1)))
    (large_h : (2*k^2+2*k+2)/h ≤ γ/10) : SmallRoundParameters k h γ ε w := by
  have kpos : 0 < k := by linarith
  have scaled_gamma := (le_div_iff₀ (show 0 < 100*k by positivity)).mp small_gamma
  have scaled_epsilon := (le_div_iff₀ (show 0 < 1000*(k+w+w^2+1) by positivity)).mp small_epsilon
  exact ⟨rank, height_pos, γ0, ε0, w0, by linarith [scaled_gamma],
    by linarith [scaled_epsilon], (div_le_iff₀ height_pos).mp large_h⟩

variable (s : SmallRoundParameters k h γ ε w)
include s

theorem gamma_le : γ ≤ 1 / 100 := by
  calc
    γ = 1*γ := by ring
    _ ≤ k*γ := mul_le_mul_of_nonneg_right s.rank s.gamma_nonneg
    _ ≤ _ := s.rank_gamma

private theorem epsilon_each : ε*k ≤ γ/1000 ∧ ε*w ≤ γ/1000 ∧ ε*w^2 ≤ γ/1000 := by
  have k0 : 0 ≤ k := by linarith [s.rank]
  have rank_le : k ≤ k+w+w^2+1 := by linarith [s.conflict_nonneg, sq_nonneg w]
  have conflict_le : w ≤ k+w+w^2+1 := by linarith [sq_nonneg w]
  have square_le : w^2 ≤ k+w+w^2+1 := by linarith [s.conflict_nonneg]
  exact ⟨(mul_le_mul_of_nonneg_left rank_le s.epsilon_nonneg).trans s.epsilon_scale,
    (mul_le_mul_of_nonneg_left conflict_le s.epsilon_nonneg).trans s.epsilon_scale,
    (mul_le_mul_of_nonneg_left square_le s.epsilon_nonneg).trans s.epsilon_scale⟩

theorem epsilon_le : ε ≤ γ/1000 := by
  calc
    ε = ε*1 := by ring
    _ ≤ ε*k := mul_le_mul_of_nonneg_left s.rank s.epsilon_nonneg
    _ ≤ _ := s.epsilon_each.1

theorem height_ge_one : 1 ≤ h := by
  have base : 1 ≤ 2*k^2+2*k+2 := by nlinarith [s.rank, sq_nonneg k]
  have scale : (γ/10)*h ≤ h := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show γ/10 ≤ 1 by linarith [s.gamma_le])
      s.height_pos.le
  exact base.trans (s.overlap_scale.trans scale)

theorem proposal_le_epsilon : ε/h ≤ ε := by
  apply (div_le_iff₀ s.height_pos).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left s.height_ge_one s.epsilon_nonneg

private theorem scaled_neighbor_lower {m j : ℝ}
    (lower : m*(1-γ)*h - 2*k^2 ≤ j) :
    m*(1-γ)*ε - γ*ε/10 ≤ j*(ε/h) := by
  have hp : 0 ≤ ε/h := div_nonneg s.epsilon_nonneg s.height_pos.le
  have hmul : h*(ε/h) = ε := by rw [mul_comm, div_mul_cancel₀ _ s.height_pos.ne']
  have overlap : 2*k^2*(ε/h) ≤ γ*ε/10 := by
    calc
      _ ≤ (2*k^2+2*k+2)*(ε/h) :=
        mul_le_mul_of_nonneg_right (by linarith [s.rank]) hp
      _ ≤ ((γ/10)*h)*(ε/h) := mul_le_mul_of_nonneg_right s.overlap_scale hp
      _ = _ := by rw [mul_assoc, hmul]; ring
  calc
    _ ≤ (m*(1-γ)*h - 2*k^2)*(ε/h) := by
      rw [sub_mul, mul_assoc (m*(1-γ)), hmul]
      linarith only [overlap]
    _ ≤ _ := mul_le_mul_of_nonneg_right lower hp

private theorem scaled_neighbor_upper {m j : ℝ} (upper : j ≤ m*(1+γ)*h) :
    j*(ε/h) ≤ m*(1+γ)*ε := by
  have hmul : h*(ε/h) = ε := by rw [mul_comm, div_mul_cancel₀ _ s.height_pos.ne']
  calc
    _ ≤ (m*(1+γ)*h)*(ε/h) :=
      mul_le_mul_of_nonneg_right upper (div_nonneg s.epsilon_nonneg s.height_pos.le)
    _ = _ := by rw [mul_assoc, hmul]

end SmallRoundParameters

/-- The clean probability of an item through a fixed slot is within
the manuscript's relative factor 1 ± 2kγε around h'/h. -/
theorem clean_slot_rate_window (j : Nat) {k h γ ε w : ℝ}
    (s : SmallRoundParameters k h γ ε w)
    (lower : (k-1)*(1-γ)*h - 2*k^2 ≤ (j : ℝ))
    (upper : (j : ℝ) ≤ (k-1)*(1+γ)*h) :
    let hRatio := Real.exp (-ε*(k-1+w))
    hRatio*(1-2*k*γ*ε) ≤ (1-ε/h)^j*(1-ε*w) ∧
      (1-ε/h)^j*(1-ε*w) ≤ hRatio*(1+2*k*γ*ε) := by
  dsimp only
  let p := ε/h
  let loss := ε*w
  let base := -ε*(k-1+w)
  let δ := k*γ*ε
  have k0 : 0 ≤ k := by linarith [s.rank]
  have γ0 := s.gamma_nonneg
  have ε0 := s.epsilon_nonneg
  have w0 := s.conflict_nonneg
  have p0 : 0 ≤ p := div_nonneg ε0 s.height_pos.le
  have loss0 : 0 ≤ loss := mul_nonneg ε0 w0
  have p_eps : p ≤ ε := s.proposal_le_epsilon
  have p_half : p ≤ 1/2 := by linarith [s.epsilon_le, s.gamma_le]
  have loss_half : loss ≤ 1/2 := by linarith [s.epsilon_each.2.1, s.gamma_le]
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have δ_half : δ ≤ 1/2 := by
    have hd := mul_le_mul_of_nonneg_right s.rank_gamma ε0
    dsimp [δ]
    linarith [hd, s.epsilon_le, s.gamma_le]
  have j_lower : (k-1)*(1-γ)*ε - γ*ε/10 ≤ (j : ℝ)*p :=
    s.scaled_neighbor_lower lower
  have j_upper : (j : ℝ)*p ≤ (k-1)*(1+γ)*ε := s.scaled_neighbor_upper upper
  have small_rank : (k-1)*(1+γ) ≤ 2*k := by
    have near : 1+γ ≤ 2 := by linarith [s.gamma_le]
    calc
      _ ≤ k*2 := mul_le_mul (by linarith) near (by linarith) k0
      _ = _ := by ring
  have j_quad : (j : ℝ)*p^2 ≤ 2*(γ/1000)*ε := by
    calc
      _ = ((j : ℝ)*p)*p := by ring
      _ ≤ ((k-1)*(1+γ)*ε)*p := mul_le_mul_of_nonneg_right j_upper p0
      _ ≤ (2*k*ε)*p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small_rank ε0) p0
      _ ≤ (2*k*ε)*ε := mul_le_mul_of_nonneg_left p_eps (by positivity)
      _ = (ε*k)*(2*ε) := by ring
      _ ≤ (γ/1000)*(2*ε) := mul_le_mul_of_nonneg_right s.epsilon_each.1 (by positivity)
      _ = _ := by ring
  have loss_quad : loss^2 ≤ (γ/1000)*ε := by
    calc
      _ = (ε*w^2)*ε := by unfold loss; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right s.epsilon_each.2.2 ε0
  have exponent_lower : base-δ ≤ -((j : ℝ)*p+loss)-2*((j : ℝ)*p^2+loss^2) := by
    dsimp only [base, δ, loss]
    linarith only [j_upper, j_quad, loss_quad, mul_nonneg γ0 ε0]
  have exponent_upper : -((j : ℝ)*p+loss) ≤ base+δ := by
    dsimp only [base, δ, loss]
    linarith only [j_lower, mul_nonneg γ0 ε0]
  obtain ⟨rateLower, rateUpper⟩ := calibrated_factor_exp_bounds j p0 p_half loss0 loss_half
  change Real.exp base * (1 - 2*k*γ*ε) ≤ (1-p)^j*(1-loss) ∧
    (1-p)^j*(1-loss) ≤ Real.exp base*(1+2*k*γ*ε)
  have auxLower : 1 - 2*k*γ*ε ≤ Real.exp (-δ) := by
    dsimp [δ]
    linarith only [Real.add_one_le_exp (-(k*γ*ε)), δ0]
  have auxUpper : Real.exp δ ≤ 1 + 2*k*γ*ε := by
    have h := exp_small_le_one_add_two δ0 δ_half
    dsimp only [δ] at h
    linarith only [h]
  constructor
  · calc
      _ ≤ Real.exp base * Real.exp (-δ) :=
        mul_le_mul_of_nonneg_left auxLower (Real.exp_pos _).le
      _ = Real.exp (base-δ) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := (Real.exp_le_exp.mpr exponent_lower).trans rateLower
  · calc
      _ ≤ Real.exp (base+δ) := rateUpper.trans (Real.exp_le_exp.mpr exponent_upper)
      _ = Real.exp base * Real.exp δ := by rw [Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left auxUpper (Real.exp_pos _).le

private theorem exp_neg_deficit {ε : ℝ} (ε0 : 0 ≤ ε) (ε_small : ε ≤ 1/100) :
    Real.exp (-(49/50)*ε) ≤ 1-(19/20)*ε := by
  have hExp : 1+(49/50)*ε ≤ Real.exp ((49/50)*ε) := by
    linarith [Real.add_one_le_exp ((49/50 : ℝ)*ε)]
  calc
    _ = 1/Real.exp ((49/50)*ε) := by rw [show -(49/50 : ℝ)*ε = -((49/50)*ε) by ring, Real.exp_neg, one_div]
    _ ≤ 1/(1+(49/50)*ε) := one_div_le_one_div_of_le (by positivity) hExp
    _ ≤ _ := by
      apply (div_le_iff₀ (show 0 < 1+(49/50)*ε by positivity)).mpr
      nlinarith only [mul_nonneg ε0 (show 0 ≤ 1/100 - ε by linarith), ε0]

/-- Omitting the root proposal in F gives the 0.95ε deficit for the
clean count of a fixed item's conflict neighbors. -/
theorem clean_conflict_rate_upper (j : Nat) {k h γ ε w : ℝ}
    (s : SmallRoundParameters k h γ ε w)
    (lower : k*(1-γ)*h - 2*k^2 ≤ (j : ℝ)) :
    (1-ε/h)^j*(1-ε*w)/(1-ε/h) ≤
      Real.exp (-ε*(k-1+w)) * (1-(19/20)*ε) := by
  let p := ε/h
  let loss := ε*w
  let base := -ε*(k-1+w)
  have ε0 := s.epsilon_nonneg
  have p0 : 0 ≤ p := div_nonneg ε0 s.height_pos.le
  have p_half : p ≤ 1/2 := by linarith [s.proposal_le_epsilon, s.epsilon_le, s.gamma_le]
  have loss0 : 0 ≤ loss := mul_nonneg ε0 s.conflict_nonneg
  have loss_half : loss ≤ 1/2 := by linarith [s.epsilon_each.2.1, s.gamma_le]
  have p_denom : 0 < 1-p := by linarith
  have epsSmall : ε ≤ 1/100 := by linarith [s.epsilon_le, s.gamma_le]
  have twice_p : 2*p ≤ γ*ε/10 := by
    change 2*(ε/h) ≤ _
    have hmul : h*(ε/h) = ε := by rw [mul_comm, div_mul_cancel₀ _ s.height_pos.ne']
    calc
      _ ≤ (2*k^2+2*k+2)*p :=
        mul_le_mul_of_nonneg_right (by nlinarith [s.rank, sq_nonneg k]) p0
      _ ≤ ((γ/10)*h)*p := mul_le_mul_of_nonneg_right s.overlap_scale p0
      _ = _ := by rw [mul_assoc, show h*p = ε from hmul]; ring
  have p_quad : p+2*p^2 ≤ γ*ε/10 := by
    have hp := mul_nonneg p0 (show 0 ≤ 1-2*p by linarith)
    nlinarith only [twice_p, hp]
  have j_lower : k*(1-γ)*ε - γ*ε/10 ≤ (j : ℝ)*p :=
    s.scaled_neighbor_lower lower
  have exponent : -((j : ℝ)*p+loss) + (p+2*p^2) ≤ base-(49/50)*ε := by
    have err1 := mul_le_mul_of_nonneg_right s.rank_gamma ε0
    have err2 := mul_le_mul_of_nonneg_right s.gamma_le ε0
    dsimp only [base, loss]
    linarith only [j_lower, p_quad, err1, err2, ε0]
  have numerator := (calibrated_factor_exp_bounds j p0 p_half loss0 loss_half).2
  have inverse : 1/(1-p) ≤ Real.exp (p+2*p^2) := by
    have lower := (one_sub_exp_bounds p0 p_half).1
    have h := one_div_le_one_div_of_le (Real.exp_pos _) lower
    simpa only [Real.exp_neg, one_div, inv_inv] using h
  change (1-p)^j*(1-loss)/(1-p) ≤ Real.exp base*(1-(19/20)*ε)
  calc
    _ = (1-p)^j*(1-loss)*(1/(1-p)) := by rw [div_eq_mul_one_div]
    _ ≤ Real.exp (-((j : ℝ)*p+loss)) * Real.exp (p+2*p^2) :=
      mul_le_mul numerator inverse (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-((j : ℝ)*p+loss) + (p+2*p^2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (base-(49/50)*ε) := Real.exp_le_exp.mpr exponent
    _ = Real.exp base * Real.exp (-(49/50)*ε) := by
      rw [show base-(49/50)*ε = base+(-(49/50)*ε) by ring]
      exact Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_deficit ε0 epsSmall) (Real.exp_pos _).le

end

end WeakTotalColoring.Talagrand.NibbleConcentration

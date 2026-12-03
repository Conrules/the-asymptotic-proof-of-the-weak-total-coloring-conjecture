import WeakTotalColoringMathlib.SparseStartupRowCaps
import WeakTotalColoringMathlib.SparseStartupExtraTails
import WeakTotalColoringMathlib.SparseStartupTailScales
import WeakTotalColoringMathlib.Section5CutScales

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets ColorCut

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)

def startupRowDeviationError (D scale : Nat) : ℝ :=
  (dyadicDegreeRoot D scale : ℝ)^(scale-550)

structure RowDeviation (x : Fin n) (rate : Rat)
    (law : FiniteProbability (OptionSample G bits D M P)) (z bad : ℝ) : Prop where
  raw : ∀ s : RowStatistic, law.toReal.mass (fun ω => 2*z ≤
    |(rowStatistic old R missing bits owner x s ω : ℝ) -
      (law.expectation (rowStatistic old R missing bits owner x s) : ℝ)|) ≤ bad
  extra (heavy : (R.heavyBlocks x).Nonempty) : law.toReal.mass (fun ω => z ≤
    |((extraOptions old R bits owner ω x).card : ℝ) -
      (rate : ℝ)*((extraBeforeCoins old bits owner x ω).card : ℝ)|) ≤ bad
  extraNeutral : law.toReal.mass (fun ω => z ≤
    |(extraNeutralCharge old R missing bits x ω : ℝ) -
      (rate : ℝ)*((extraNeutralBeforeCoins old R missing bits x ω).card : ℝ)|) ≤ bad

private theorem exposureCap_le_root_of_poly (D r : Nat)
    (poly : (64*12000017)*(D.log2+1)^6 ≤ r) :
    virtualExposureCap D (cutMissingCap 12000016 D+1) ≤ r := by
  let l := D.log2+1
  have one : 1 ≤ l := by dsimp only [l]; omega
  have powerOne : 1 ≤ l^4 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have u : cutMissingCap 12000016 D+1 ≤ 12000017*l^4 := by
    change 12000016*l^4+1 ≤ _
    rw [show 12000017*l^4 = 12000016*l^4+l^4 by ring]
    exact Nat.add_le_add_left powerOne _
  have lTwo : 1+(D.log2+1)^2 ≤ 2*l^2 := by
    have h : 1 ≤ l^2 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
    change 1+l^2 ≤ _
    omega
  unfold virtualExposureCap
  calc
    _ ≤ (32*(12000017*l^4))*(2*l^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 32 u) lTwo
    _ = (64*12000017)*l^6 := by ring
    _ ≤ _ := poly

private theorem virtualExposureCap_ge_base (D U : Nat) : U ≤ virtualExposureCap D U := by
  unfold virtualExposureCap
  calc
    _ = 1*U*1 := by simp
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)

private theorem rowLipschitzConstant_le_root (K J r : Nat) (rOne : 1 ≤ r) (Kbound : K ≤ r) (Jbound : J ≤ r) :
    rowLipschitzConstant K J ≤ 136*r^2 := by
  have a : 9+6*K ≤ 15*r := by omega
  have b : 1+8*J ≤ 9*r := by omega
  have c : K ≤ r^2 := Kbound.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact (Nat.add_le_add (Nat.mul_le_mul a b) c).trans_eq (by ring)

private theorem coinRate_le (D : Nat) (K z : ℝ)
    (D2 : 2 ≤ D) (K1 : 1 ≤ K) (z0 : 0 < z) :
    2*Real.exp (-(z^2)/(2*(((D+1 : Nat) : ℝ)*K^2+1+K*z))) ≤
      2*Real.exp (-(z^2)/(2*(K^2*(2*(D : ℝ))+K*z))) := by
  have d2 : (2 : ℝ) ≤ D := by exact_mod_cast D2
  have kSq : 1 ≤ K^2 := one_le_pow₀ K1
  have grow : ((D : ℝ)+2)*K^2 ≤ (2*(D : ℝ))*K^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [d2]) (sq_nonneg _)
  have compare : 2*(((D+1 : Nat) : ℝ)*K^2+1+K*z) ≤ 2*(K^2*(2*(D : ℝ))+K*z) := by
    push_cast
    linarith only [grow,kSq]
  have positive : 0 < 2*(((D+1 : Nat) : ℝ)*K^2+1+K*z) := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) positive compare)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem eventually_startup_row_deviations (scale : Nat) (largeScale : 1110 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {B : Type u} {n M P : Nat} {G : Graph (Fin n)}
      (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
      (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
      (nonempty : ∀ i, 0 < (crossingHeads G bits i).length)
      (timePositive : 0 < M) (priorityPositive : 0 < P)
      (target : Rat) (target0 : 0 ≤ target)
      (rate : Fin n → Rat) (rate0 : ∀ i, 0 ≤ rate i) (rate1 : ∀ i, rate i ≤ 1)
      (regular : G.Regular D),
      (∀ y c, ((neighbors G y).filter (fun u => missing u = c)).card ≤ cutMissingCap 12000016 D) →
      (∀ i, D ≤ 4*(crossingHeads G bits i).length) →
      ∀ x, RowDeviation old R missing bits owner x (rate x)
        (independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive
          (extraOptionTrials rate rate0 rate1) target target0)) (startupRowDeviationError D scale) (1/(D : ℝ)^50) := by
  have scale0 : 0 < scale := by omega
  obtain ⟨arithmetic,_,scalar⟩ := eventually_startup_tail_arithmetic scale largeScale
  obtain ⟨logCut,_,logRoot⟩ := eventually_log2_power_le_dyadicDegreeRoot scale (64*12000017) 6 scale0
  refine ⟨max (2^500) (max arithmetic logCut), (Nat.pow_pos (by decide)).trans_le (Nat.le_max_left _ _),?_⟩
  intro D large B n M P G old R missing bits owner nonempty timePositive priorityPositive target target0
    rate rate0 rate1 regular missingCap crossing x
  have largeLog : 2^500 ≤ D := (Nat.le_max_left _ _).trans large
  have D2 : 2 ≤ D := by
    have grow := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 500 by omega)
    exact ((pow_one 2).symm.trans_le grow).trans largeLog
  have D0 : 0 < D := by omega
  have logEnough : 4*(120+5) ≤ D.log2+1 := by
    have h := (Nat.le_log2 (Nat.ne_of_gt D0)).mpr largeLog
    omega
  let r := dyadicDegreeRoot D scale
  let K := cutMissingCap 12000016 D
  let J := virtualExposureCap D (K+1)
  let H := D*J
  let z := startupRowDeviationError D scale
  let t : ℝ := 1/(D : ℝ)^55
  let L : ℝ := rowLipschitzConstant K J
  let budget : ℝ := 200*(D : ℝ)*(r : ℝ)
  let extras := extraOptionTrials (D := D) rate rate0 rate1
  let trial := startupTrials old R missing bits nonempty timePositive priorityPositive extras target target0
  let Q := independentTrials trial
  let θ := Q.toReal.mass (fun ω => ¬ rowCapGood old missing bits x H J ω)
  have gates := (Nat.le_max_right _ _).trans large
  have Jbound : J ≤ r := exposureCap_le_root_of_poly D r (logRoot D ((Nat.le_max_right _ _).trans gates))
  have Ubound : K+1 ≤ r := (virtualExposureCap_ge_base D (K+1)).trans Jbound
  have Kbound : K ≤ r := (Nat.le_succ K).trans Ubound
  have Kpos : 0 < K := by unfold K cutMissingCap; positivity
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt Kpos
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have rOne : 1 ≤ r := Nat.succ_le_of_lt r0
  have rOneR : (1 : ℝ) ≤ r := by exact_mod_cast rOne
  have rDegree : r ≤ D := by
    have power := Nat.pow_le_pow_right r0 (show 1 ≤ scale by omega)
    simpa only [pow_one] using power.trans (dyadicDegreeRoot_power_bounds D0 scale0).1
  have thetaBound : θ ≤ 1/(D : ℝ)^120 :=
    rowCapGood_startup_failure_mass old R missing bits nonempty timePositive priorityPositive extras target target0
      regular x D2 (Ubound.trans rDegree) missingCap crossing 120 logEnough
  have ρCast : ((4/(D : Rat) : Rat) : ℝ) = 4/(D : ℝ) := by push_cast; rfl
  obtain ⟨head,colors⟩ := startupTrials_exposure_marginals old R missing bits nonempty timePositive priorityPositive
    extras target target0 (ρ := 4/(D : Rat)) (fun i => by
      rw [ρCast]
      exact startupTrial_inverse_palette_bound bits D0 crossing i)
  have Lpos : 0 < L := by
    apply Nat.cast_pos.mpr
    unfold rowLipschitzConstant
    exact Nat.add_pos_left (Nat.mul_pos (by omega : 0 < 9+6*K) (by omega : 0 < 1+8*J)) K
  have Lcap : L ≤ 10000*(r : ℝ)^2 := by
    have h : L ≤ 136*(r : ℝ)^2 := by
      dsimp only [L]
      exact_mod_cast rowLipschitzConstant_le_root K J r rOne Kbound Jbound
    nlinarith only [h,sq_nonneg (r : ℝ)]
  have bpos : 0 < budget := by dsimp only [budget]; positivity
  have bcap : budget ≤ 1000*(D : ℝ)*(r : ℝ) := by dsimp only [budget]; nlinarith
  have bfit : (8 : ℝ)*(((K+1 : Nat) : ℝ)*(D : ℝ)+((2*D : Nat) : ℝ)*((D : ℝ)*((4/(D : Rat) : Rat) : ℝ)) +
      (H : ℝ)*(2*(D : ℝ)*((4/(D : Rat) : Rat) : ℝ))) ≤ budget := by
    have dpos : (0 : ℝ) < D := by exact_mod_cast D0
    have simpRate : (D : ℝ)*(4/(D : ℝ)) = 4 := by field_simp
    rw [ρCast,show 2*(D : ℝ)*(4/(D : ℝ)) = 8 by linarith only [congrArg (fun q : ℝ => 2*q) simpRate],simpRate]
    have u : (((K+1 : Nat) : ℝ)*(D : ℝ)) ≤ (r : ℝ)*(D : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Ubound) dpos.le
    have hr : (H : ℝ) ≤ (D : ℝ)*(r : ℝ) := by
      dsimp only [H]
      exact_mod_cast Nat.mul_le_mul_left D Jbound
    have dr : (D : ℝ) ≤ (D : ℝ)*(r : ℝ) := by nlinarith only [mul_le_mul_of_nonneg_left rOneR dpos.le]
    dsimp only [budget]
    push_cast at u hr dr ⊢
    linarith only [u,hr,dr]
  have arithmeticAt := scalar D ((Nat.le_max_left _ _).trans gates)
  change 0 < z ∧ 0 < t ∧ _ at arithmeticAt
  obtain ⟨z0,t0,tailArithmetic⟩ := arithmeticAt
  have θ0 : 0 ≤ θ := Q.toReal.mass_nonneg _
  obtain ⟨threshold,prob⟩ := tailArithmetic L budget D θ Lpos Lcap bpos bcap (Nat.cast_nonneg _)
    (by linarith [show (0 : ℝ) ≤ D by positivity]) θ0 thetaBound
  have coinBudget (k : ℝ) (k1 : 1 ≤ k) (kbound : k ≤ (r : ℝ)) :
      2*Real.exp (-(z^2)/(2*(((D+1 : Nat) : ℝ)*k^2+1+k*z))) ≤ 1/(D : ℝ)^50 := by
    have kpos : 0 < k := by linarith only [k1]
    have cap : k ≤ 10000*(r : ℝ)^2 := by nlinarith only [rOneR,kbound,sq_nonneg ((r : ℝ)-1)]
    have bound : (2 : ℝ)*D ≤ 1000*(D : ℝ)*(r : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left rOneR (Nat.cast_nonneg (α := ℝ) D)]
    have h := (tailArithmetic k (2*(D : ℝ)) 0 0 kpos cap (by positivity)
      bound le_rfl (by positivity) le_rfl (by positivity)).2
    exact (coinRate_le D k z D2 k1 z0).trans
      (by simpa only [z,startupRowDeviationError,zero_div,add_zero] using h)
  refine ⟨?_,?_,?_⟩
  · intro s
    have raw := rowStatistic_abs_tail old R missing bits owner x trial regular (H := H) (J := J) missingCap
      (by positivity : 0 ≤ (4/(D : Rat))) head colors s budget z t bpos z0 t0 bfit
    dsimp only at raw
    have work := raw.trans prob
    apply le_trans _ work
    apply Q.toReal.mass_mono_of_event_imp
    intro ω h
    exact threshold.trans h
  · intro heavy
    have coin := extraOptions_coin_abs_tail old R missing bits owner nonempty timePositive priorityPositive
      target target0 rate rate0 rate1 x heavy z z0
    exact coin.trans (by simpa only [one_pow,mul_one,one_mul] using coinBudget 1 le_rfl rOneR)
  · have coin := extraNeutralCharge_coin_abs_tail old R missing bits nonempty timePositive priorityPositive
      target target0 rate rate0 rate1 x Kpos (missingCap x) z z0
    exact coin.trans (coinBudget K K1 (Nat.cast_le.mpr Kbound))

end
end WeakTotalColoring.SparseStartup

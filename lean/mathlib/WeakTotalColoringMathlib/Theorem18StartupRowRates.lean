import WeakTotalColoringMathlib.Theorem18StartupGeometry
import WeakTotalColoringMathlib.Theorem18DenseCrossing
import WeakTotalColoringMathlib.SparseStartupRowMargins
import Mathlib.Analysis.Complex.ExponentialBounds

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets VirtualColoring ColorCut FiniteProbability
open scoped Classical BigOperators
noncomputable section

private theorem failureLimit_ge_nine_sixteenths : (9/16 : ℝ) ≤ prefixFailureLimit := by
  have exp1 : Real.exp 1 ≤ (11/4 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have exp2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
    exact (mul_le_mul exp1 exp1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have inv : (1/8 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (by norm_num : (0 : ℝ)<8) (Real.exp_pos 2)).mpr exp2
  unfold prefixFailureLimit retentionLimit
  linarith only [inv]

private theorem rootRate_le_small_of_large {r k : Nat} (large : 10000 ≤ r) (k0 : 0 < k) :
    rootRate r k ≤ 1/10000 := by
  have r0 : 0 < r := by omega
  have one := rootRate_antitone r0 (show 1 ≤ k by omega)
  have denom : (10000 : ℝ) ≤ r := by exact_mod_cast large
  refine one.trans ?_
  unfold rootRate
  rw [pow_one]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) denom

variable {n D M P scale J : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale 400) {regular : G.Regular D}
variable {timePositive : 0 < M} {ε : Rat} {light : Nat}
variable (setup : BalancedPartitionCut partition regular timePositive ε light)

set_option hygiene false in
local notation "r" => dyadicDegreeRoot D scale
set_option hygiene false in
local notation "old" => setup.coloring
set_option hygiene false in
local notation "bits" => setup.bits
set_option hygiene false in
local notation "R" => denseSparseRestrictions partition old J
set_option hygiene false in
local notation "missing" => (old).missingColor regular
set_option hygiene false in
local notation "τ" => (prefixNeutralTarget D scale : ℝ)
set_option hygiene false in
local notation "F" => prefixFailureLimit
set_option hygiene false in
local notation "z" => startupRowDeviationError D scale

structure PrefixStartupRowRates (x : Fin n) (law : FiniteProbability (OptionSample G bits D M P)) : Prop where
  crossing : ∀ u, D ≤ 4*(crossingHeads G bits u).length
  ordinary : (D : ℝ)/2*(F*(prefixAuxiliaryOccupancy (D := D) G x-τ)-prefixRowError D scale)+4*z ≤
    rowMean old R missing bits partition.cutTag law x .ordinary -
      rowMean old R missing bits partition.cutTag law x .ordinaryNeutralCharge
  extra (heavy : (R).heavyBlocks x ≠ ∅) : (2/25 : ℝ)*prefixExteriorFraction partition x*(D : ℝ) ≤
    rowMean old R missing bits partition.cutTag law x .extraBeforeCoins
  neutral : rowMean old R missing bits partition.cutTag law x .extraNeutralBeforeCoins ≤ τ*(D : ℝ)
  extraError : 6*z ≤ (D : ℝ)*τ/2

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1400000 in
theorem prefixStartup_row_rates (geometry : PrefixStartupGeometry partition old J)
    (largeScale : 6560 ≤ scale) (largeRoot : 10000 ≤ r)
    (timeLarge : D ≤ M)
    (nonempty : ∀ i, 0 < (crossingHeads G bits i).length) (priorityPositive : 0 < P)
    (x : Fin n) (sparse : x ∈ (R).sparse)
    (quietApprox : ∀ c, |(proposalLaw bits nonempty timePositive).mass
      (neighborColorQuiet old bits x c)-prefixAuxiliaryOccupancy (D := D) G x| ≤ rootRate r 550)
    (calibrates : ∀ u ∈ (R).sparse, (R).heavyBlocks u = ∅ →
      prefixNeutralTarget D scale ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive u) :
    PrefixStartupRowRates (J := J) partition setup x
      (independentTrials (prefixStartupTrials partition old regular J bits nonempty timePositive priorityPositive
        (prefixExtraTrials D scale))) := by
  let K := cutMissingCap 12000016 D
  let E := (cutError D : ℝ)+(K : ℝ)/2
  let ρ : ℝ := 4/(D : ℝ)
  let p := prefixAuxiliaryOccupancy (D := D) G x
  let law := independentTrials (prefixStartupTrials partition old regular J bits nonempty timePositive priorityPositive
    (prefixExtraTrials D scale))
  let baseLaw := proposalLaw bits nonempty timePositive
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have s0 : 0 < scale := by omega
  have D0 : 0 < D := by have := setup.degree; omega
  have d0 : (0 : ℝ) < D := Nat.cast_pos.mpr D0
  have lower := (dyadicDegreeRoot_power_bounds D0 s0).1
  have rD : r ≤ D := ((pow_one _).symm.trans_le (Nat.pow_le_pow_right r0 (show 1 ≤ scale by omega))).trans lower
  have Dlarge : 10000 ≤ D := largeRoot.trans rD
  have dLarge : (10000 : ℝ) ≤ D := Nat.cast_le.mpr Dlarge
  have largeD : 8 ≤ D := (by decide : 8 ≤ 10000).trans Dlarge
  have largeM : 4 ≤ M := (by omega : 4 ≤ D).trans timeLarge
  have rLarge : (10000 : ℝ) ≤ r := Nat.cast_le.mpr largeRoot
  have r600 := rootRate_le_small_of_large (k := 600) largeRoot (by decide)
  have invD : 1/(D : ℝ) ≤ rootRate r 600 := inverse_degree_le_rootRate r0 lower (by omega)
  have invM : 1/(M : ℝ) ≤ rootRate r 600 := (div_le_div_of_nonneg_left zero_le_one d0
    (Nat.cast_le.mpr timeLarge)).trans invD
  have cut0 : 0 ≤ (cutError D : ℝ) := by unfold cutError; positivity
  have E0 : 0 ≤ E := add_nonneg cut0 (by positivity)
  have cutNormalized := geometry.cutError
  push_cast at cutNormalized
  change (2*(cutError D : ℝ)+(K : ℝ))/(D : ℝ) ≤ rootRate r 600 at cutNormalized
  have cutScaled := (div_le_iff₀ d0).mp cutNormalized
  have Ebudget : E ≤ (D : ℝ)*rootRate r 600 := by
    dsimp only [E]
    linarith only [cutScaled,cut0,Nat.cast_nonneg (α := ℝ) K]
  have Ediv : E/(D : ℝ) ≤ rootRate r 600 := (div_le_iff₀ d0).mpr
    (by simpa only [mul_comm] using Ebudget)
  have Esmall : E ≤ (D : ℝ)/4 := by
    have comp := mul_le_mul_of_nonneg_left r600 d0.le
    linarith only [Ebudget,comp,d0]
  have internalError : (cutError D : ℝ) ≤ (D : ℝ)/200 := by
    have comp := mul_le_mul_of_nonneg_left r600 d0.le
    dsimp only [E] at Ebudget
    linarith only [Ebudget,comp,d0,Nat.cast_nonneg (α := ℝ) K]
  have balance : CutBalance old bits E :=
    cutBalance_of_section5CutGood old bits partition.cutTag regular setup.cut
  have crossing (i : Fin n) : D ≤ 4*(crossingHeads G bits i).length := by
    have h := (abs_le.mp (balance.crossing i)).1
    have len : (D : ℝ) ≤ 4*((crossingHeads G bits i).length : ℝ) := by linarith only [h,Esmall]
    exact_mod_cast len
  have palette (i : Fin n) : ((crossingHeads G bits i).length : ℝ) ≤ (51/100 : ℝ)*(D : ℝ) := by
    have h := (abs_le.mp (balance.crossing i)).2
    have comp := mul_le_mul_of_nonneg_left r600 d0.le
    linarith only [h,Ebudget,comp,d0]
  have rho0 : 0 ≤ ρ := div_nonneg (by norm_num) d0.le
  have rhoSmall : 2*ρ ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    change 2*(4/(D : ℝ))*2 ≤ _
    have t : 16/(D : ℝ) ≤ 1 := (div_le_one d0).mpr (by linarith only [dLarge])
    convert t using 1 <;> ring
  have marginal (i : Fin n) := startupTrial_inverse_palette_bound bits D0 crossing i
  have δKernel : 20*E/(D : ℝ)+66/(D : ℝ)+10/(M : ℝ) ≤ 1/125 := by
    have bnd : 20*E/(D : ℝ)+66/(D : ℝ)+10/(M : ℝ) ≤ 96*rootRate r 600 := by
      rw [mul_div_assoc,show 66/(D : ℝ) = 66*(1/(D : ℝ)) by ring,show 10/(M : ℝ) = 10*(1/(M : ℝ)) by ring]
      linarith only [mul_le_mul_of_nonneg_left Ediv (by norm_num : (0:ℝ)≤20),
        mul_le_mul_of_nonneg_left invD (by norm_num : (0:ℝ)≤66),
        mul_le_mul_of_nonneg_left invM (by norm_num : (0:ℝ)≤10)]
    exact bnd.trans ((rootRate_coefficient r0 (show (96 : ℝ) ≤ r by linarith only [rLarge])
      (show 599 < 600 by decide)).trans ((rootRate_le_small_of_large largeRoot (k := 599) (by decide)).trans (by norm_num)))
  have survives (u : Fin n) (i : Fin (crossingHeads G bits u).length) :
      (21/50 : ℝ) ≤ meanKernel (M := M) old bits i :=
    meanKernel_ge_twenty_one_fiftieths old bits regular balance largeD largeM E0 Esmall δKernel i
  have empty (y : Fin n) : |baseLaw.mass (fun raw => ¬ headUsed old bits raw y)-F| ≤ rootRate r 599 := by
    have h := headUsed_marginal_error old bits nonempty timePositive regular balance largeD largeM E0 Esmall y
    have complement : baseLaw.mass (fun ω => ¬ headUsed old bits ω y) = 1-baseLaw.mass (fun ω => headUsed old bits ω y) := by
      unfold baseLaw
      rw [proposalLaw_mass_eq_toReal,proposalLaw_mass_eq_toReal]
      exact real_mass_compl _ _
    rw [complement,prefixFailureLimit,show 1-baseLaw.mass (fun ω => headUsed old bits ω y)-(1-retentionLimit) =
      -(baseLaw.mass (fun ω => headUsed old bits ω y)-retentionLimit) by ring,abs_neg]
    refine h.trans (le_trans ?_ (rootRate_coefficient r0 (show (389 : ℝ) ≤ r by linarith only [rLarge])
      (show 599 < 600 by decide)))
    rw [mul_div_assoc,show 264/(D : ℝ) = 264*(1/(D : ℝ)) by ring,show 40/(M : ℝ) = 40*(1/(M : ℝ)) by ring]
    linarith only [mul_le_mul_of_nonneg_left Ediv (by norm_num : (0:ℝ)≤85),
      mul_le_mul_of_nonneg_left invD (by norm_num : (0:ℝ)≤264),
      mul_le_mul_of_nonneg_left invM (by norm_num : (0:ℝ)≤40)]
  have rawCoupling : ρ+(D : ℝ)*ρ*quietCouplingError D ρ = 4676/(D : ℝ) := by
    dsimp only [ρ,quietCouplingError]
    field_simp
    ring
  have neutralCoupling : 2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ = 5800/(D : ℝ) := by
    dsimp only [ρ,failureQuietCouplingError,quietCouplingError]
    field_simp
    ring
  have rawError : ρ+(D : ℝ)*ρ*quietCouplingError D ρ ≤ rootRate r 599 := by
    rw [rawCoupling,div_eq_mul_inv,← one_div]
    exact (mul_le_mul_of_nonneg_left invD (by norm_num)).trans
      (rootRate_coefficient r0 (show (4676 : ℝ) ≤ r by linarith only [rLarge]) (by decide : 599 < 600))
  have neutralError : 2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ ≤ rootRate r 599 := by
    rw [neutralCoupling,div_eq_mul_inv,← one_div]
    exact (mul_le_mul_of_nonneg_left invD (by norm_num)).trans
      (rootRate_coefficient r0 (show (5800 : ℝ) ≤ r by linarith only [rLarge]) (by decide : 599 < 600))
  have couplingEnough : ρ+(D : ℝ)*ρ*quietCouplingError D ρ ≤ 1/500 :=
    rawError.trans ((rootRate_le_small_of_large largeRoot (k := 599) (by decide)).trans (by norm_num))
  have pLower : F ≤ p := by
    have pres := geometry.occupancy x sparse
    have pr := geometry.exterior x
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (rootRate_nonneg _ _)
      (add_nonneg (rootRate_nonneg _ _) pr.1))) pres
  have p1 : p ≤ 1 := prefixAuxiliaryOccupancy_le_one G x
  have p0 : 0 ≤ p := (by linarith only [prefixFailureLimit_half_le] : 0 ≤ F).trans pLower
  have F0 : 0 ≤ F := by linarith only [prefixFailureLimit_half_le]
  have τEq : τ = rootRate r 60 := by unfold prefixNeutralTarget rootRate; push_cast; rfl
  have τ0 : 0 ≤ τ := by rw [τEq]; exact rootRate_nonneg _ _
  have τ1 : τ ≤ 1 := by
    rw [τEq]
    exact (rootRate_le_small_of_large largeRoot (k := 60) (by decide)).trans (by norm_num)
  have target0 : (0 : Rat) ≤ prefixNeutralTarget D scale := by exact_mod_cast τ0
  have neutral := extraNeutralBeforeCoins_startup_mean_upper old R missing bits nonempty timePositive priorityPositive
    (prefixExtraTrials D scale) (prefixNeutralTarget D scale) target0 x regular calibrates
  have ord := ordinaryOptions_startup_mean_lower old R missing bits partition.cutTag nonempty timePositive
    priorityPositive (prefixExtraTrials D scale) (prefixNeutralTarget D scale) target0 x regular
    rho0 rhoSmall marginal p0 p1 quietApprox empty
  have neutralOrd := ordinaryNeutralCharge_startup_mean_upper old R missing bits nonempty timePositive
    priorityPositive (prefixExtraTrials D scale) (prefixNeutralTarget D scale) target0 x regular
    rho0 rhoSmall F0 (rootRate_nonneg _ _) marginal empty calibrates
  let eo := rootRate r 550+rootRate r 599+ρ+(D : ℝ)*ρ*quietCouplingError D ρ
  let en := τ*rootRate r 599+2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ
  have eo0 : 0 ≤ eo := by
    dsimp only [eo]
    rw [add_assoc (rootRate r 550+rootRate r 599),rawCoupling]
    exact add_nonneg (add_nonneg (rootRate_nonneg _ _) (rootRate_nonneg _ _)) (div_nonneg (by norm_num) d0.le)
  have en0 : 0 ≤ en := by
    dsimp only [en]
    rw [add_assoc (τ*rootRate r 599),neutralCoupling]
    exact add_nonneg (mul_nonneg τ0 (rootRate_nonneg _ _)) (div_nonneg (by norm_num) d0.le)
  have errors : eo+en ≤ 5*rootRate r 550 := by
    have lo := rootRate_antitone r0 (show 550 ≤ 599 by decide)
    have tail := mul_le_mul_of_nonneg_right τ1 (rootRate_nonneg r 599)
    dsimp only [eo,en]
    linarith only [rawError,neutralError,lo,tail]
  have errorRow : z ≤ (D : ℝ)*rootRate r 550 :=
    rootRate_times_degree_ge r0 (by omega : 550 ≤ scale) lower
  have extraError : 6*z ≤ (D : ℝ)*τ/2 := by
    have small := rootRate_coefficient r0 (show (12 : ℝ) ≤ r by linarith only [rLarge]) (by decide : 60 < 550)
    have comp := mul_le_mul_of_nonneg_left small d0.le
    rw [τEq]
    linarith only [errorRow,comp]
  have ordinaryScale : (D : ℝ)*(eo+en)+2*E+0+4*z ≤ (D : ℝ)/2*prefixRowError D scale := by
    have comp := mul_le_mul_of_nonneg_left errors d0.le
    have cut := Ebudget.trans (mul_le_mul_of_nonneg_left (rootRate_antitone r0 (by decide : 550 ≤ 600)) d0.le)
    have small := rootRate_coefficient r0 (show (22 : ℝ) ≤ r by linarith only [rLarge]) (by decide : 530 < 550)
    have last := mul_le_mul_of_nonneg_left small d0.le
    change _ ≤ _ * rootRate r 530
    linarith only [comp,cut,errorRow,last]
  have ordinaryCard : (crossingOptionSites old bits x).card ≤ D :=
    (crossingOptionSites_card old bits x).trans_le (List.filter_sublist.length_le.trans (regular x).le)
  have neutralCard : (neutralOptionSites old missing bits x).card ≤ D := by
    rw [neutralOptionSites_card]
    exact List.filter_sublist.length_le.trans (regular x).le
  have lowerOrdinary : (D : ℝ)/2-E ≤ ((crossingOptionSites old bits x).card : ℝ) := by
    rw [crossingOptionSites_card]
    linarith only [(abs_le.mp (balance.crossing x)).1]
  have upperNeutral : ((neutralOptionSites old missing bits x).card : ℝ) ≤ (D : ℝ)/2+E+0 := by
    rw [neutralOptionSites_card]
    have h := (Rat.cast_le (K := ℝ)).mpr ((setup.cut.2.2 x).le)
    push_cast at h
    change |_ - (D : ℝ)/2| ≤ E at h
    linarith only [(abs_le.mp h).2]
  have ordinary := ordinary_mean_margin lowerOrdinary (Nat.cast_le.mpr ordinaryCard) upperNeutral
    (Nat.cast_le.mpr neutralCard) (mul_nonneg F0 p0) (mul_le_one₀ (prefixFailureLimit_le_one) p0 p1)
    (mul_nonneg F0 τ0) (mul_le_one₀ prefixFailureLimit_le_one τ0 τ1) E0 (le_refl 0) eo0 en0 ord
    (by simpa only [mul_comm τ F] using neutralOrd) ordinaryScale
  refine ⟨crossing,?_,?_,?_,extraError⟩
  · simp only [rowMean,← expectation_toReal,rowStatistic,Rat.cast_natCast]
    exact ordinary
  · intro heavy
    have W := geometry.heavyExterior x sparse heavy
    have coeff := rootRate_coefficient r0 (show (100 : ℝ) ≤ r by linarith only [rLarge]) (by decide : 21 < 600)
    have Wpos := (le_div_iff₀ d0).mp (W : rootRate r 21 ≤ (prefixDenseNeighbors partition x : ℝ)/(D : ℝ))
    have extSmall : 2*(cutError D : ℝ) ≤ (prefixDenseNeighbors partition x : ℝ)/100 := by
      have comp := mul_le_mul_of_nonneg_left coeff d0.le
      linarith only [cutScaled,comp,Wpos,Nat.cast_nonneg (α := ℝ) K]
    have quiet (c : Fin (D+1)) : (14/25 : ℝ) ≤ baseLaw.mass (neighborColorQuiet old bits x c) := by
      linarith only [(abs_le.mp (quietApprox c)).1,pLower,failureLimit_ge_nine_sixteenths,
        rootRate_le_small_of_large largeRoot (k := 550) (by decide)]
    have extra := prefixExtraBeforeCoins_mean_lower (J := J) partition setup nonempty priorityPositive
      (prefixExtraTrials D scale) (prefixNeutralTarget D scale) target0 x internalError extSmall palette
      survives quiet rho0 rhoSmall marginal couplingEnough
    simp only [rowMean,← expectation_toReal,rowStatistic,Rat.cast_natCast]
    exact extra
  · simp only [rowMean,← expectation_toReal,rowStatistic,Rat.cast_natCast]
    exact neutral.trans_eq (mul_comm _ _)

end
end WeakTotalColoring

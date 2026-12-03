import WeakTotalColoringMathlib.RainbowNearPerfectFamily
import WeakTotalColoringMathlib.RainbowCutScales

namespace WeakTotalColoring.Rainbow.PaletteSampling

open Talagrand.NibbleConcentration Layered
noncomputable section

def deficitExponent (A : Nat) : Nat := 3*A+1

def degreeErrorExponent (A : Nat) : Nat :=
  max (3*A) (2*(84*timeMultiplier (deficitExponent A))) + 1

def familyBudget (A D : Nat) : ℝ := (D : ℝ)/((10 : ℝ)^17*(binaryScale D : ℝ)^(3*A))

def familyCount (A D : Nat) : Nat := ⌊familyBudget A D⌋₊

def degreeError (A D : Nat) : ℝ := (D : ℝ)/(binaryScale D : ℝ)^(degreeErrorExponent A)

theorem eventually_binaryScale_ge (C : ℝ) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, C ≤ (binaryScale D : ℝ) := by
  obtain ⟨n, large⟩ := exists_nat_gt C
  refine ⟨2^n, Nat.pow_pos (by decide), fun D hD => large.le.trans ?_⟩
  exact Nat.cast_le.mpr ((degree_log_cutoff hD).trans (Nat.le_succ _))

private theorem divide_of_log_margin {L D C F : ℝ} {j r : Nat}
    (L1 : 1 ≤ L) (D0 : 0 ≤ D) (C0 : 0 < C)
    (lc : F*C ≤ L) (jr : j+1 ≤ r) :
    F*(D/L^r) ≤ D/(C*L^j) := by
  have L0 : 0 < L := by linarith only [L1]
  have raw : F*(C*L^j) ≤ L^r := calc
    _ = (F*C)*L^j := by ring
    _ ≤ L*L^j := mul_le_mul_of_nonneg_right lc (by positivity)
    _ = L^(j+1) := (pow_succ' L j).symm
    _ ≤ _ := pow_le_pow_right₀ L1 jr
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_left_comm, mul_comm, mul_assoc] using mul_le_mul_of_nonneg_right raw D0

theorem eventually_completion_scales (A : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      CutSampling.cutDeviation D ≤ degreeError A D ∧
      2*degreeError A D ≤ familyBudget A D ∧
      2*degreeError A D ≤ workingGamma (deficitExponent A) D*(D : ℝ)/160 ∧
      (16 : ℝ)^(deficitExponent A)*((D : ℝ)/(binaryScale D : ℝ)^(deficitExponent A)) ≤ familyBudget A D ∧
      (workingDegree D : ℝ) ≤ (D : ℝ)/40 ∧
      (4096*10*(4000 : ℝ)^4)*(binaryScale D : ℝ)^(4*A) ≤ (D : ℝ) := by
  let r := deficitExponent A
  let J := degreeErrorExponent A
  let G := 84*timeMultiplier r
  let K := 400*(4 : ℝ)^G
  let bigL := max (2*(10 : ℝ)^17) (max ((16 : ℝ)^r*10^17) (2*(160*K)))
  obtain ⟨DL, DL0, logs⟩ := eventually_binaryScale_ge bigL
  obtain ⟨DC, _, cut⟩ := CutSampling.eventually_cutDeviation_small 1 (by norm_num) J
  obtain ⟨DS, _, wit⟩ := workingDegree_eventually_ge 2
  obtain ⟨DR, _, ample⟩ := eventually_log2_succ_pow_le_degree
    (4096*10*(4000 : ℝ)^4) (by positivity) (4*A)
  refine ⟨max DL (max DC (max DS DR)), DL0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D big
  have hL : DL ≤ D := (Nat.le_max_left _ _).trans big
  have hRest : max DC (max DS DR) ≤ D := (Nat.le_max_right _ _).trans big
  have hC : DC ≤ D := (Nat.le_max_left _ _).trans hRest
  have hLast : max DS DR ≤ D := (Nat.le_max_right _ _).trans hRest
  have hS : DS ≤ D := (Nat.le_max_left _ _).trans hLast
  have hR : DR ≤ D := (Nat.le_max_right _ _).trans hLast
  have DPos := DL0.trans_le hL
  have D0 : 0 < (D : ℝ) := Nat.cast_pos.mpr DPos
  let L := (binaryScale D : ℝ)
  let d := workingDegree D
  have L1 : 1 ≤ L := by change (1 : ℝ) ≤ (binaryScale D : ℝ); exact_mod_cast Nat.succ_le_of_lt (binaryScale_pos D)
  have L0 : 0 < L := by linarith only [L1]
  have K0 : 0 < K := by dsimp only [K]; positivity
  have lg := logs D hL
  have J3 : 3*A+1 ≤ J := Nat.succ_le_succ (Nat.le_max_left ..)
  have JG : 2*G+1 ≤ J := Nat.succ_le_succ (Nat.le_max_right ..)
  have first : CutSampling.cutDeviation D ≤ (D : ℝ)/L^J := by
    apply (le_div_iff₀ (pow_pos L0 _)).mpr
    have h := cut D hC
    simpa only [L, binaryScale, Nat.cast_add, Nat.cast_one, one_mul, mul_comm] using h
  have bLayer : 2*(10 : ℝ)^17 ≤ L := (le_max_left _ _).trans lg
  have bSurvive : (16 : ℝ)^r * 10^17 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans lg)
  have bGamma : 2*(160*K) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans lg)
  have layers : 2*((D : ℝ)/L^J) ≤ familyBudget A D :=
    divide_of_log_margin L1 D0.le (by norm_num) bLayer J3
  have survive : (16 : ℝ)^r*((D : ℝ)/L^r) ≤ familyBudget A D :=
    divide_of_log_margin L1 D0.le (by norm_num) bSurvive le_rfl
  have rel : 1/(K*L^(2*G)) ≤ workingGamma r D := by
    let Ld := (binaryScale d : ℝ)
    have LdPos : 0 < Ld := Nat.cast_pos.mpr (binaryScale_pos d)
    have LdLe : Ld ≤ L := Nat.cast_le.mpr (workingDegree_log_bounds D).1
    have Kpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ LdPos.le LdLe (2*G)) K0.le
    have gamma : workingGamma r D = 1/(K*Ld^(2*G)) := by
      have g : workingGamma r D = 1/(400*(binaryPrecision r d : ℝ)) := by
        push_cast [workingGamma, binaryGamma, d]
        rfl
      rw [g, binaryPrecision_cast, mul_assoc]
    rw [gamma]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos K0 (pow_pos LdPos _)) Kpow
  have gamma : 2*((D : ℝ)/L^J) ≤ workingGamma r D*(D : ℝ)/160 := calc
    _ ≤ (D : ℝ)/((160*K)*L^(2*G)) :=
      divide_of_log_margin L1 D0.le (mul_pos (by norm_num) K0) bGamma JG
    _ = (1/(K*L^(2*G)))*(D : ℝ)/160 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rel D0.le) (by norm_num)
  have work : (d : ℝ) ≤ (D : ℝ)/40 := by
    have d2 : (2 : ℝ) ≤ (d : ℝ) := by
      change (2 : ℝ) ≤ (workingDegree D : ℝ)
      exact_mod_cast wit D hS
    have d0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have dPow : (40 : ℝ) ≤ (d : ℝ)^15 :=
      (by norm_num : (40 : ℝ) ≤ 2^15).trans (pow_le_pow_left₀ (by norm_num) d2 _)
    have cast : (d : ℝ)^16 ≤ (D : ℝ) := by
      change (workingDegree D : ℝ)^16 ≤ (D : ℝ)
      exact_mod_cast (workingDegree_band DPos).1
    apply (le_div_iff₀ (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left dPow d0).trans (by simpa only [← pow_succ'] using cast)
  refine ⟨first, layers, gamma, survive, work, ?_⟩
  simpa only [binaryScale, Nat.cast_add, Nat.cast_one] using ample D hR

theorem familyBudget_le {A D : Nat} : familyBudget A D ≤ (D : ℝ)/40 := by
  have l1 : (1 : ℝ) ≤ (binaryScale D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (binaryScale_pos D)
  have one : (1 : ℝ) ≤ (binaryScale D : ℝ)^(3*A) := one_le_pow₀ l1
  have den : (40 : ℝ) ≤ 10^17*(binaryScale D : ℝ)^(3*A) := by linarith only [one]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) den

/-- The inverse-polylogarithmic family size dominates any strictly
smaller polynomial degree on the common dyadic entropy scale. -/
theorem eventually_familyCount_ge_dyadicPower (A scale power C : Nat) (gap : power < scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, C*(dyadicDegreeRoot D scale)^power ≤ familyCount A D := by
  let K := (C : ℝ)*10^17
  obtain ⟨D₀, positive, bound⟩ := eventually_log2_succ_pow_le_degree (2^scale*K^scale) (by positivity)
    ((3*A)*scale)
  refine ⟨D₀, positive, ?_⟩
  intro D large
  let U := (dyadicDegreeRoot D scale : ℝ)
  let L := (binaryScale D : ℝ)
  have U1 : 1 ≤ U := by
    change (1 : ℝ) ≤ (dyadicDegreeRoot D scale : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (dyadicDegreeRoot_pos D scale)
  have L0 : 0 < L := Nat.cast_pos.mpr (binaryScale_pos D)
  have powBounds := dyadicDegreeRoot_power_bounds (positive.trans_le large) (Nat.zero_lt_of_lt gap)
  have lower : U^scale ≤ (D : ℝ) := by
    change (dyadicDegreeRoot D scale : ℝ)^scale ≤ (D : ℝ)
    exact_mod_cast powBounds.1
  have upper : (D : ℝ) ≤ 2^scale*U^scale := by
    change (D : ℝ) ≤ 2^scale*(dyadicDegreeRoot D scale : ℝ)^scale
    exact_mod_cast powBounds.2.le
  have lead : (K*L^(3*A))^scale ≤ U^scale := by
    have b := (bound D large).trans upper
    have b' : 2^scale*(K^scale*L^(3*A*scale)) ≤ 2^scale*U^scale := by
      simpa only [L, binaryScale, Nat.cast_add, Nat.cast_one, mul_assoc] using b
    rw [mul_pow, ← pow_mul]
    exact le_of_mul_le_mul_left b' (by positivity)
  have logs := le_of_pow_le_pow_left₀ (Nat.ne_of_gt (Nat.zero_lt_of_lt gap)) (by linarith only [U1]) lead
  apply Nat.le_floor
  unfold familyBudget
  push_cast
  change (C : ℝ)*U^power ≤ (D : ℝ)/(10^17*L^(3*A))
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (K*L^(3*A))*U^power := by dsimp only [K]; ring
    _ ≤ U*U^power := mul_le_mul_of_nonneg_right logs (by positivity)
    _ = U^(power+1) := (pow_succ' U power).symm
    _ ≤ U^scale := pow_le_pow_right₀ U1 gap
    _ ≤ _ := lower

theorem reserveDensity_bounds {A D N : Nat} {p : ℝ} (Np : (D : ℝ)/10 ≤ (N : ℝ))
    (positive : 0 < D) (slack : 1/(1000*(binaryScale D : ℝ)^A) ≤ p)
    (h : (4096*10*(4000 : ℝ)^4)*(binaryScale D : ℝ)^(4*A) ≤ (D : ℝ)) :
    4096 ≤ (p/4)^4*(N : ℝ) ∧ familyBudget A D ≤ (p/4)^3*(N : ℝ)/1024 := by
  let L := (binaryScale D : ℝ)
  have L0 : 0 < L := Nat.cast_pos.mpr (binaryScale_pos D)
  have D0 : 0 < (D : ℝ) := Nat.cast_pos.mpr positive
  have dLo : 1/(4000*L^A) ≤ p/4 := calc
    _ = (1/(1000*L^A))/4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right slack (by norm_num)
  have compare (k : Nat) : (1/(4000*L^A))^k*((D : ℝ)/10) ≤ (p/4)^k*(N : ℝ) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) dLo _) Np (by positivity)
      (pow_nonneg ((by positivity : 0 ≤ 1/(4000*L^A)).trans dLo) _)
  refine ⟨le_trans ?_ (compare 4), le_trans ?_
    (div_le_div_of_nonneg_right (compare 3) (by norm_num))⟩
  · rw [div_pow, one_pow, mul_pow, ← pow_mul L, Nat.mul_comm A 4]
    rw [mul_comm, mul_one_div, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [L, mul_comm, mul_left_comm, mul_assoc] using h
  · unfold familyBudget
    change (D : ℝ)/(10^17*L^(3*A)) ≤ (1/(4000*L^A))^3*((D : ℝ)/10)/1024
    rw [div_pow, one_pow, mul_pow, ← pow_mul L, Nat.mul_comm A 3, mul_comm (1/_), mul_one_div, div_div, div_div]
    apply div_le_div_of_nonneg_left D0.le (by positivity)
    have p0 : 0 ≤ L^(3*A) := by positivity
    nlinarith only [p0]

end
end WeakTotalColoring.Rainbow.PaletteSampling

import WeakTotalColoringMathlib.DyadicDegreeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.SparseStartup

set_option maxRecDepth 2048 in
/-- A common rate calculation for the row and load exposures. -/
theorem eventually_startup_tail_arithmetic (scale : Nat) (largeScale : 1110≤scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      let r : ℝ := dyadicDegreeRoot D scale
      let z : ℝ := r^(scale-550)
      let t : ℝ := 1/(D:ℝ)^55
      0<z ∧ 0<t ∧
      ∀ L budget cap θ : ℝ, 0<L → L≤10000*r^2 → 0<budget → budget≤1000*D*r →
        0≤cap → cap≤60*D → 0≤θ → θ≤1/(D:ℝ)^120 →
        z+2*cap*(θ+t)≤2*z ∧
        2*Real.exp (-(z^2)/(2*(L^2*budget+L*z)))+θ/t+θ≤1/(D:ℝ)^50 := by
  have scalePos : 0<scale := by omega
  let C : Nat := 300000000000
  obtain ⟨logCut,logCutPos,logBound⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 1 1 scalePos
  obtain ⟨rootCut,_,rootBound⟩ := eventually_dyadicDegreeRoot_ge scale (80*C*2^scale) scalePos
  refine ⟨max 240 (max logCut rootCut),by omega,?_⟩
  intro D largeD
  have Dlarge : 240≤D := le_trans (le_max_left _ _) largeD
  have Dpos : 0<D := by omega
  let r : ℝ := dyadicDegreeRoot D scale
  let d : ℝ := D
  let z : ℝ := r^(scale-550)
  let t : ℝ := 1/d^55
  have dr : 240≤d := by dsimp only [d]; exact_mod_cast Dlarge
  have d1 : 1≤d := by linarith only [dr]
  have dp : 0<d := by linarith only [dr]
  have r1 : 1≤r := by
    dsimp only [r]
    exact_mod_cast (Nat.succ_le_of_lt (dyadicDegreeRoot_pos D scale))
  have rp : 0<r := by linarith only [r1]
  have zp : 0<z := by dsimp only [z]; positivity
  have tp : 0<t := by dsimp only [t]; positivity
  change 0<z ∧ 0<t ∧ _
  refine ⟨zp,tp,?_⟩
  intro L budget cap θ Lpos Llarge bpos blarge cap0 caplarge θ0 θlarge
  change θ≤1/d^120 at θlarge
  change z+2*cap*(θ+t)≤2*z ∧
    2*Real.exp (-(z^2)/(2*(L^2*budget+L*z)))+θ/t+θ≤1/d^50
  have dyadic := dyadicDegreeRoot_power_bounds Dpos scalePos
  have dyadicLower : r^scale≤d := by dsimp only [r,d]; exact_mod_cast dyadic.1
  have dyadicUpper : d≤2^scale*r^scale := by dsimp only [r,d]; exact_mod_cast dyadic.2.le
  have zd : z≤d := (pow_le_pow_right₀ r1 (by omega)).trans dyadicLower
  have zOne : 1≤z := one_le_pow₀ r1
  have logRate : (D.log2:ℝ)+1 ≤ r := by
    have h := logBound D ((le_max_left _ _).trans ((le_max_right _ _).trans largeD))
    simp at h
    dsimp only [r]
    exact_mod_cast h
  have rootRate : (80:ℝ)*(C:ℝ)*2^scale≤r := by
    have h := rootBound D ((le_max_right _ _).trans ((le_max_right _ _).trans largeD))
    dsimp only [r]
    exact_mod_cast h
  have θt : θ≤t := θlarge.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ d1 (by decide)))
  have smallShift : 240*d*t≤1 := by
    have num : 240*d ≤ d^55 := by
      calc
        _ ≤ d*d := mul_le_mul_of_nonneg_right dr dp.le
        _ = d^2 := by ring
        _ ≤ _ := pow_le_pow_right₀ d1 (by decide)
    simpa only [t,mul_one_div] using (div_le_one (show 0<d^55 by positivity)).mpr num
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right caplarge (show 0≤θ+t by linarith only [θ0,tp])
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right θt t) (show 0≤60*d by positivity)
    change cap≤60*d at caplarge
    nlinarith only [h₁,h₂,smallShift,zOne]
  let den := 2*(L^2*budget+L*z)
  have denPos : 0<den := mul_pos (by norm_num) (add_pos (mul_pos (pow_pos Lpos 2) bpos) (mul_pos Lpos zp))
  have Lsq : L^2 ≤ (10000*r^2)^2 := pow_le_pow_left₀ Lpos.le Llarge _
  have first : L^2*budget ≤ (10000*r^2)^2*(1000*d*r) :=
    mul_le_mul Lsq blarge bpos.le (by positivity)
  have second : L*z ≤ (10000*r^2)*d := mul_le_mul Llarge zd zp.le (by positivity)
  have rPower : r^2≤r^5 := pow_le_pow_right₀ r1 (by decide)
  have smallPart := mul_le_mul_of_nonneg_left rPower (show 0≤10000*d by positivity)
  have denSmall : den≤(C:ℝ)*d*r^5 := by
    dsimp only [den,C]
    push_cast
    nlinarith only [first,second,smallPart,show 0≤d*r^5 by positivity]
  have rate : (80:ℝ)*((D.log2:ℝ)+1) ≤ z^2/den := by
    apply (le_div_iff₀ denPos).mpr
    calc
      _ ≤ (80*r)*((C:ℝ)*d*r^5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left logRate (by norm_num)) denSmall denPos.le (by positivity)
      _ ≤ (80*r)*((C:ℝ)*(2^scale*r^scale)*r^5) := by gcongr
      _ = (80*(C:ℝ)*2^scale)*r^(scale+6) := by rw [pow_add]; ring
      _ ≤ r*r^(scale+6) := mul_le_mul_of_nonneg_right rootRate (by positivity)
      _ = r^(scale+7) := by rw [show scale+7=scale+6+1 by omega,pow_succ]; ring
      _ ≤ z^2 := by
        dsimp only [z]
        rw [← pow_mul]
        exact pow_le_pow_right₀ r1 (by omega)
  have expSmall := exp_neg_le_inverse_power_of_degree Dpos 80 (by simpa using rate)
  have invOrder (k : Nat) (hk : 51≤k) : 1/d^k≤1/d^51 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ d1 hk)
  have ratio : θ/t≤1/d^65 := by
    refine (div_le_div_of_nonneg_right θlarge tp.le).trans_eq ?_
    dsimp only [t]
    rw [show (120:Nat)=65+55 by decide,pow_add]
    field_simp
  have total : 4*(1/d^51)≤1/d^50 := by
    rw [show (51:Nat)=50+1 by decide,pow_succ]
    have h : (4:ℝ)≤d := by linarith only [dr]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (show 0<d^50*d by positivity) (show 0<d^50 by positivity)).mpr
    rw [one_mul,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left h (show 0≤d^50 by positivity)
  change 2*Real.exp (-(z^2)/den)+θ/t+θ≤_
  have expTerm : Real.exp (-(z^2)/den)≤1/d^51 := by
    rw [neg_div]
    exact expSmall.trans (invOrder 80 (by decide))
  have θTerm := θlarge.trans (invOrder 120 (by decide))
  have ratioTerm := ratio.trans (invOrder 65 (by decide))
  linarith only [expTerm,θTerm,ratioTerm,total]

end WeakTotalColoring.SparseStartup

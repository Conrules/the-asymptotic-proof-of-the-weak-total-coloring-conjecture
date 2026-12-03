import WeakTotalColoringMathlib.OptionWeightedSelectionCriterion
import WeakTotalColoringMathlib.DyadicDegreeScale

namespace WeakTotalColoring.OptionTable

noncomputable section

def weightedOptionRoot (D scale : Nat) : Nat := (dyadicDegreeRoot D scale)^10

def weightedOptionFailurePower (incidencePower : Nat) : Nat := 300+32*incidencePower

def weightedOptionAtomSize (D incidencePower : Nat) : Nat := (incidencePower+1)*(D.log2+1)+10

/-- The dyadic slack used by the option iteration permits any fixed
inverse power of the common root once that root's scale is large enough. -/
theorem optionSlackLower_le_inverse_root {D scale exponent : Nat} (room : 32768*exponent ≤ scale) :
    optionSlackLower D ≤ 1/(dyadicDegreeRoot D scale : ℚ)^exponent := by
  let ell := D.log2
  let k := ell/scale
  have h : (k*exponent*2048)*16 ≤ ell := by
    have v := (Nat.mul_le_mul_left k room).trans (Nat.div_mul_le_self D.log2 scale)
    calc
      _ = k*(32768*exponent) := by ring
      _ ≤ ell := v
  have fitting : k*exponent*2048 ≤ optionScaleExponent D := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < (16 : Nat))).mpr h
    exact h.trans (Nat.le_add_right _ _)
  have exponentBound : k*exponent ≤ optionScaleExponent D/2048 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2048 : Nat))).mpr fitting
  unfold optionSlackLower dyadicDegreeRoot
  push_cast
  rw [← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) exponentBound)

theorem scaledWeightedGrowth_sub_one_le {R : Nat} (large : 1 ≤ R) :
    scaledWeightedGrowth R-1 ≤ 1200/(R : ℚ) := by
  have r1 : (1 : ℚ) ≤ R := by exact_mod_cast large
  have r0 : 0 < (R : ℚ) := zero_lt_one.trans_le r1
  have rp : (R : ℚ) ≤ (R : ℚ)^14 := by
    simpa only [pow_one] using pow_le_pow_right₀ r1 (by decide : 1 ≤ 14)
  have h (c : ℚ) (c0 : 0 ≤ c) : c/(R : ℚ)^14 ≤ c/(R : ℚ) :=
    div_le_div_of_nonneg_left c0 r0 rp
  unfold scaledWeightedGrowth scaledErrorCorrelation narrowingSlackPenalty narrowingTrim narrowingRate
  push_cast
  have a := h 45 (by norm_num)
  have b := h 88 (by norm_num)
  have c := h 1 (by norm_num)
  have d : (0 : ℚ) ≤ 1/(R : ℚ) := by positivity
  simp only [div_eq_mul_inv] at a b c d ⊢
  linarith only [a,b,c,d]

theorem weightedOption_atom_budget {D multiplicity I : Nat} (D0 : 0 < D)
    (m : multiplicity ≤ D^I) :
    ((2*D : Nat) : ℝ)*multiplicity*(2*(1/2 : ℝ)^weightedOptionAtomSize D I) ≤ 1/100 := by
  let L := D.log2+1
  have hd : D < 2^L := (Nat.log2_lt D0.ne').mp (Nat.lt_succ_self _)
  have hDR : (D : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hd.le
  have hMR : (multiplicity : ℝ) ≤ (D : ℝ)^I := by exact_mod_cast m
  have hPow : (D : ℝ)*(multiplicity : ℝ) ≤ (2 : ℝ)^((I+1)*L) := by
    calc
      _ ≤ (D : ℝ)*(D : ℝ)^I := mul_le_mul_of_nonneg_left hMR (Nat.cast_nonneg _)
      _ = (D : ℝ)^(I+1) := by rw [pow_succ,mul_comm]
      _ ≤ ((2 : ℝ)^L)^(I+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hDR _
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have positive : (0 : ℝ) < (2 : ℝ)^((I+1)*L) := by positivity
  unfold weightedOptionAtomSize
  change ((2*D : Nat) : ℝ)*multiplicity*(2*(1/2 : ℝ)^((I+1)*L+10)) ≤ _
  push_cast
  rw [div_pow, one_pow, pow_add]
  calc
    _ = 4*((D : ℝ)*multiplicity)/((2 : ℝ)^((I+1)*L)*2^10) := by field_simp [positive.ne']; ring
    _ ≤ 4*((2 : ℝ)^((I+1)*L))/((2 : ℝ)^((I+1)*L)*2^10) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) (by positivity)
    _ = 4/(2 : ℝ)^10 := by field_simp [positive.ne']
    _ ≤ _ := by norm_num

/-- Bounds the exact local dependency budget of the core and weighted
tests from the degree and the permitted polynomial incidence. -/
theorem weightedOption_local_budget {D q R multiplicity rows I : Nat}
    (large : 8 ≤ R) (degree : D ≤ R^16) (palette : q ≤ D+1)
    (m : multiplicity ≤ D^I) (rowsSmall : rows ≤ R^34) :
    4*(3*(1/(R : ℚ)^weightedOptionFailurePower I))*
      ((((max (10*(D+1)^3) rows)*
        ((2*D+1)^5*(q+2)+(D*multiplicity+(2*D+1)^4*D*multiplicity)) : Nat) : ℚ)+1) ≤ 1 := by
  let a := (R : ℚ)
  let e := 102+16*I
  have a8 : 8 ≤ a := by dsimp [a]; exact_mod_cast large
  have a0 : 0 < a := by linarith only [a8]
  have a1 : 1 ≤ a := by linarith only [a8]
  have d : (D : ℚ) ≤ a^16 := by dsimp [a]; exact_mod_cast degree
  have qD : (q : ℚ) ≤ (D : ℚ)+1 := by exact_mod_cast palette
  have a16 : 1 ≤ a^16 := one_le_pow₀ a1
  have four : 4*a^16 ≤ a^17 := by
    rw [pow_succ a 16]
    calc
      _ ≤ a*a^16 := mul_le_mul_of_nonneg_right (by linarith only [a8]) (pow_nonneg a0.le 16)
      _ = _ := mul_comm _ _
  have geometry1 : (D : ℚ)+1 ≤ a^17 := (by linarith only [d,a16] : _ ≤ 4*a^16).trans four
  have geometry2 : 2*(D : ℚ)+1 ≤ a^17 := (by linarith only [d,a16] : _ ≤ 4*a^16).trans four
  have colors : (q : ℚ)+2 ≤ a^17 := (by linarith only [d,qD,a16] : _ ≤ 4*a^16).trans four
  have read : (max (10*(D+1)^3) rows : ℚ) ≤ a^53 := by
    have core : 10*((D : ℚ)+1)^3 ≤ a^53 := by
      calc
        _ ≤ 10*(a^17)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) geometry1 _) (by norm_num)
        _ = 10*a^51 := by rw [← pow_mul]
        _ ≤ a^2*a^51 := mul_le_mul_of_nonneg_right
          ((show (10 : ℚ) ≤ 8^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) a8 _)) (pow_nonneg a0.le _)
        _ = _ := by rw [← pow_add]
    have ext : (rows : ℚ) ≤ a^34 := by dsimp [a]; exact_mod_cast rowsSmall
    exact max_le core (ext.trans (pow_le_pow_right₀ a1 (by decide)))
  have mBound : (multiplicity : ℚ) ≤ a^(16*I) := by
    have comp : (multiplicity : ℚ) ≤ (D : ℚ)^I := by exact_mod_cast m
    exact comp.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) d I).trans_eq (pow_mul _ _ _).symm)
  have col1 : (2*(D : ℚ)+1)^5*((q : ℚ)+2) ≤ a^e := by
    calc
      _ ≤ (a^17)^5*a^17 := mul_le_mul (pow_le_pow_left₀ (by positivity) geometry2 _) colors (by positivity) (by positivity)
      _ = a^102 := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ a1 (by dsimp [e]; omega)
  have col2 : (D : ℚ)*(multiplicity : ℚ) ≤ a^e := by
    calc
      _ ≤ a^16*a^(16*I) := mul_le_mul d mBound (by positivity) (by positivity)
      _ = a^(16+16*I) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ a1 (by dsimp [e]; omega)
  have col3 : (2*(D : ℚ)+1)^4*(D : ℚ)*(multiplicity : ℚ) ≤ a^e := by
    calc
      _ ≤ (a^17)^4*a^16*a^(16*I) := mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (by positivity) geometry2 _) d (by positivity) (by positivity))
        mBound (by positivity) (by positivity)
      _ = a^(84+16*I) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ a1 (by dsimp [e]; omega)
  let c := (2*(D : ℚ)+1)^5*((q : ℚ)+2)+
    ((D : ℚ)*multiplicity+(2*(D : ℚ)+1)^4*(D : ℚ)*multiplicity)
  have col : c ≤ a^(e+1) := by
    have h := mul_le_mul_of_nonneg_right (show (3 : ℚ) ≤ a by linarith only [a8]) (pow_nonneg a0.le e)
    rw [mul_comm a, ← pow_succ] at h
    dsimp [c]
    linarith only [col1,col2,col3,h]
  let cap := (max (10*(D+1)^3) rows : ℚ)
  have capBound : cap*c ≤ a^(53+e+1) := by
    calc
      _ ≤ a^53*a^(e+1) := mul_le_mul read col (by dsimp [c]; positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1
  have plus : cap*c+1 ≤ 2*a^(53+e+1) := by linarith only [capBound,one_le_pow₀ a1 (n := 53+e+1)]
  have high : 24*a^(53+e+1) ≤ a^weightedOptionFailurePower I := by
    calc
      _ ≤ a^2*a^(53+e+1) := mul_le_mul_of_nonneg_right
        ((show (24 : ℚ) ≤ 8^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) a8 _)) (by positivity)
      _ = a^(2+(53+e+1)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ a1 (by unfold weightedOptionFailurePower; dsimp [e]; omega)
  push_cast
  change 4*(3*(1/a^weightedOptionFailurePower I))*(cap*c+1) ≤ 1
  rw [show 4*(3*(1/a^weightedOptionFailurePower I))*(cap*c+1) =
    (12*(cap*c+1))/a^weightedOptionFailurePower I by ring]
  exact (div_le_one (pow_pos a0 _)).mpr (((mul_le_mul_of_nonneg_left plus (by norm_num)).trans_eq (by ring)).trans high)

end

end WeakTotalColoring.OptionTable

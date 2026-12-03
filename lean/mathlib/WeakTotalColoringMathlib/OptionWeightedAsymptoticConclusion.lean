import WeakTotalColoringMathlib.OptionWeightedGrowth

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem weightedOption_initial_mass_le (coeff : A.Id → Nat) {D scale C : Nat} (D0 : 0 < D)
    (rows : ∀ x, 0 < (A.row x).length → D ≤ 10*(A.row x).length)
    (mass : (∑ e : A.Id, coeff e)*weightedOptionRoot D scale^40 ≤ C*D^2) :
    A.weightedOptionMass (fun e => (coeff e : ℚ)) ≤ weightedOptionInitialMass D scale C := by
  let d := (D : ℚ)
  let U := (weightedOptionRoot D scale : ℚ)
  let Cq := (C : ℚ)
  let Q := ((∑ e : A.Id, coeff e : Nat) : ℚ)
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast D0
  have U0 : 0 < U := by dsimp [U]; exact_mod_cast weightedOptionRoot_pos D scale
  have bound : Q*U^40 ≤ Cq*d^2 := by dsimp [Q,U,Cq,d]; exact_mod_cast mass
  have option (e : A.Id) : A.weight e ≤ 10/d := by
    unfold weight
    have pos : 0 < (A.row (A.source e)).length := Nat.zero_lt_of_lt e.2.isLt
    have raw := rows (A.source e) pos
    apply (div_le_div_iff₀ (by exact_mod_cast pos) d0).mpr
    simpa only [one_mul] using (show d ≤ 10*((A.row (A.source e)).length : ℚ) by dsimp [d]; exact_mod_cast raw)
  calc
    _ ≤ Q*(10/d) := by
      unfold weightedOptionMass Q
      rw [Nat.cast_sum,Finset.sum_mul]
      exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (option e) (Nat.cast_nonneg _))
    _ ≤ (Cq*d^2/U^40)*(10/d) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos U0 _)).mpr bound) (by positivity)
    _ = 10*Cq*d/U^40 := by field_simp [d0.ne',U0.ne']
    _ ≤ _ := by
      change 10*Cq*d/U^40 ≤ 20*(Cq+1)*d/U^40
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by have h : 0 ≤ Cq := Nat.cast_nonneg _; linarith only [h]) d0.le) (pow_nonneg U0.le _)

theorem weightedOption_threshold_score_le_root {D scale C I k : Nat}
    (D0 : 0 < D) (scaleLarge : 6560 ≤ scale) (mLarge : 4096 ≤ optionScaleExponent D)
    (room : (2^scale*(10000*(C+I+20)))*(D.log2+1)^(k+3) ≤ dyadicDegreeRoot D scale)
    (fixedColor : Bool) :
    ((weightedOptionRounds D : ℚ)+1)*weightedOptionThreshold D scale C fixedColor ≤
      (dyadicDegreeRoot D scale : ℚ)^(scale-8) := by
  let r := (dyadicDegreeRoot D scale : ℚ)
  let d := (D : ℚ)
  let L := (D.log2 : ℚ)+1
  let B := (C : ℚ)+1
  let w := (weightedOptionRounds D : ℚ)+1
  have r0 : 0 < r := by dsimp [r]; exact_mod_cast dyadicDegreeRoot_pos D scale
  have r1 : 1 ≤ r := by dsimp [r]; exact_mod_cast Nat.succ_le_of_lt (dyadicDegreeRoot_pos D scale)
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast D0
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [Nat.cast_nonneg (α := ℚ) D.log2]
  have L0 : 0 ≤ L := by linarith only [L1]
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have wLe : w ≤ 2*L := by
    have h : (weightedOptionRounds D : ℚ) ≤ L := by dsimp [L]; exact_mod_cast weightedOptionRounds_le mLarge
    dsimp [w]
    linarith only [h,L1]
  have w0 : 0 ≤ w := by dsimp [w]; positivity
  have dUpper : d ≤ (2 : ℚ)^scale*r^scale := by
    dsimp [d,r]
    exact_mod_cast (dyadicDegreeRoot_power_bounds D0 (by omega : 0 < scale)).2.le
  have prefactor : (2 : ℚ)^scale*8000*B*L^2 ≤ r := by
    have nCoeff : 8000*(C+1) ≤ 10000*(C+I+20) := by omega
    have nPow := Nat.pow_le_pow_right (show 0 < D.log2+1 by omega) (show 2 ≤ k+3 by omega)
    have h := (Nat.mul_le_mul (Nat.mul_le_mul_left (2^scale) nCoeff) nPow).trans room
    dsimp [B,L,r]
    have real : ((2 : ℚ)^scale*(8000*((C : ℚ)+1)))*(((D.log2 : ℚ)+1)^2) ≤
        (dyadicDegreeRoot D scale : ℚ) := by exact_mod_cast h
    simpa only [mul_assoc] using real
  have boundNumerator : (8000*B*L^2)*d ≤ r*r^scale := by
    calc
      _ ≤ (8000*B*L^2)*((2 : ℚ)^scale*r^scale) :=
        mul_le_mul_of_nonneg_left dUpper (by positivity)
      _ = ((2 : ℚ)^scale*8000*B*L^2)*r^scale := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right prefactor (pow_nonneg r0.le _)
  have power (j : Nat) (big : 9 ≤ j) : r*r^scale/r^j ≤ r^(scale-8) := by
    apply (div_le_iff₀ (pow_pos r0 _)).mpr
    rw [mul_comm r, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ r1 (by omega)
  cases fixedColor with
  | false =>
    change w*(200*L*(20*B*d/(r^10)^40)) ≤ r^(scale-8)
    rw [← pow_mul]
    calc
      _ ≤ (2*L)*(200*L*(20*B*d/r^400)) :=
        mul_le_mul_of_nonneg_right wLe (by positivity)
      _ = ((8000*B*L^2)*d)/r^400 := by ring
      _ ≤ (r*r^scale)/r^400 := div_le_div_of_nonneg_right boundNumerator (pow_nonneg r0.le _)
      _ ≤ _ := power 400 (by decide)
  | true =>
    change w*(B*d/r^10) ≤ r^(scale-8)
    have extra : 2*L ≤ 8000*L^2 := by
      have lSquare : L ≤ L^2 := by simpa only [pow_one] using pow_le_pow_right₀ L1 (by decide : 1 ≤ 2)
      nlinarith only [lSquare,L0]
    calc
      _ ≤ (2*L)*(B*d/r^10) := mul_le_mul_of_nonneg_right wLe (by positivity)
      _ ≤ (8000*L^2)*(B*d/r^10) := mul_le_mul_of_nonneg_right extra (by positivity)
      _ = ((8000*B*L^2)*d)/r^10 := by ring
      _ ≤ (r*r^scale)/r^10 := div_le_div_of_nonneg_right boundNumerator (pow_nonneg r0.le _)
      _ ≤ _ := power 10 (by decide)

end

end WeakTotalColoring.OptionTable

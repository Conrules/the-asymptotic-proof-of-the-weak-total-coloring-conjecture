import WeakTotalColoringMathlib.OptionWeightedAsymptoticInputs

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u

theorem weightedOption_deviation_le {I : Type u} {q : Nat}
    (P : WeightedTestParameters I q) (t : I) {D R C k : Nat} (D0 : 0 < D) (R0 : 0 < R)
    (total : P.total t ≤ C*D^2) (cap : P.cap t ≤ D) (cap0 : 0 < P.cap t)
    (light : (P.color t).isSome = false → P.cap t ≤ (D.log2+1)^k) :
    P.deviationBudget (2*D) R t ≤
      6*((C : ℚ)+1)*(D : ℚ)*(((D.log2 : ℚ)+1)^(k+1))/(R : ℚ) := by
  let d := (D : ℚ)
  let a := (R : ℚ)
  let c := (C : ℚ)
  let L := (D.log2 : ℚ)+1
  let H := (P.cap t : ℚ)
  let size := (P.total t : ℚ)
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast D0
  have a0 : 0 < a := by dsimp [a]; exact_mod_cast R0
  have d1 : 1 ≤ d := by dsimp [d]; exact_mod_cast Nat.succ_le_of_lt D0
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [Nat.cast_nonneg (α := ℚ) D.log2]
  have L0 : 0 < L := by linarith only [L1]
  have Lpow : L ≤ L^(k+1) := by simpa only [pow_one] using pow_le_pow_right₀ L1 (show 1 ≤ k+1 by omega)
  have totalQ : size ≤ c*d^2 := by dsimp [size,c,d]; exact_mod_cast total
  have H0 : 0 ≤ H := Nat.cast_nonneg _
  have Hle : H ≤ d := by dsimp [H,d]; exact_mod_cast cap
  have logH : ((P.cap t).log2 : ℚ)+1 ≤ L := by
    dsimp [L]
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp (coefficientBands_cover D (P.cap t) cap cap0))
  have aCancel (v : ℚ) : (v/a^14)*a^13 = v/a := by
    rw [div_mul_eq_mul_div,show (14 : Nat) = 13+1 by decide,pow_add,pow_one]
    rw [mul_comm v, mul_div_mul_left v a (pow_ne_zero _ a0.ne')]
  cases tag : P.color t with
  | none =>
    have small : H ≤ L^k := by dsimp [H,L]; exact_mod_cast light (by simp [tag])
    have dSmall : size/(2*d) ≤ c*d := by
      apply (div_le_iff₀ (by positivity : 0 < 2*d)).mpr
      exact totalQ.trans (by nlinarith only [mul_nonneg c0 (sq_nonneg d)])
    have read : size/(2*d)+(2*(2*d)+1) ≤ (c+5)*d := by linarith only [dSmall,d1]
    unfold WeightedTestParameters.deviationBudget
    simp only [tag,Option.isSome_none,Bool.false_eq_true,if_false,Nat.cast_mul,Nat.cast_ofNat]
    change ((size/(2*d)+(2*(2*d)+1))*(H/a^14))*a^13 ≤ 6*(c+1)*d*L^(k+1)/a
    rw [← mul_div_assoc, aCancel]
    apply div_le_div_of_nonneg_right _ a0.le
    calc
      _ ≤ ((c+5)*d)*L^k := mul_le_mul read small H0 (by positivity)
      _ ≤ (6*(c+1)*d)*L^(k+1) := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [c0]) d0.le)
        (pow_le_pow_right₀ L1 (by omega)) (pow_nonneg L0.le _) (by positivity)
  | some color =>
    have sum : 2*size/(2*d) ≤ c*d := by
      apply (div_le_iff₀ (by positivity : 0 < 2*d)).mpr
      nlinarith only [totalQ]
    have around : 2*(((P.cap t).log2 : ℚ)+1)*H ≤ 2*L*d :=
      mul_le_mul (mul_le_mul_of_nonneg_left logH (by norm_num)) Hle H0 (by positivity)
    unfold WeightedTestParameters.deviationBudget
    simp only [tag,Option.isSome_some,if_true,Nat.cast_mul,Nat.cast_ofNat]
    change ((2*size/(2*d)+2*(((P.cap t).log2 : ℚ)+1)*H)/a^14)*a^13 ≤ 6*(c+1)*d*L^(k+1)/a
    rw [aCancel]
    apply div_le_div_of_nonneg_right _ a0.le
    calc
      _ ≤ c*d+2*L*d := add_le_add sum around
      _ ≤ (c+2)*d*L := by
        have h := mul_le_mul_of_nonneg_left L1 (mul_nonneg c0 d0.le)
        nlinarith only [h]
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [c0]) d0.le) Lpow L0.le (by positivity)

theorem weightedOption_growth_budget {I : Type u} {q : Nat}
    (P : WeightedTestParameters I q) (t : I) {D scale C J k : Nat} (D0 : 0 < D) (scaleLarge : 6560 ≤ scale)
    (large : 4096 ≤ optionScaleExponent D)
    (room : (10000*(C+J+20))*(D.log2+1)^(k+3) ≤ weightedOptionRoot D scale)
    (dev : P.deviationBudget (2*D) (2^optionScaleExponent D) t ≤
      6*((C : ℚ)+1)*(D : ℚ)*(((D.log2 : ℚ)+1)^(k+1))/((2^optionScaleExponent D : Nat) : ℚ)) :
    (scaledWeightedGrowth (2^optionScaleExponent D)-1)*weightedMassAllowance (weightedOptionRounds D)
      (fun _ => weightedOptionInitialMass D scale C) (fun _ => weightedOptionMassIncrement D scale C) 0 t +
      8*P.deviationBudget (2*D) (2^optionScaleExponent D) t ≤ weightedOptionMassIncrement D scale C := by
  let U := (weightedOptionRoot D scale : ℚ)
  let a := ((2^optionScaleExponent D : Nat) : ℚ)
  let L := (D.log2 : ℚ)+1
  let d := (D : ℚ)
  let B := (C : ℚ)+1
  let M := weightedOptionInitialMass D scale C
  have U1 : 1 ≤ U := by dsimp [U]; exact_mod_cast Nat.succ_le_of_lt (weightedOptionRoot_pos D scale)
  have U0 : 0 < U := zero_lt_one.trans_le U1
  have a0 : 0 < a := by dsimp [a]; positivity
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast D0
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have L0 : 0 < L := by dsimp [L]; positivity
  have M0 : 0 ≤ M := by dsimp [M,weightedOptionInitialMass]; positivity
  have UR : U^41 ≤ a := by dsimp [U,a]; exact_mod_cast weightedOptionRoot_le_scale D scale scaleLarge
  have Ule : U ≤ a := (show U ≤ U^41 by
    simpa only [pow_one] using pow_le_pow_right₀ U1 (by decide : 1 ≤ 41)).trans UR
  have roomGrow : 4800*L ≤ a := by
    have hn := weightedOption_polylog_room room (a := 4800) (j := 1) (by omega) (by omega)
    have h : 4800*L ≤ U := by dsimp [U,L]; exact_mod_cast (by simpa only [pow_one] using hn :
        4800*(D.log2+1) ≤ weightedOptionRoot D scale)
    exact h.trans Ule
  have roomDev : 6*L^(k+2)*U^40 ≤ a := by
    have hn := weightedOption_polylog_room room (a := 6) (j := k+2) (by omega) (by omega)
    have h : 6*L^(k+2) ≤ U := by dsimp [U,L]; exact_mod_cast hn
    calc
      _ ≤ U*U^40 := mul_le_mul_of_nonneg_right h (pow_nonneg U0.le _)
      _ = U^41 := by rw [pow_succ U 40, mul_comm]
      _ ≤ a := UR
  have aN : 1 ≤ (2^optionScaleExponent D : Nat) := Nat.one_le_pow _ _ (by decide)
  have g := scaledWeightedGrowth_sub_one_le aN
  have maxM := weightedOption_max_mass (scale := scale) (C := C) large t
  have first :
      (scaledWeightedGrowth (2^optionScaleExponent D)-1)*
        weightedMassAllowance (weightedOptionRounds D) (fun _ => M)
          (fun _ => weightedOptionMassIncrement D scale C) 0 t ≤ M/(2*L) := by
    have scale : 2400/a ≤ 1/(2*L) := by
      apply (div_le_div_iff₀ a0 (by positivity : 0 < 2*L)).mpr
      linarith only [roomGrow]
    calc
      _ ≤ (1200/a)*(2*M) := mul_le_mul g maxM (by
        unfold weightedMassAllowance weightedOptionMassIncrement
        positivity) (by positivity)
      _ = (2400/a)*M := by ring
      _ ≤ (1/(2*L))*M := mul_le_mul_of_nonneg_right scale M0
      _ = _ := by rw [mul_comm, mul_one_div]
  have second :
      8*P.deviationBudget (2*D) (2^optionScaleExponent D) t ≤ M/(2*L) := by
    have scalar : 48*L^(k+1)/a ≤ 10/(U^40*L) := by
      apply (div_le_div_iff₀ a0 (mul_pos (pow_pos U0 _) L0)).mpr
      have h := mul_le_mul_of_nonneg_left roomDev (by norm_num : (0 : ℚ) ≤ 8)
      rw [show k+2 = (k+1)+1 by omega, pow_succ] at h
      calc
        _ = 8*(6*(L^(k+1)*L)*U^40) := by ring
        _ ≤ 8*a := h
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) a0.le
    calc
      _ ≤ 8*(6*B*d*L^(k+1)/a) := mul_le_mul_of_nonneg_left dev (by norm_num)
      _ = (B*d)*(48*L^(k+1)/a) := by ring
      _ ≤ (B*d)*(10/(U^40*L)) := mul_le_mul_of_nonneg_left scalar (mul_nonneg B0 d0.le)
      _ = _ := by
        change (B*d)*(10/(U^40*L)) = (20*B*d/U^40)/(2*L)
        rw [div_div]
        field_simp [U0.ne',L0.ne']
        ring
  change _ ≤ M/L
  calc
    _ ≤ M/(2*L)+M/(2*L) := add_le_add first second
    _ = _ := by field_simp [L0.ne']; ring

end

end WeakTotalColoring.OptionTable

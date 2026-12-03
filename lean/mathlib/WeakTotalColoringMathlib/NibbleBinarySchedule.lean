import WeakTotalColoringMathlib.NibblePolylogFailure

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

set_option maxRecDepth 1500
set_option maxHeartbeats 1000000

private theorem binary_overlap_calc {P d : ℝ} (P0 : 0 < P) (h : 200000*P^2 ≤ d) :
    (42 : ℝ) ≤ ((1/(400*P))/10)*((1/P)*d) := by
  have same : ((1/(400*P))/10)*((1/P)*d) = d/(4000*P^2) := by
    field_simp
    ring
  rw [same]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [h, sq_nonneg P]

private theorem binary_tolerance_calc {P γ ε E : ℝ} (P0 : 0 < P)
    (γEq : γ = 1/(400*P)) (εEq : ε = 1/(4000000*P)) (e : 1/P ≤ E) :
    1/(12800000000*P^4) ≤ min (γ*ε*E*(1/P)/8) (ε*(1/P)*E*(1/P)/32) := by
  have γ0 : 0 ≤ γ := by rw [γEq]; positivity
  have ε0 : 0 ≤ ε := by rw [εEq]; positivity
  apply le_min
  · calc
      1/(12800000000*P^4) = γ*ε*(1/P)*(1/P)/8 := by
        rw [γEq, εEq]
        field_simp
        ring
      _ ≤ _ := by gcongr
  · calc
      1/(12800000000*P^4) ≤ 1/(128000000*P^4) := by
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      _ = ε*(1/P)*(1/P)*(1/P)/32 := by
        rw [εEq]
        field_simp
        ring
      _ ≤ _ := by gcongr

theorem exists_binary_height_schedule (r d : Nat) (d0 : 0 < d)
    (overlap : 200000*(binaryPrecision r d : ℝ)^2 ≤ (d : ℝ)) :
    let γ := binaryGamma r d
    let ε := binaryEpsilon r d
    let rounds := binaryRounds r d
    let P := (binaryPrecision r d : ℝ)
    ∃ h : Nat → Rat, h 0 = (d : Rat) ∧ ∀ i < rounds,
      let g := (gammaAt 4 γ ε i : ℝ)
      let w := conflictAt 1 ε i
      (0 < h i ∧ ε < h i ∧ ε*w ≤ 1) ∧
      SmallRoundParameters 4 (h i : ℝ) g (ε : ℝ) (w : ℝ) ∧
      RoundBandTransfer 4 (h i : ℝ) g (w : ℝ) (ε : ℝ)
        (h (i+1) : ℝ) (gammaAt 4 γ ε (i+1) : ℝ) (conflictAt 1 ε (i+1) : ℝ) ∧
      localCountBound 4 (h i : ℝ) (w : ℝ) ≤ 14*P*(d : ℝ) ∧
      ((1/(12800000000*P^4)) : ℝ)*(d : ℝ) ≤ oneRoundTolerance 4 (h i : ℝ) g (ε : ℝ) (w : ℝ) := by
  let γ := binaryGamma r d
  let ε := binaryEpsilon r d
  let rounds := binaryRounds r d
  let P := (binaryPrecision r d : ℝ)
  have dR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d0
  have P0 : 0 < P := Nat.cast_pos.mpr (binaryPrecision_pos r d)
  have γEq : (γ : ℝ) = 1/(400*P) := by push_cast [γ, binaryGamma]; rfl
  have εEq : (ε : ℝ) = 1/(4000000*P) := by push_cast [ε, binaryEpsilon]; rfl
  obtain ⟨γ0, ε0, εhalf, εscale, _⟩ := binary_calibration r d
  have stepGamma (i : Nat) (upto : i ≤ rounds) : gammaAt 4 γ ε i ≤ 1 := by
    have upper := (binary_at_bounds r d upto).2.1
    have g : (gammaAt 4 γ ε i : ℝ) ≤ 1 := by linarith only [upper]
    exact_mod_cast g
  obtain ⟨h, h0, heights, bands, windows⟩ := exists_rational_heights 4 (by decide) (d : Rat) γ ε 1
    (Nat.cast_pos.mpr d0) (Rat.cast_pos.mp γ0) (Rat.cast_pos.mp ε0)
    ((Rat.cast_le (K := ℝ)).mp (by rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]; exact εhalf))
    (by norm_num) rounds stepGamma
  have roundsPos : 1 ≤ rounds := by
    change 0 < rounds
    unfold rounds binaryRounds binaryTime timeMultiplier
    exact Nat.mul_pos (Nat.mul_pos (by omega) (binaryScale_pos _))
      (Nat.mul_pos (by decide) (binaryPrecision_pos r d))
  have baseLo : 1/P ≤ Real.exp (-(ε : ℝ)*(4-1+1)) := by
    have x := (binary_exponent_bounds r d roundsPos (c := 4) (by norm_num) (by norm_num)).2
    have eq : -(4*(binaryEpsilon r d : ℝ)*((1 : Nat) : ℝ)) = -(ε : ℝ)*(4-1+1) := by
      change -(4*(ε : ℝ)*((1 : Nat) : ℝ)) = -(ε : ℝ)*(4-1+1)
      push_cast
      ring
    rwa [eq] at x
  refine ⟨h, h0, fun i hi => ?_⟩
  obtain ⟨gLo, gHi, wLo, wHi⟩ := binary_at_bounds r d hi.le
  let g := (gammaAt 4 γ ε i : ℝ)
  let w := conflictAt 1 ε i
  have w0 : 0 < (w : ℝ) := (one_div_pos.mpr P0).trans_le wLo
  have g0 : 0 < g := γ0.trans_le gLo
  have hPos : 0 < (h i : ℝ) := Rat.cast_pos.mpr (heights i)
  have hLo : (1/P)*(d : ℝ) ≤ (h i : ℝ) := by
    have low := (windows i hi.le).1
    push_cast at low
    have expLo := (binary_exponent_bounds r d hi.le (c := 4) (by norm_num) (by norm_num)).2
    have eq : Real.exp (-(4*(ε : ℝ)*(i : ℝ))) =
        (Real.exp (-(ε : ℝ)*((4 : ℝ)-1+1)))^i := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [eq] at expLo
    exact (mul_le_mul_of_nonneg_right expLo dR.le).trans (by simpa only [mul_comm] using low)
  have hHi : (h i : ℝ) ≤ P*(d : ℝ) := by
    have lean := (windows i hi.le).2
    push_cast at lean
    have plus : 1+4*(ε : ℝ)/2 ≤ Real.exp (2*(ε : ℝ)) := by
      linarith only [Real.add_one_le_exp (2*(ε : ℝ))]
    have exactEq : (Real.exp (2*(ε : ℝ)))^i = Real.exp (2*(ε : ℝ)*(i : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have upper := (pow_le_pow_left₀ (by linarith only [ε0] : 0 ≤ 1+4*(ε : ℝ)/2) plus i).trans
      (exactEq.trans_le (binary_exponent_bounds r d hi.le (c := 2) (by norm_num) (by norm_num)).1)
    exact lean.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left upper dR.le)
  have step : SmallRoundParameters 4 (h i : ℝ) g (ε : ℝ) (w : ℝ) := by
    refine ⟨by norm_num, hPos, g0.le, ε0.le, w0.le, gHi, ?_, ?_⟩
    · have wSq : (w : ℝ)^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ w0.le wHi 2
      have cap : 4+(w : ℝ)+(w : ℝ)^2+1 ≤ 7 := by linarith only [wSq, wHi]
      calc
        _ ≤ 7*(ε : ℝ) := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left cap ε0.le
        _ ≤ g/1000 := by linarith only [εscale, gLo, ε0]
    · have prod := mul_le_mul (div_le_div_of_nonneg_right gLo (by norm_num : (0 : ℝ) ≤ 10)) hLo
        (mul_nonneg (one_div_nonneg.mpr P0.le) dR.le) (by positivity : 0 ≤ g/10)
      calc
        _ ≤ ((γ : ℝ)/10)*((1/P)*(d : ℝ)) := by
          norm_num only
          rw [γEq]
          exact binary_overlap_calc P0 overlap
        _ ≤ _ := prod
  have keeps : (ε : ℝ)*(w : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left wHi ε0.le).trans (by linarith only [εhalf])
  refine ⟨⟨heights i, by exact_mod_cast (lt_of_lt_of_le (by linarith only [εhalf] : (ε : ℝ) < 1)
    step.height_ge_one), by exact_mod_cast keeps⟩, step, bands i hi, ?_, ?_⟩
  · unfold localCountBound
    calc
      _ ≤ 14*(P*(d : ℝ)) := by
        apply mul_le_mul _ hHi hPos.le (by norm_num)
        norm_num
        linarith only [wHi]
      _ = _ := by ring
  · have approx := tolerance_of_multiples 4 (one_div_pos.mpr P0) γ0 ε0 (one_div_pos.mpr P0) dR hLo gLo wLo wHi
    dsimp only at approx
    apply le_trans _ approx
    apply mul_le_mul_of_nonneg_right _ dR.le
    exact binary_tolerance_calc P0 γEq εEq baseLo

end
end WeakTotalColoring.Talagrand.NibbleConcentration

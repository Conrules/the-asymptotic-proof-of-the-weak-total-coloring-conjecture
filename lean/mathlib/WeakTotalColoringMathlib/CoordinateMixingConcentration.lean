import WeakTotalColoring.CoordinateKempeMixing
import WeakTotalColoringMathlib.DependencyClassConcentration
import WeakTotalColoringMathlib.ExponentialFreedman

namespace WeakTotalColoring.CoordinateKempeMixing

open FiniteProbability BinaryCoordinateMixing

noncomputable section
universe u

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)

private theorem cancel_scale (a b c w : ℝ) (hc : c ≠ 0) (hw : w ≠ 0) :
    a * b / c = w * a * b / (c * w) := by
  field_simp [hc, hw]

/-- The weighted upper-tail estimate for the actual randomized coordinate
round and group score. The size parameter is the number of classes times
the common weight of each eligible indicator. -/
theorem groupScore_upper_tail (coordinate group : Nat) (v : V) (active : coordinate < group)
    (cap : Nat) (bounded : ∀ x, (groupNeighbors old regular coordinate group x).length ≤ cap)
    (rate excess : ℝ) (rateNonneg : 0 ≤ rate) :
    let P := (KempeRound.law G (D + 1)).toReal
    let score := fun bits => (groupScore (recolor old coordinate bits) regular (coordinate + 1) group v : ℝ)
    let weight := (remainingWeight (group - (coordinate + 1)) : ℝ)
    let scale := ((8 * cap + 1 : Nat) : ℝ) * weight
    P.mass (fun bits => P.expectation score + excess ≤ score bits) ≤
      Real.exp (P.expectation score * (Real.exp (scale * rate) - 1 - scale * rate) / scale - rate * excess) := by
  let P := (KempeRound.law G (D + 1)).toReal
  let score := fun bits => (groupScore (recolor old coordinate bits) regular (coordinate + 1) group v : ℝ)
  let weight := (remainingWeight (group - (coordinate + 1)) : ℝ)
  let scale := ((8 * cap + 1 : Nat) : ℝ) * weight
  let tests := groupPairs old regular coordinate group v
  let hit := collisionHit old regular coordinate
  let reads := collisionReads old regular coordinate
  let count := DependencyClassConcentration.indicatorCount hit tests
  have positive : 0 < weight := Rat.cast_pos.mpr (remainingWeight_pos (group - (coordinate + 1)))
  have hscore : score = fun bits => weight * count bits := by
    funext bits
    dsimp only [score, weight, count, hit, tests]
    rw [groupScore_recolor_eq_count old regular coordinate group v active bits,
      DependencyClassConcentration.indicatorCount_eq_filter_length, Rat.cast_mul, Rat.cast_natCast, mul_comm]
  have hmean : P.expectation score = weight * P.expectation count := by
    rw [hscore, P.expectation_mul]
  have tail := DependencyClassConcentration.indicator_weighted_upper_tail_of_degree
    (fun _ : MixingPotentials.Coin G D => RandomCut.fairBit) hit reads tests
    (groupPairs_nodup old regular coordinate group v) (8 * cap)
    (fun p _ => groupPair_dependency_degree_le old regular coordinate group v active cap bounded p)
    (fun p _ => collisionHit_depends old regular coordinate p) weight rate excess rateNonneg
  change P.mass (fun bits => weight * P.expectation count + excess ≤ weight * count bits) ≤
    Real.exp (P.expectation count * (Real.exp (scale * rate) - 1 - scale * rate) /
      ((8 * cap + 1 : Nat) : ℝ) - rate * excess) at tail
  change P.mass (fun bits => P.expectation score + excess ≤ score bits) ≤ _
  rw [hmean]
  have event : (fun bits => weight * P.expectation count + excess ≤ score bits) =
      fun bits => weight * P.expectation count + excess ≤ weight * count bits := by
    rw [hscore]
  rw [event]
  refine tail.trans ?_
  apply Real.exp_le_exp.mpr
  apply le_of_eq
  have h : ((8 * cap + 1 : Nat) : ℝ) ≠ 0 := by positivity
  let f := Real.exp (scale * rate) - 1 - scale * rate
  exact congrArg (fun c => c - rate * excess)
    (cancel_scale (P.expectation count) f ((8 * cap + 1 : Nat) : ℝ) weight h positive.ne')

/-- The concrete Bernstein bound underlying the group deviation argument. -/
theorem groupScore_bernstein (coordinate group : Nat) (v : V) (active : coordinate < group)
    (cap : Nat) (bounded : ∀ x, (groupNeighbors old regular coordinate group x).length ≤ cap)
    {excess : ℝ} (hexcess : 0 < excess) :
    let P := (KempeRound.law G (D + 1)).toReal
    let score := fun bits => (groupScore (recolor old coordinate bits) regular (coordinate + 1) group v : ℝ)
    let scale := ((8 * cap + 1 : Nat) : ℝ) * (remainingWeight (group - (coordinate + 1)) : ℝ)
    let mean := P.expectation score
    P.mass (fun bits => mean + excess ≤ score bits) ≤
      Real.exp (-(excess ^ 2) / (4 * scale * (mean + excess))) := by
  let P := (KempeRound.law G (D + 1)).toReal
  let score := fun bits => (groupScore (recolor old coordinate bits) regular (coordinate + 1) group v : ℝ)
  let scale := ((8 * cap + 1 : Nat) : ℝ) * (remainingWeight (group - (coordinate + 1)) : ℝ)
  let mean := P.expectation score
  let rate := excess / (2 * scale * (mean + excess))
  have hMean : 0 ≤ mean := by
    apply P.expectation_nonneg
    intro row _ _
    have hweight := Rat.le_of_lt (remainingWeight_pos (group - (coordinate + 1)))
    change (0 : ℝ) ≤ (groupScore (recolor old coordinate row.1) regular (coordinate + 1) group v : ℝ)
    rw [groupScore_recolor_eq_count old regular coordinate group v active row.1]
    exact Rat.cast_nonneg.mpr (Rat.mul_nonneg Rat.natCast_nonneg hweight)
  have hW : 0 < (remainingWeight (group - (coordinate + 1)) : ℝ) :=
    Rat.cast_pos.mpr (remainingWeight_pos (group - (coordinate + 1)))
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  have hTotal : 0 < mean + excess := add_pos_of_nonneg_of_pos hMean hexcess
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  have balance : (2 * scale * (mean + excess)) * rate = excess := by
    dsimp only [rate]
    field_simp
  have small : scale * rate ≤ 1 / 2 := by
    apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
    have hExtra : excess ≤ mean + excess := le_add_of_nonneg_left hMean
    apply (mul_le_mul_iff_left₀ hTotal).mp
    nlinarith only [balance, hExtra]
  have hTaylor := RealFiniteProbability.exp_le_quadratic_of_abs_le
    (x := scale * rate) (a := 1 / 2) (by
      simpa only [abs_of_nonneg (mul_nonneg hScale.le hRate)] using small) (by norm_num)
  have remainder : Real.exp (scale * rate) - 1 - scale * rate ≤ (scale * rate) ^ 2 := by
    norm_num at hTaylor
    linarith only [hTaylor]
  have exponent : mean * (Real.exp (scale * rate) - 1 - scale * rate) / scale - rate * excess ≤
      -(excess ^ 2) / (4 * scale * (mean + excess)) := by
    have r1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left remainder hMean) hScale.le
    have r2 : mean * (scale * rate) ^ 2 / scale = mean * scale * rate ^ 2 := by
      field_simp [hScale.ne']
    rw [r2] at r1
    have r3 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hexcess.le : mean ≤ mean + excess)
      (show 0 ≤ scale * rate ^ 2 by positivity)
    have r4 := congrArg (fun a : ℝ => a * rate) balance
    have r5 : rate * excess / 2 = excess ^ 2 / (4 * scale * (mean + excess)) := by
      dsimp only [rate]
      field_simp [hScale.ne', hTotal.ne']
      ring
    rw [neg_div, ← r5]
    nlinarith only [r1, r3, r4]
  exact (groupScore_upper_tail old regular coordinate group v active cap bounded rate excess hRate).trans
    (Real.exp_le_exp.mpr exponent)

/-- Convert an explicit Bernstein-rate certificate into the rational
inverse-power bound consumed by the local lemma. -/
theorem groupScoreExceeds_mass_le_inversePow (coordinate group : Nat) (v : V) (active : coordinate < group)
    (cap : Nat) (bounded : ∀ x, (groupNeighbors old regular coordinate group x).length ≤ cap)
    (error meanUpper : ℚ) (hError : 0 < error) (size power : Nat) (hSize : 2 ≤ size)
    (logScale : ℚ) (hExp : (size : ℝ) ≤ Real.exp (logScale : ℝ))
    (meanBound : (KempeRound.law G (D + 1)).expectation (fun bits =>
      groupScore (recolor old coordinate bits) regular (coordinate + 1) group v) ≤ meanUpper)
    (growth : ((power : ℚ) * logScale) *
      (4 * ((8 * cap + 1 : Nat) : ℚ) * remainingWeight (group - (coordinate + 1)) *
        (meanUpper + error)) ≤ error ^ (2 : Nat)) :
    let mean := (KempeRound.law G (D + 1)).expectation (fun bits =>
      groupScore (recolor old coordinate bits) regular (coordinate + 1) group v)
    (KempeRound.law G (D + 1)).mass
      (groupScoreExceeds old regular coordinate group v (mean + error)) ≤ 1 / (size : ℚ) ^ power := by
  let P := KempeRound.law G (D + 1)
  let score := fun bits => groupScore (recolor old coordinate bits) regular (coordinate + 1) group v
  let scoreR := fun bits => (score bits : ℝ)
  let ev := groupScoreExceeds old regular coordinate group v (P.expectation score + error)
  let w := (remainingWeight (group - (coordinate + 1)) : ℝ)
  let A := ((8 * cap + 1 : Nat) : ℝ) * w
  let z := (error : ℝ)
  let μ := P.toReal.expectation scoreR
  let L := (logScale : ℝ)
  change P.mass ev ≤ 1 / (size : ℚ) ^ power
  have μeq : μ = (P.expectation score : ℝ) := expectation_toReal _ _
  have hμ : μ ≤ (meanUpper : ℝ) := by rw [μeq]; exact (Rat.cast_le (K := ℝ)).mpr meanBound
  have hz : 0 < z := Rat.cast_pos.mpr hError
  have hw : 0 < w := Rat.cast_pos.mpr (remainingWeight_pos _)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hSizeReal : (2 : ℝ) ≤ (size : ℝ) := by exact_mod_cast hSize
  have hSizePos : (0 : ℝ) < (size : ℝ) := by linarith
  have hL : 0 < L := by
    by_contra! nonpos
    have h := hExp.trans (Real.exp_le_exp.mpr nonpos)
    rw [Real.exp_zero] at h
    linarith
  have nonneg : 0 ≤ μ := P.toReal.expectation_nonneg _ (fun row _ _ =>
    Rat.cast_nonneg.mpr (groupScore_nonneg _ _ _ _ _))
  have denPos : 0 < 4 * A * (μ + z) := by positivity
  have growthR : ((power : ℝ) * L) * (4 * A * ((meanUpper : ℝ) + z)) ≤ z ^ 2 := by
    have growthCast := (Rat.cast_le (K := ℝ)).mpr growth
    simpa only [A, w, L, z, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add,
      Rat.cast_pow, mul_assoc] using growthCast
  have rateBound : (power : ℝ) * L ≤ z ^ 2 / (4 * A * (μ + z)) := by
    apply (le_div_iff₀ denPos).mpr
    apply le_trans _ growthR
    have hd := mul_le_mul_of_nonneg_left (add_le_add hμ (le_refl z)) (show 0 ≤ 4 * A by positivity)
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hEvent : P.toReal.mass (fun bits => ev bits = true) ≤
      P.toReal.mass (fun bits => μ + z ≤ scoreR bits) := by
    apply P.toReal.mass_mono_of_almostSure
    intro row _ _ hit
    have greater : P.expectation score + error < score row.1 := of_decide_eq_true hit
    have greaterR := (Rat.cast_lt (K := ℝ)).mpr greater
    rw [Rat.cast_add, ← μeq] at greaterR
    exact greaterR.le
  have hBernstein := groupScore_bernstein old regular coordinate group v active cap bounded hz
  have hPower : Real.exp (-((power : ℝ) * L)) ≤ 1 / (size : ℝ) ^ power := by
    rw [Real.exp_neg, Real.exp_nat_mul, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hSizePos _)
      (pow_le_pow_left₀ hSizePos.le hExp _)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_natCast, ← mass_toReal]
  exact hEvent.trans (hBernstein.trans
    ((Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg rateBound)).trans hPower))

end
end WeakTotalColoring.CoordinateKempeMixing

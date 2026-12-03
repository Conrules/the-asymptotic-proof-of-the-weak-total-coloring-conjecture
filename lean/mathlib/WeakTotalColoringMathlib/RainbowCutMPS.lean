import WeakTotalColoringMathlib.RainbowBalancedCut

namespace WeakTotalColoring.Rainbow.CutSampling

universe u v w a
variable {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable [DecidableEq V] {old : EdgeColoring G C} {M : Matrix Row Color V}
variable {P : HeadPresentation old M} {shape : Shape Row Color}
variable {vertexBit : V → Bool} {colorBit : Color → Bool} {b : Bool}
variable {delta : ℝ} {loss cap : Nat}

private theorem inWindow_of_abs {target error : Rat} {count : Nat}
    (h : |(count : ℝ) - (target : ℝ)| ≤ (error : ℝ)) :
    Matrix.InWindow target error count := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  have a : (target : ℝ) - (error : ℝ) ≤ (count : ℝ) := by linarith
  have c : (count : ℝ) ≤ (target : ℝ) + (error : ℝ) := by linarith
  exact ⟨by exact_mod_cast a, by exact_mod_cast c⟩

theorem BalancedSide.typical_half
    (s : BalancedSide P shape vertexBit colorBit b delta loss cap) (gamma : Rat)
    (margin : 4 * delta + (loss : ℝ) ≤ (gamma : ℝ) * (P.sideSize shape vertexBit b : ℝ) / 4) :
    Matrix.Typical (P.cutShape shape vertexBit colorBit b) (P.cutMatrix vertexBit colorBit b)
      gamma (1 / 2) (P.sideSize shape vertexBit b) := by
  let N := P.sideSize shape vertexBit b
  have nonneg : 0 ≤ (gamma : ℝ) * (N : ℝ) / 4 := by
    have deltaNonneg : 0 ≤ delta := (abs_nonneg _).trans s.size
    have lossNonneg : (0 : ℝ) ≤ (loss : ℝ) := by positivity
    linarith only [margin, deltaNonneg, lossNonneg]
  have degree {count : Nat} (stat : |(count : ℝ) - (N : ℝ) / 2| ≤ 4 * delta + loss) :
      Matrix.InWindow ((1 / 2 : Rat) * (N : Rat)) (gamma * ((1 / 2 : Rat) * (N : Rat))) count := by
    apply inWindow_of_abs
    have large : |(count : ℝ) - (N : ℝ) / 2| ≤ (gamma : ℝ) * (N : ℝ) / 2 := by
      refine (stat.trans margin).trans ?_
      linarith only [nonneg]
    push_cast
    convert large using 2 <;> ring
  have codegree {count : Nat} (stat : |(count : ℝ) - (N : ℝ) / 4| ≤ 4 * delta + loss) :
      Matrix.InWindow (((1 / 2 : Rat) * (1 / 2 : Rat)) * (N : Rat))
        (gamma * (((1 / 2 : Rat) * (1 / 2 : Rat)) * (N : Rat))) count := by
    apply inWindow_of_abs
    have center : (((1 / 2 : Rat) * (1 / 2 : Rat) * (N : Rat) : Rat) : ℝ) = (N : ℝ) / 4 := by
      push_cast
      ring
    have error : ((gamma * ((1 / 2 : Rat) * (1 / 2 : Rat) * (N : Rat)) : Rat) : ℝ) =
        (gamma : ℝ) * (N : ℝ) / 4 := by
      rw [Rat.cast_mul, center]
      ring
    rw [center, error]
    exact stat.trans margin
  exact ⟨Shape.onSide_rows_length .., s.balanced, ⟨fun r => degree (s.row_degree r),
    fun c => degree (s.column_degree c),
    fun r s' different => codegree (s.row_codegree r s' different),
    fun c d different => codegree (s.column_codegree c d different)⟩⟩

theorem BalancedSide.globally_bounded
    (s : BalancedSide P shape vertexBit colorBit b delta loss cap) (p : Rat)
    (margin : (cap : ℝ) / 4 + 3 * delta ≤ (1 - (p : ℝ)) * (P.sideSize shape vertexBit b : ℝ) / 2) :
    Matrix.GloballyBounded (P.cutShape shape vertexBit colorBit b) (P.cutMatrix vertexBit colorBit b)
      ((1 - p) * (1 / 2) * (P.sideSize shape vertexBit b : Rat)) := by
  intro h
  have bound := (s.head h).trans margin
  have equivalent : (1 - (p : ℝ)) * (P.sideSize shape vertexBit b : ℝ) / 2 =
      (((1 - p) * (1 / 2) * (P.sideSize shape vertexBit b : Rat) : Rat) : ℝ) := by
    push_cast
    ring
  rw [equivalent] at bound
  exact_mod_cast bound

theorem BalancedSide.sideSize_lower
    (s : BalancedSide P shape vertexBit colorBit b delta loss cap) {Nmin : Nat}
    (size : (Nmin : ℝ) ≤ (shape.rows.length : ℝ) / 2 - delta) :
    Nmin ≤ P.sideSize shape vertexBit b := by
  have h := (abs_le.mp s.size).1
  have h' : (Nmin : ℝ) ≤ (P.sideSize shape vertexBit b : ℝ) := by linarith
  exact_mod_cast h'

abbrev matchingCount (p : Rat) (N : Nat) : Nat :=
  (((1 - p) * (1 / 2) * (N : Rat)).floor).toNat

/-- Apply the stated MPS theorem using the balanced cut bounds, while
allowing further cell deletions in any feasible partial assignment. -/
theorem BalancedSide.matchings_after_restriction
    (s : BalancedSide P shape vertexBit colorBit b delta loss cap)
    {exponent Nmin rowBudget columnBudget : Nat} (find : MatchingBoundAtExponent.{w, v, u} exponent)
    {gamma gamma' p : Rat} (typicality : UnitParameter gamma') (slack : UnitParameter p)
    (positive : 0 < Nmin)
    (sizeLower : (Nmin : ℝ) ≤ (shape.rows.length : ℝ) / 2 - delta)
    (degreeMargin : 4 * delta + (loss : ℝ) ≤ (gamma : ℝ) * (Nmin : ℝ) / 4)
    (headMargin : (cap : ℝ) / 4 + 3 * delta ≤ (1 - (p : ℝ)) * (Nmin : ℝ) / 2)
    (degreeAllowance : gamma * ((1 / 2 : Rat) * (P.sideSize shape vertexBit b : Rat)) +
       ((max rowBudget columnBudget : Nat) : Rat) ≤
        gamma' * ((1 / 2 : Rat) * (P.sideSize shape vertexBit b : Rat)))
    (codegreeAllowance : gamma * (((1 / 2 : Rat) * (1 / 2 : Rat)) * (P.sideSize shape vertexBit b : Rat)) +
       ((2 * max rowBudget columnBudget : Nat) : Rat) ≤
        gamma' * (((1 / 2 : Rat) * (1 / 2 : Rat)) * (P.sideSize shape vertexBit b : Rat)))
    (sizeCondition : (exponent : Rat) ≤ (Nmin : Rat) * gamma' ^ exponent)
    (gammaSmallP : gamma' * (exponent : Rat) ≤ p ^ exponent)
    (gammaSmallD : gamma' * (exponent : Rat) ≤ (1 / 2 : Rat) ^ exponent)
    {after : Matrix {r // P.cutRowBit vertexBit r = b} {c // colorBit c = b} {h // vertexBit h ≠ b}}
    (restricts : after.Restricts (P.cutMatrix vertexBit colorBit b))
    (deletions : Matrix.LossBound (P.cutShape shape vertexBit colorBit b) (P.cutMatrix vertexBit colorBit b)
      after rowBudget columnBudget) :
    after.HasDisjointRainbowMatchings (matchingCount p (P.sideSize shape vertexBit b)) := by
  have nGe := s.sideSize_lower sizeLower
  have nGeReal : (Nmin : ℝ) ≤ (P.sideSize shape vertexBit b : ℝ) := by exact_mod_cast nGe
  have nGeRat : (Nmin : Rat) ≤ (P.sideSize shape vertexBit b : Rat) := Rat.natCast_le_natCast.mpr nGe
  have gammaNonneg : (0 : ℝ) ≤ (gamma : ℝ) := by
    have deltaNonneg : 0 ≤ delta := (abs_nonneg _).trans s.size
    have marginNonneg : (0 : ℝ) ≤ 4 * delta + (loss : ℝ) := by positivity
    have product : (0 : ℝ) ≤ (gamma : ℝ) * (Nmin : ℝ) := by
      simpa using (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (marginNonneg.trans degreeMargin)
    exact nonneg_of_mul_nonneg_left product (by positivity)
  have pNonneg : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast slack.2)
  have enlargedDegree := degreeMargin.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left nGeReal gammaNonneg) (by norm_num : (0 : ℝ) ≤ 4))
  have enlargedHead := headMargin.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left nGeReal pNonneg) (by norm_num : (0 : ℝ) ≤ 2))
  have enlargedSize := sizeCondition.trans
    (mul_le_mul_of_nonneg_right nGeRat (pow_nonneg typicality.1.le _))
  exact many_matchings_after_restriction find typicality slack (by norm_num [UnitParameter] : UnitParameter (1 / 2))
    (positive.trans_le nGe) enlargedSize gammaSmallP gammaSmallD (s.typical_half gamma enlargedDegree)
    s.proper (s.globally_bounded p enlargedHead) restricts deletions degreeAllowance codegreeAllowance

end WeakTotalColoring.Rainbow.CutSampling

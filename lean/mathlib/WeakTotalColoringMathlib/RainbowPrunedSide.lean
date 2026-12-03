import WeakTotalColoringMathlib.RainbowBlockMatchings

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection CutSampling
open scoped Classical
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : Graph V} {old : EdgeColoring G C}
variable {data : BlockData V C} {bit : V → Bool} {exponent Q W L : Nat}
variable (cut : CutInput old data bit exponent Q W L)

/-- After exterior pruning, each actual side retains its typicality
window, properness, and head cap. -/
theorem pruned_side_profile (gamma0 : 0 ≤ cut.gamma)
    (exterior : data.Row → List V) (assigned : V → Option data.Column)
    (rowCap : ∀ r, (exterior r).length ≤ W)
    (columnCap : ∀ c, Matrix.exteriorFootprint exterior assigned data.shape c ≤ L) (b : Bool) :
    let P := data.presentation old
    let shape := P.cutShape data.shape bit cut.colorBit b
    let after := ((data.matrix old).eraseExteriorConflicts exterior assigned).onSide
      (P.cutRowBit bit) cut.colorBit bit b
    let N := P.sideSize data.shape bit b
    Matrix.Typical shape after cut.widerGamma (1/2) N ∧ after.Proper ∧
      Matrix.GloballyBounded shape after ((1-cut.p)*(1/2)*(N:Rat)) := by
  let P := data.presentation old
  let N := P.sideSize data.shape bit b
  let shape := P.cutShape data.shape bit cut.colorBit b
  let before := P.cutMatrix bit cut.colorBit b
  let after := ((data.matrix old).eraseExteriorConflicts exterior assigned).onSide
    (P.cutRowBit bit) cut.colorBit bit b
  have restricts : after.Restricts before := Matrix.onSide_restricts (Matrix.erase_restricts _ _) _ _ _ _
  have loss : Matrix.LossBound shape before after W L :=
    Matrix.sideLossBound_eraseExteriorConflicts data.shape _ exterior assigned _ _ _ _ rowCap columnCap
  have size : cut.size ≤ N := (cut.side b).sideSize_lower (by simpa only [BlockData.shape_rows] using cut.sizeLower)
  have nReal : (cut.size:ℝ) ≤ N := by exact_mod_cast size
  have margin : ((2*max W L : Nat):Rat) ≤ (cut.widerGamma-cut.gamma)*(N:Rat)/4 :=
    cut.deletionMargin.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast size) (sub_nonneg.mpr cut.gamma_le)) (by norm_num))
  have degreeAllowance : cut.gamma*((1/2:Rat)*(N:Rat))+((max W L:Nat):Rat) ≤ cut.widerGamma*((1/2:Rat)*(N:Rat)) := by
    have positive : (0:Rat) ≤ ((max W L : Nat):Rat) := by positivity
    simp only [Nat.cast_mul,Nat.cast_ofNat] at margin
    linarith only [margin,positive]
  have pairAllowance : cut.gamma*((1/2:Rat)*(1/2)*(N:Rat))+((2*max W L:Nat):Rat) ≤
      cut.widerGamma*((1/2:Rat)*(1/2)*(N:Rat)) := by linarith only [margin]
  have degreeMargin : 4*cut.deviation+(cut.loss:ℝ) ≤ (cut.gamma:ℝ)*(N:ℝ)/4 :=
    cut.degreeMargin.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left nReal (by exact_mod_cast gamma0)) (by norm_num))
  have headMargin : (cut.cap:ℝ)/4+3*cut.deviation ≤ (1-(cut.p:ℝ))*(N:ℝ)/2 :=
    cut.headMargin.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left nReal (sub_nonneg.mpr (by exact_mod_cast cut.slack.2))) (by norm_num))
  exact ⟨((cut.side b).typical_half cut.gamma degreeMargin).restricts restricts loss degreeAllowance pairAllowance,
    Matrix.proper_restricts restricts (cut.side b).proper,
    Matrix.globallyBounded_restricts shape restricts ((cut.side b).globally_bounded cut.p headMargin)⟩

end
end WeakTotalColoring.Rainbow.BlockReplay

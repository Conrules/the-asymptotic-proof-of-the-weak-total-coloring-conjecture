import WeakTotalColoringMathlib.DenseMatrixCut
import WeakTotalColoringMathlib.RainbowBlockMatchings
import WeakTotalColoringMathlib.RainbowMatchingScales

namespace WeakTotalColoring.NeutralSelection.BlockData

open Rainbow Rainbow.CutSampling Rainbow.BlockReplay
open scoped Classical
noncomputable section

universe u v

/-- The scalar size, slack, and deletion margins follow from the
neutral-stage mean and inverse-polylogarithmic error bounds. -/
theorem eventually_cut_input (A J exponent : Nat) (Apos : 1 ≤ A) (deep : exponent+1 ≤ J) :
    ∃ D₀ : Nat, ∀ D ≥ D₀,
      ∀ {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C] {G : Graph V}
      (old : EdgeColoring G C) (data : BlockData V C)
      (fixed : V → Option Bool) (loss W L Q : Nat) (mean : ℝ),
      D ≤ 4*data.rows.card →
      data.colors.card ≤ D+1 →
      data.heads.card ≤ 2*D →
      (D:ℝ)*(activationProbability D A:ℝ)/10 ≤ mean →
      (∀ x : data.Row, (data.colors.filter (fun c => ¬ data.supported old x c)).card ≤ loss) →
      (∀ c : data.Column, (data.rows.filter (fun x => ¬ data.supported old x c)).card ≤ loss) →
      (∀ z : V, (Matrix.headMultiplicity data.shape (data.matrix old) z:ℝ) ≤ (data.rows.card:ℝ)-0.9*mean) →
      (loss:ℝ) ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000 →
      (G.vertices.countP (fun x => (fixed x).isSome):ℝ) ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000 →
      ((max W L : ℕ):ℝ) ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000 →
      100*Q ≤ D →
      ∃ bit : V → Bool, (∀ x v, fixed x = some v → bit x = v) ∧
        ∃ cut : CutInput old data bit exponent Q W L,
          cut.gamma = matchingTolerance D A J ∧ cut.widerGamma = 2*matchingTolerance D A J ∧
          cut.p = matchingSlack D A ∧
          ∀ b, (D:ℝ)/10 ≤ ((data.presentation old).sideSize data.shape bit b:ℝ) ∧
            (data.presentation old).sideSize data.shape bit b ≤ D := by
  obtain ⟨d₁,_,matrixCut⟩ := eventually_matrix_cut.{u,v}
  obtain ⟨d₂,scales⟩ := eventually_matching_scales A J exponent Apos deep
  refine ⟨max d₁ d₂,?_⟩
  intro D large V C _ _ G old data fixed loss W L Q mean room colorSize headSize meanGe rowLoss colLoss headSlack
    lossSmall pinSmall exteriorSmall qSmall
  obtain ⟨Dge,sc⟩ := scales D ((le_max_right _ _).trans large)
  obtain ⟨bit,colorBit,pinned,side⟩ := matrixCut D ((le_max_left _ _).trans large) old data fixed loss mean
    colorSize headSize rowLoss colLoss headSlack
  let γ := matchingTolerance D A J
  let a := activationProbability D A
  let p := matchingSlack D A
  let δ := cutDeviation D+3*(G.vertices.countP (fun v => (fixed v).isSome):ℝ)
  let n : ℝ := data.rows.card
  let size : Nat := ⌊n/2-δ⌋₊
  let cap : Nat := ⌊n-0.9*mean⌋₊
  have g0 : (0:ℝ) ≤ (γ:ℝ) := by
    have g : 0 < γ := pow_pos (activationProbability_range D A).1 _
    exact_mod_cast g.le
  have a1 : (a:ℝ) ≤ 1 := by exact_mod_cast (activationProbability_range D A).2
  have gLe : (γ:ℝ) ≤ (a:ℝ) := by exact_mod_cast sc.toleranceSmall
  have p0 : (0:ℝ) ≤ (p:ℝ) := by exact_mod_cast sc.slack.1.le
  have pEq : (p:ℝ) = (a:ℝ)/1000 := matchingSlack_real D A
  have pHalf : (p:ℝ) ≤ 1/2 := by rw [pEq]; linarith only [a1]
  have dPos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have dLarge : (1000:ℝ) ≤ D := by exact_mod_cast Dge
  have nLow : (D:ℝ) ≤ 4*n := by dsimp only [n]; exact_mod_cast room
  have nHigh : n ≤ 2*(D:ℝ) := by
    have h : data.rows.card ≤ 2*D := by rw [← data.balanced]; omega
    dsimp only [n]
    exact_mod_cast h
  have delta0 : 0 ≤ δ := by
    exact add_nonneg (cutDeviation_positive D).le (by positivity)
  have deltaGate : δ ≤ 4*(γ:ℝ)*(D:ℝ)/1000 := by
    have dev : cutDeviation D ≤ (γ:ℝ)*(D:ℝ)/1000 := sc.cutError
    dsimp only [δ]
    linarith only [dev,pinSmall]
  have deltaActivation : δ ≤ 4*(a:ℝ)*(D:ℝ)/1000 := deltaGate.trans (by gcongr)
  have deltaSmall : δ ≤ 4*(D:ℝ)/1000 := deltaActivation.trans (by
    have h := mul_le_mul_of_nonneg_right a1 dPos.le
    linarith only [h])
  have close : n/2-δ < (size:ℝ)+1 := Nat.lt_floor_add_one _
  have sizeLarge : (D:ℝ)/10 ≤ (size:ℝ) := by linarith only [nLow,deltaSmall,close,dLarge]
  have sizePosReal : 0 < (size:ℝ) := (by positivity : 0 < (D:ℝ)/10).trans_le sizeLarge
  have sizePos : 0 < size := by exact_mod_cast sizePosReal
  have sizeUpper : (size:ℝ) ≤ n/2-δ := Nat.floor_le (by
    linarith only [nLow,deltaSmall,dPos])
  have loose : (size:ℝ) ≤ n/2 := by linarith only [sizeUpper,delta0]
  have capUpper : (cap:ℝ) ≤ n-0.9*mean := by
    have sizeBound : 0 < data.rows.card := by omega
    obtain ⟨x,_⟩ := Finset.card_pos.mp sizeBound
    exact Nat.floor_le ((Nat.cast_nonneg _).trans (headSlack x))
  have deg : 4*δ+(loss:ℝ) ≤ (γ:ℝ)*(size:ℝ)/4 := by
    have h := mul_le_mul_of_nonneg_left sizeLarge g0
    have nonneg := mul_nonneg g0 dPos.le
    nlinarith only [h,nonneg,deltaGate,lossSmall]
  have head : (cap:ℝ)/4+3*δ ≤ (1-(p:ℝ))*(size:ℝ)/2 := by
    have hP := mul_le_mul_of_nonneg_left loose p0
    have upperP := mul_le_mul_of_nonneg_left nHigh p0
    have slackLoss : (p:ℝ)*(size:ℝ) ≤ (a:ℝ)*(D:ℝ)/1000 := by
      rw [pEq] at hP upperP ⊢
      linarith only [hP,upperP]
    have enough : (500:ℝ) ≤ (D:ℝ)*(a:ℝ) := sc.activated
    change (D:ℝ)*(a:ℝ)/10 ≤ mean at meanGe
    nlinarith only [capUpper,close,deltaActivation,meanGe,slackLoss,enough]
  have marg : ((2*max W L : Nat):Rat) ≤ ((2*γ)-γ)*(size:Rat)/4 := by
    have h := mul_le_mul_of_nonneg_left sizeLarge g0
    have small : ((max W L : Nat):ℝ) ≤ (γ:ℝ)*(D:ℝ)/1000 := exteriorSmall
    have nonneg := mul_nonneg g0 dPos.le
    have bound : 2*((max W L : Nat):ℝ) ≤ (γ:ℝ)*(size:ℝ)/4 := by
      nlinarith only [h,small,nonneg]
    have cast : ((((2*max W L : Nat):Rat):ℝ)) ≤ ((((2*γ)-γ)*(size:Rat)/4 : Rat):ℝ) := by
      push_cast
      push_cast at bound
      convert bound using 1 <;> ring
    exact_mod_cast cast
  have largeEnough : (exponent:Rat) ≤ (size:Rat)*(2*γ)^exponent := by
    have h : (10:ℝ)*(exponent:ℝ) ≤ (D:ℝ)*((2*γ:Rat):ℝ)^exponent := sc.size
    have γ0 : (0:ℝ) ≤ ((2*γ:Rat):ℝ) := by
      rw [Rat.cast_mul,Rat.cast_ofNat]
      exact mul_nonneg (by norm_num) g0
    have scaled := mul_le_mul_of_nonneg_right sizeLarge (pow_nonneg γ0 exponent)
    have bound : (exponent:ℝ) ≤ (size:ℝ)*((2*γ:Rat):ℝ)^exponent := by
      linarith only [h,scaled]
    exact_mod_cast bound
  have available : Q ≤ matchingCount p size := by
    apply le_matchingCount
    have q : 100*(Q:ℝ) ≤ D := by exact_mod_cast qSmall
    have enough : (Q:ℝ) ≤ (1-(p:ℝ))*(1/2)*(size:ℝ) := by
      have pMargin := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-(p:ℝ) by linarith) sizePosReal.le
      linarith only [pMargin,q,sizeLarge,dPos]
    have realVersion : (((1-p)*(1/2)*(size:Rat):Rat):ℝ) = (1-(p:ℝ))*(1/2)*(size:ℝ) := by
      push_cast
      ring
    rw [← realVersion] at enough
    exact_mod_cast enough
  have widen : γ ≤ 2*γ := by
    have nonneg : (0:Rat) ≤ γ := by exact_mod_cast g0
    linarith only [nonneg]
  let cut : CutInput old data bit exponent Q W L := {
    colorBit := colorBit
    deviation := δ
    loss := loss
    cap := cap
    side := side
    size := size
    gamma := γ
    widerGamma := 2*γ
    p := p
    gammaPositive := sc.tolerance
    slack := sc.slack
    gamma_le := widen
    sizePositive := sizePos
    sizeLower := sizeUpper
    degreeMargin := deg
    headMargin := head
    deletionMargin := marg
    sizeCondition := largeEnough
    inputSmallP := sc.parameterP
    inputSmallD := sc.parameterD
    enough := available }
  refine ⟨bit,pinned,cut,rfl,rfl,rfl,fun b => ⟨?_,?_⟩⟩
  · have lower : size ≤ (data.presentation old).sideSize data.shape bit b :=
      (side b).sideSize_lower (by simpa only [shape_rows] using sizeUpper)
    exact sizeLarge.trans (by exact_mod_cast lower)
  · have c : (data.rows.card:ℝ) ≤ (D:ℝ)+1 := by
      rw [← data.balanced]
      exact_mod_cast colorSize
    have sideUpper := (abs_le.mp (side b).size).2
    rw [shape_rows] at sideUpper
    have realBound : ((data.presentation old).sideSize data.shape bit b:ℝ) ≤ D := by
      change _ - n/2 ≤ δ at sideUpper
      linarith only [sideUpper,c,deltaSmall,dLarge]
    exact_mod_cast realBound

end
end WeakTotalColoring.NeutralSelection.BlockData

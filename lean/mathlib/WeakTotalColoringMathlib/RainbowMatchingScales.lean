import WeakTotalColoringMathlib.NeutralActivation
import WeakTotalColoringMathlib.RainbowCutScales
import WeakTotalColoring.RainbowTypicality

namespace WeakTotalColoring.Rainbow.CutSampling

open NeutralSelection
noncomputable section

def matchingTolerance (D A J : Nat) : Rat := (activationProbability D A)^J

def matchingSlack (D A : Nat) : Rat := activationProbability D A/1000

theorem matchingTolerance_real (D A J : Nat) :
    (matchingTolerance D A J:ℝ) = 1/((logScale D : Nat):ℝ)^(A*J) := by
  unfold matchingTolerance
  rw [Rat.cast_pow, activationProbability_real, div_pow, one_pow, ← pow_mul]

theorem matchingSlack_real (D A : Nat) :
    (matchingSlack D A:ℝ) = (activationProbability D A:ℝ)/1000 := by
  unfold matchingSlack
  push_cast
  rfl

structure MatchingScales (D A J exponent : Nat) : Prop where
  tolerance : UnitParameter (2*matchingTolerance D A J)
  slack : UnitParameter (matchingSlack D A)
  slackSmall : matchingSlack D A ≤ 1/2
  toleranceSmall : matchingTolerance D A J ≤ activationProbability D A
  parameterP : (2*matchingTolerance D A J)*(exponent:Rat) ≤ (matchingSlack D A)^exponent
  parameterD : (2*matchingTolerance D A J)*(exponent:Rat) ≤ (1/2:Rat)^exponent
  size : 10*(exponent:ℝ) ≤ (D:ℝ)*((2*matchingTolerance D A J : Rat):ℝ)^exponent
  activated : 500 ≤ (D:ℝ)*(activationProbability D A:ℝ)
  cutError : cutDeviation D ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000

/-- Inverse powers of the binary logarithm meet the quantitative
rainbow matching parameters at a single sufficiently large degree. -/
theorem eventually_matching_scales (A J exponent : Nat) (Apos : 1 ≤ A)
    (deep : exponent+1 ≤ J) :
    ∃ D₀ : Nat, ∀ D ≥ D₀, 1000 ≤ D ∧ MatchingScales D A J exponent := by
  obtain ⟨degreeSize,_,largeSize⟩ :=
    eventually_log2_succ_pow_le_degree (10*(exponent:ℝ)) (by positivity) (A*J*exponent)
  obtain ⟨degreeActivation,_,largeActivation⟩ := eventually_log2_succ_pow_le_degree 500 (by norm_num) A
  obtain ⟨degreeCut,_,largeCut⟩ := eventually_cutDeviation_small 1000 (by norm_num) (A*J)
  let T := max 2 (2*exponent*1000^exponent)
  let first := max 1000 (2^T)
  let threshold := max first (max degreeSize (max degreeActivation degreeCut))
  refine ⟨threshold,?_⟩
  intro D high
  have small : first ≤ D := (le_max_left _ _).trans high
  have minimum : 1000 ≤ D := (le_max_left _ _).trans small
  have bigger : 2^T ≤ D := (le_max_right _ _).trans small
  have rest : max degreeSize (max degreeActivation degreeCut) ≤ D := (le_max_right _ _).trans high
  have latter : max degreeActivation degreeCut ≤ D := (le_max_right _ _).trans rest
  let a := activationProbability D A
  let g := matchingTolerance D A J
  let p := matchingSlack D A
  have aPos : 0 < a := (activationProbability_range D A).1
  have a1 : a ≤ 1 := (activationProbability_range D A).2
  have gPos : 0 < g := pow_pos aPos J
  have pale : g ≤ a := by
    change a^J ≤ a
    simpa only [pow_one] using (pow_le_pow_of_le_one aPos.le a1 (show 1 ≤ J by omega))
  have pPos : 0 < p := div_pos aPos (by norm_num)
  have pHalf : p ≤ 1/2 := by
    change a/1000 ≤ 1/2
    linarith only [a1]
  have logNat : T ≤ logScale D :=
    ((Nat.le_log2 (by omega : D ≠ 0)).mpr bigger).trans (Nat.le_succ _)
  have logQ : (1:Rat) ≤ (logScale D : Nat) := by exact_mod_cast (show 1 ≤ logScale D by unfold logScale; omega)
  have logAtLeast : (T:Rat) ≤ ((logScale D : Nat):Rat)^A := by
    refine (show (T:Rat) ≤ (logScale D : Nat) from by exact_mod_cast logNat).trans ?_
    simpa only [pow_one] using (pow_le_pow_right₀ logQ Apos)
  have tiny : (T:Rat)*a ≤ 1 := by
    change (T:Rat)*(1/((logScale D : Nat):Rat)^A) ≤ 1
    rw [mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using logAtLeast)
  have aHalf : 2*a ≤ 1 := by
    have h : (2:Rat) ≤ (T:Rat) := by exact_mod_cast (le_max_left 2 (2*exponent*1000^exponent))
    exact (mul_le_mul_of_nonneg_right h aPos.le).trans tiny
  have scaleP : (2*g)*(exponent:Rat) ≤ p^exponent := by
    have gSmall : g ≤ a^(exponent+1) := pow_le_pow_of_le_one aPos.le a1 deep
    have coefficient : (2*(exponent:Rat)*a) ≤ 1/(1000:Rat)^exponent := by
      have h : (((2*exponent*1000^exponent):Nat):Rat) ≤ (T:Rat) := by exact_mod_cast (le_max_right 2 _)
      have product := (mul_le_mul_of_nonneg_right h aPos.le).trans tiny
      apply (le_div_iff₀ (by positivity)).mpr
      push_cast at product
      convert product using 1 <;> ring
    calc
      _ ≤ (2*a^(exponent+1))*(exponent:Rat) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left gSmall (by norm_num)) (by positivity)
      _ = a^exponent*(2*(exponent:Rat)*a) := by rw [pow_succ]; ring
      _ ≤ a^exponent*(1/(1000:Rat)^exponent) := mul_le_mul_of_nonneg_left coefficient (by positivity)
      _ = p^exponent := by change _ = (a/1000)^exponent; rw [div_pow,mul_one_div]
  let ell : ℝ := logScale D
  have ell0 : 0 < ell := by dsimp [ell]; positivity
  have aReal : (a:ℝ) = 1/ell^A := activationProbability_real D A
  have gReal : (g:ℝ) = 1/ell^(A*J) := matchingTolerance_real D A J
  have powerGate : 10*(exponent:ℝ)*ell^(A*J*exponent) ≤ (D:ℝ) := by
    simpa only [ell,logScale,Nat.cast_add,Nat.cast_one] using largeSize D ((le_max_left _ _).trans rest)
  have activationGate : 500*ell^A ≤ (D:ℝ) := by
    simpa only [ell,logScale,Nat.cast_add,Nat.cast_one] using largeActivation D ((le_max_left _ _).trans latter)
  have devGate : 1000*ell^(A*J)*cutDeviation D ≤ (D:ℝ) := by
    simpa only [ell,logScale,Nat.cast_add,Nat.cast_one] using largeCut D ((le_max_right _ _).trans latter)
  have size : 10*(exponent:ℝ) ≤ (D:ℝ)*((2*g:Rat):ℝ)^exponent := by
    calc
      _ ≤ (D:ℝ)*(g:ℝ)^exponent := by
        rw [gReal,div_pow,one_pow,← pow_mul,mul_one_div]
        exact (le_div_iff₀ (by positivity)).mpr powerGate
      _ ≤ _ := by
        have cast : (g:ℝ) ≤ ((2*g:Rat):ℝ) := by exact_mod_cast (show g ≤ 2*g by linarith only [gPos])
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast gPos.le) cast _) (by positivity)
  have activation : 500 ≤ (D:ℝ)*(a:ℝ) := by
    rw [aReal,mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr activationGate
  have deviation : cutDeviation D ≤ (g:ℝ)*(D:ℝ)/1000 := by
    rw [gReal]
    have h : (1/ell^(A*J))*(D:ℝ)/1000 = (D:ℝ)/(1000*ell^(A*J)) := by field_simp
    rw [h]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [devGate])
  exact ⟨minimum,⟨⟨by positivity,(mul_le_mul_of_nonneg_left pale (by norm_num)).trans aHalf⟩,
    ⟨pPos,pHalf.trans (by norm_num)⟩,pHalf,pale,scaleP,
    scaleP.trans (pow_le_pow_left₀ pPos.le pHalf _),size,activation,deviation⟩⟩

end
end WeakTotalColoring.Rainbow.CutSampling

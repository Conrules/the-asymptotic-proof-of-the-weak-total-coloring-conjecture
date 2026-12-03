import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.RationalRealProbability
import WeakTotalColoring.Options

namespace WeakTotalColoring.FiniteProbability

universe u
noncomputable section
open scoped Classical BigOperators

theorem mass_toReal_independentTrials {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i))
    (event : ((i : Fin n) → domain i) → Prop) :
    (independentTrials trial).toReal.mass event =
      (RealFiniteProbability.independentTrials (fun i => (trial i).toReal)).mass event :=
  expectation_toReal_independentTrials trial _

/-- Reading one indicator per independent trial produces exactly a
Bernoulli product law. This permits non-Boolean and dependent types of
the individual trials. -/
theorem mass_of_independentTrials_indicators {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i))
    (bit : (i : Fin n) → domain i → Bool) (event : (Fin n → Bool) → Prop) :
    let p := fun i => ((trial i).mass (bit i) : ℝ)
    (independentTrials trial).toReal.mass (fun x => event (fun i => bit i (x i))) =
      (RealFiniteProbability.bernoulliTrials p
        (fun i => by dsimp only [p]; exact_mod_cast (trial i).mass_nonneg (bit i))
        (fun i => by dsimp only [p]; exact_mod_cast (trial i).mass_le_one (bit i))).mass event := by
  let p := fun i => ((trial i).mass (bit i) : ℝ)
  let P := (independentTrials trial).toReal.map (fun x i => bit i (x i))
  let nn (i : Fin n) : 0 ≤ p i := by dsimp [p]; exact_mod_cast (trial i).mass_nonneg (bit i)
  let le1 (i : Fin n) : p i ≤ 1 := by dsimp [p]; exact_mod_cast (trial i).mass_le_one (bit i)
  let B := RealFiniteProbability.bernoulliTrials p nn le1
  have mapEq (e : (Fin n → Bool) → Prop) : P.mass e =
      (independentTrials trial).toReal.mass (fun x => e (fun i => bit i (x i))) := by
    unfold P RealFiniteProbability.mass
    rw [RealFiniteProbability.expectation_map]
  have one (i : Fin n) (b : Bool) :
      (trial i).toReal.mass (fun value => bit i value = b) =
        (RealFiniteProbability.bernoulli (p i) (nn i) (le1 i)).mass (fun v => v = b) := by
    cases b with
    | false =>
      rw [show (fun value => bit i value = false) = fun value => (!(bit i value)) = true by
        funext value
        cases bit i value <;> simp]
      rw [mass_toReal, mass_not]
      push_cast
      simp [p, RealFiniteProbability.bernoulli, RealFiniteProbability.mass,
        RealFiniteProbability.expectation, RealFiniteProbability.weightedSum]
    | true =>
      rw [mass_toReal]
      simp [p, RealFiniteProbability.bernoulli, RealFiniteProbability.mass,
        RealFiniteProbability.expectation, RealFiniteProbability.weightedSum]
  change _ = B.mass event
  rw [← mapEq]
  apply RealFiniteProbability.mass_eq_of_point_masses
  intro bits
  have leftEq : (fun x : (i : Fin n) → domain i => (fun i => bit i (x i)) = bits) =
      (fun x => ∀ i, bit i (x i) = bits i) := by
    funext x
    exact propext ⟨fun eq i => congrFun eq i, funext⟩
  have rightEq : (fun y : Fin n → Bool => y = bits) = fun y => ∀ i, y i = bits i := by
    funext y
    exact propext ⟨fun eq i => congrFun eq i, funext⟩
  rw [mapEq, leftEq, mass_toReal_independentTrials,
    RealFiniteProbability.mass_all_coordinates (fun i => (trial i).toReal) (fun i a => bit i a = bits i)]
  unfold B RealFiniteProbability.bernoulliTrials
  rw [rightEq, RealFiniteProbability.mass_all_coordinates
      (fun i => RealFiniteProbability.bernoulli (p i) (nn i) (le1 i)) (fun i b => b = bits i)]
  exact Finset.prod_congr rfl (fun i _ => one i (bits i))

private theorem exponential_quadratic_upper {a : ℝ} (a0 : 0 ≤ a) :
    Real.exp (-a) ≤ 1-a+a^2 := by
  calc
    _ = 1/Real.exp a := by rw [Real.exp_neg, one_div]
    _ ≤ 1/(1+a) := by apply div_le_div_of_nonneg_left zero_le_one (by positivity); linarith [Real.add_one_le_exp a]
    _ ≤ _ := by
      apply (div_le_iff₀ (show 0 < 1+a by positivity)).mpr
      nlinarith only [pow_nonneg a0 3]

theorem independent_indicator_count_lower_tail {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i))
    (bit : (i : Fin n) → domain i → Bool) (sites : Finset (Fin n)) {D τ : ℝ} (τ0 : 0 ≤ τ)
    (meanLe : (∑ i ∈ sites, ((trial i).mass (bit i) : ℝ)) ≤ D) :
    (independentTrials trial).toReal.mass (fun ω => RealFiniteProbability.sampledCount sites (fun i => bit i (ω i)) ≤
      (∑ i ∈ sites, ((trial i).mass (bit i) : ℝ))-τ*D) ≤ Real.exp (-(τ^2*D/4)) := by
  let p := fun i => ((trial i).mass (bit i) : ℝ)
  let mean := ∑ i ∈ sites, p i
  have nn (i : Fin n) : 0 ≤ p i := by dsimp [p]; exact_mod_cast (trial i).mass_nonneg (bit i)
  have le1 (i : Fin n) : p i ≤ 1 := by dsimp [p]; exact_mod_cast (trial i).mass_le_one (bit i)
  have hMean : 0 ≤ mean := Finset.sum_nonneg (fun i _ => nn i)
  let a := τ/2
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have hq : Real.exp (-a) ≤ 1-a+a^2 := exponential_quadratic_upper a0
  have rate0 : -a ≤ 0 := by linarith
  have avg : mean ≤ D := meanLe
  rw [mass_of_independentTrials_indicators trial bit (fun bits => RealFiniteProbability.sampledCount sites bits ≤ mean-τ*D)]
  refine (RealFiniteProbability.sampledCount_lower_tail p nn le1 sites (-a) (mean-τ*D) rate0).trans ?_
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ mean*(a^2) - a*τ*D := by
      have product := mul_le_mul_of_nonneg_left hq hMean
      nlinarith only [product]
    _ ≤ D*(a^2)-a*τ*D := sub_le_sub_right (mul_le_mul_of_nonneg_right avg (sq_nonneg _)) _
    _ = _ := by dsimp [a]; ring

end
end WeakTotalColoring.FiniteProbability

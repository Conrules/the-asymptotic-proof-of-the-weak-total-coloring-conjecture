import Mathlib.Algebra.BigOperators.Fin
import WeakTotalColoringMathlib.ExponentialFreedman
import WeakTotalColoringMathlib.FiniteRanges
import WeakTotalColoringMathlib.RationalRealProbability
import WeakTotalColoringMathlib.TalagrandProduct

namespace WeakTotalColoring

noncomputable section
open scoped BigOperators Classical

namespace RealFiniteProbability

private theorem bernoulli_mean_exp_le (P : RealFiniteProbability Bool) (p c K lam : ℝ)
    (hp : 0 ≤ p) (hMax : c ≤ K) (hLam : 0 ≤ lam) (hSmall : lam * K < 1)
    (hLaw : ∀ g : Bool → ℝ, P.expectation g = p * g true + (1 - p) * g false)
    (Y : Bool → ℝ) (hSpan : ∀ a b, Y a ≤ Y b + c) :
    P.expectation (fun a => Real.exp (lam * (Y a - P.expectation Y))) ≤
      Real.exp (lam ^ 2 / (2 * (1 - lam * K)) * (p * c ^ 2)) := by
  let W (a : Bool) := Y a - P.expectation Y
  have hZero : P.expectation W = 0 := by rw [show W = _ from rfl, expectation_sub_const, sub_self]
  have hBound : P.AlmostSure (fun a => |W a| ≤ K) :=
    fun row _ _ => (P.centered_abs_le_of_span Y c hSpan row.1).trans hMax
  have hVar : P.expectation (fun a => W a ^ 2) ≤ p * c ^ 2 := by
    have hD : |Y true - Y false| ≤ c := abs_le.mpr
      ⟨by linarith only [hSpan false true], by linarith only [hSpan true false]⟩
    have hSq : (Y true - Y false) ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (hD.trans (le_abs_self c))
    calc
      _ ≤ P.expectation (fun a => (Y a - Y false) ^ 2) := P.variance_le_shifted_sq Y (Y false)
      _ ≤ _ := by
        rw [hLaw]
        simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left hSq hp
  have hC : 0 ≤ lam ^ 2 / (2 * (1 - lam * K)) := div_nonneg (sq_nonneg lam)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hSmall.le))
  exact (P.expectation_exp_le_of_centered W K lam hLam hSmall hBound hZero).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVar hC))

/-- Centered exponential moment for a finite product of independent Bernoulli coordinates. -/
theorem bernoulli_bounded_differences_mgf {n : ℕ} (draws : Fin n → RealFiniteProbability Bool)
    (p c : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hLaw : ∀ i (g : Bool → ℝ), (draws i).expectation g = p i * g true + (1 - p i) * g false)
    (f : (Fin n → Bool) → ℝ)
    (hOsc : ∀ i (x y : Fin n → Bool), (∀ j ≠ i, x j = y j) → f x ≤ f y + c i)
    (K lam : ℝ) (hMax : ∀ i, c i ≤ K) (hLam : 0 ≤ lam) (hSmall : lam * K < 1) :
    let P := independentTrials draws
    P.expectation (fun x => Real.exp (lam * (f x - P.expectation f))) ≤
      Real.exp (lam ^ 2 / (2 * (1 - lam * K)) * ∑ i, p i * c i ^ 2) := by
  let coeff := lam ^ 2 / (2 * (1 - lam * K))
  induction n with
  | zero => simp [independentTrials]
  | succ n ih =>
    let tailLaw := independentTrials (fun i : Fin n => draws i.succ)
    let headLaw := draws 0
    let rest (a : Bool) (x : Fin n → Bool) := f (Fin.cases a x)
    let after (a : Bool) := tailLaw.expectation (rest a)
    let μ := headLaw.expectation after
    let tailVariance := ∑ i : Fin n, p i.succ * c i.succ ^ 2
    have hMean : (independentTrials draws).expectation f = μ := expectation_independentTrials_succ draws f
    have hTail (a : Bool) :
        tailLaw.expectation (fun x => Real.exp (lam * (rest a x - after a))) ≤ Real.exp (coeff * tailVariance) := by
      have hTailOsc (i : Fin n) (x y : Fin n → Bool) (h : ∀ j ≠ i, x j = y j) :
          rest a x ≤ rest a y + c i.succ := by
        apply hOsc i.succ
        intro j
        refine Fin.cases (fun _ => by simp) (fun k hk => ?_) j
        simp only [Fin.cases_succ]
        exact h k (fun he => hk (congrArg Fin.succ he))
      exact ih (fun i => draws i.succ) (fun i => p i.succ) (fun i => c i.succ) (fun i => hp i.succ)
        (fun i => hLaw i.succ) (rest a) hTailOsc (fun i => hMax i.succ)
    have hHeadSpan (a b : Bool) : after a ≤ after b + c 0 := by
      have hPoint (x : Fin n → Bool) : rest a x ≤ rest b x + c 0 := by
        apply hOsc 0
        intro j
        refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => by simp) j
      have h := tailLaw.expectation_mono_of_almostSure
        (f := rest a) (g := fun x => rest b x + c 0) (fun row _ _ => hPoint row.1)
      rw [expectation_add, expectation_const] at h
      exact h
    have hHead : headLaw.expectation (fun a => Real.exp (lam * (after a - μ))) ≤
        Real.exp (coeff * (p 0 * c 0 ^ 2)) :=
      bernoulli_mean_exp_le headLaw (p 0) (c 0) K lam (hp 0) (hMax 0) hLam hSmall
        (hLaw 0) after hHeadSpan
    dsimp only
    rw [hMean, expectation_independentTrials_succ]
    change headLaw.expectation (fun a => tailLaw.expectation (fun x => Real.exp (lam * (rest a x - μ)))) ≤ _
    have hSplit (a : Bool) : tailLaw.expectation (fun x => Real.exp (lam * (rest a x - μ))) =
        Real.exp (lam * (after a - μ)) * tailLaw.expectation (fun x => Real.exp (lam * (rest a x - after a))) := by
      rw [← expectation_mul]
      apply congrArg tailLaw.expectation
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ headLaw.expectation (fun a => Real.exp (coeff * tailVariance) * Real.exp (lam * (after a - μ))) := by
        apply headLaw.expectation_mono_of_almostSure
        intro row _ _
        rw [hSplit, mul_comm (Real.exp (coeff * tailVariance))]
        exact mul_le_mul_of_nonneg_left (hTail row.1) (Real.exp_nonneg _)
      _ = Real.exp (coeff * tailVariance) * headLaw.expectation (fun a => Real.exp (lam * (after a - μ))) :=
        headLaw.expectation_mul _ _
      _ ≤ Real.exp (coeff * tailVariance) * Real.exp (coeff * (p 0 * c 0 ^ 2)) :=
        mul_le_mul_of_nonneg_left hHead (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        dsimp only [coeff, tailVariance]
        ring

/-- One-sided Bernstein bound for an observable of independent Bernoulli inputs.
The variance budget can be any upper bound on the sum of success probability times squared oscillation. -/
theorem bernoulli_bounded_differences_tail {n : ℕ} (draws : Fin n → RealFiniteProbability Bool)
    (p c : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hLaw : ∀ i (g : Bool → ℝ), (draws i).expectation g = p i * g true + (1 - p i) * g false)
    (f : (Fin n → Bool) → ℝ)
    (hOsc : ∀ i (x y : Fin n → Bool), (∀ j ≠ i, x j = y j) → f x ≤ f y + c i)
    (K V z : ℝ) (hK : 0 < K) (hMax : ∀ i, c i ≤ K)
    (hV : 0 < V) (hVariance : ∑ i, p i * c i ^ 2 ≤ V) (hz : 0 < z) :
    let P := independentTrials draws
    P.mass (fun x => z ≤ f x - P.expectation f) ≤ Real.exp (-(z ^ 2) / (2 * (V + K * z))) := by
  let P := independentTrials draws
  let μ := P.expectation f
  obtain ⟨lam, hLam, hSmall, hRate⟩ := exists_freedman_parameter hK hV hz
  let coeff := lam ^ 2 / (2 * (1 - lam * K))
  have hCoeff : 0 ≤ coeff := div_nonneg (sq_nonneg lam) (by linarith)
  let test (x : Fin n → Bool) := Real.exp (lam * (f x - μ))
  let cutoff := Real.exp (lam * z)
  have hCut : 0 < cutoff := Real.exp_pos _
  have hMGF : P.expectation test ≤ Real.exp (coeff * V) :=
    (bernoulli_bounded_differences_mgf draws p c hp hLaw f hOsc K lam hMax hLam hSmall).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVariance hCoeff))
  have hMass := P.mass_le_expectation_div (fun x => z ≤ f x - μ) test cutoff hCut
    (fun _ _ _ => Real.exp_nonneg _) (fun _ _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hLam))
  calc
    _ ≤ P.expectation test / cutoff := hMass
    _ ≤ Real.exp (coeff * V) / cutoff := div_le_div_of_nonneg_right hMGF hCut.le
    _ = _ := by rw [← Real.exp_sub, hRate]

theorem finite_bernoulli_bernstein {n : ℕ} (p c : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (f : (Fin n → Bool) → ℝ)
    (hOsc : ∀ i (x y : Fin n → Bool), (∀ j ≠ i, x j = y j) → f x ≤ f y + c i)
    (K V z : ℝ) (hK : 0 < K) (hMax : ∀ i, c i ≤ K)
    (hV : 0 < V) (hVariance : ∑ i, p i * c i ^ 2 ≤ V) (hz : 0 < z) :
    let P := independentTrials (fun i => bernoulli (p i) (hp i) (hp₁ i))
    P.mass (fun x => z ≤ f x - P.expectation f) ≤ Real.exp (-(z ^ 2) / (2 * (V + K * z))) :=
  bernoulli_bounded_differences_tail (fun i => bernoulli (p i) (hp i) (hp₁ i)) p c hp
    (fun _ _ => by simp [expectation, bernoulli, weightedSum, add_comm]) f hOsc K V z hK hMax hV hVariance hz

end RealFiniteProbability

namespace FiniteProbability

private theorem expectation_toReal_independentTrials_eq {n : ℕ} {domain : Fin n → Type}
    (draws : (i : Fin n) → FiniteProbability (domain i)) (f : ((i : Fin n) → domain i) → ℝ) :
    (independentTrials draws).toReal.expectation f =
      (RealFiniteProbability.independentTrials (fun i => (draws i).toReal)).expectation f := by
  induction n with
  | zero => simp [independentTrials, RealFiniteProbability.independentTrials]
  | succ n ih =>
    rw [expectation_toReal_independentTrials_succ, RealFiniteProbability.expectation_independentTrials_succ]
    apply congrArg (draws 0).toReal.expectation
    funext head
    exact ih (fun i => draws i.succ) (fun tail => f (Fin.cases head tail))

/-- Bernstein for random signs drawn using the Std rational finite product. -/
theorem finite_bernoulli_bernstein {n : ℕ} (p : Fin n → Rat) (c : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (f : (Fin n → Bool) → ℝ)
    (hOsc : ∀ i (x y : Fin n → Bool), (∀ j ≠ i, x j = y j) → f x ≤ f y + c i)
    (K V z : ℝ) (hK : 0 < K) (hMax : ∀ i, c i ≤ K)
    (hV : 0 < V) (hVariance : ∑ i, (p i : ℝ) * c i ^ 2 ≤ V) (hz : 0 < z) :
    let P := (independentTrials (fun i => bernoulli (p i) (hp i) (hp₁ i))).toReal
    P.mass (fun x => z ≤ f x - P.expectation f) ≤ Real.exp (-(z ^ 2) / (2 * (V + K * z))) := by
  let draws (i : Fin n) := bernoulli (p i) (hp i) (hp₁ i)
  have hE := expectation_toReal_independentTrials_eq draws f
  have h := RealFiniteProbability.bernoulli_bounded_differences_tail
    (fun i => (draws i).toReal) (fun i => (p i : ℝ)) c (fun i => by exact_mod_cast hp i)
    (fun i => expectation_toReal_bernoulli (p i) (hp i) (hp₁ i)) f hOsc K V z hK hMax hV hVariance hz
  dsimp only at h ⊢
  rw [hE]
  unfold RealFiniteProbability.mass at h ⊢
  rw [expectation_toReal_independentTrials_eq]
  exact h

end FiniteProbability

end
end WeakTotalColoring

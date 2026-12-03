import Mathlib.Algebra.BigOperators.Fin
import WeakTotalColoringMathlib.TalagrandProduct

namespace WeakTotalColoring.RealFiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u

/-- Independence factors the expectation of a product of coordinate functions. -/
theorem expectation_product_independentTrials {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (f : (i : Fin n) → domain i → ℝ) :
    (independentTrials trials).expectation (fun x => ∏ i, f i (x i)) =
      ∏ i, (trials i).expectation (f i) := by
  induction n with
  | zero =>
    change (point (fun i : Fin 0 => Fin.elim0 i)).expectation (fun x => ∏ i, f i (x i)) = _
    simp
  | succ n ih =>
    rw [expectation_independentTrials_succ, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ, expectation_mul, ih]
    rw [show (fun head => f 0 head * ∏ i : Fin n, (trials i.succ).expectation (f i.succ)) =
        (fun head => (∏ i : Fin n, (trials i.succ).expectation (f i.succ)) * f 0 head) by
      funext head; apply mul_comm, expectation_mul, mul_comm]

theorem mass_all_coordinates {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (event : (i : Fin n) → domain i → Prop) :
    (independentTrials trials).mass (fun x => ∀ i, event i (x i)) =
      ∏ i, (trials i).mass (event i) := by
  let f := fun i value => if event i value then (1 : ℝ) else 0
  have eq : (fun x : (i : Fin n) → domain i => @ite ℝ (∀ i, event i (x i))
      (Classical.propDecidable _) 1 0) = fun x => ∏ i, f i (x i) := by
    funext x
    by_cases all : ∀ i, event i (x i)
    · simp [f, all]
    · obtain ⟨i, no⟩ := not_forall.mp all
      rw [if_neg all, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, no])]
  unfold mass
  rw [eq, expectation_product_independentTrials]

/-- Finite laws with the same masses on individual values give the same
mass to every event, even if their weighted support lists differ. -/
theorem mass_eq_of_point_masses {Ω : Type u} [Fintype Ω] (P Q : RealFiniteProbability Ω)
    (same : ∀ x, P.mass (fun y => y = x) = Q.mass (fun y => y = x)) (event : Ω → Prop) :
    P.mass event = Q.mass event := by
  have expansion (law : RealFiniteProbability Ω) :
      law.mass event = ∑ x : Ω, (if event x then 1 else 0) * law.mass (fun y => y = x) := by
    have indicator : (fun y => if event y then (1 : ℝ) else 0) =
        fun y => ∑ x : Ω, (if event x then 1 else 0) * (if y = x then 1 else 0) := by
      funext y
      symm
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ no; simp [Ne.symm no]
      · simp
    unfold mass
    rw [indicator]
    let g := fun x y : Ω => (if event x then (1 : ℝ) else 0) * (if y = x then 1 else 0)
    have split (items : Finset Ω) : law.expectation (fun y => ∑ x ∈ items, g x y) =
        ∑ x ∈ items, law.expectation (g x) := by
      induction items using Finset.induction_on with
      | empty => simp
      | @insert x rest notIn ih => simp only [Finset.sum_insert notIn, expectation_add, ih]
    rw [split]
    apply Finset.sum_congr rfl
    intro x _
    exact law.expectation_mul _ _
  simp only [expansion, same]

/-- Sum of the sampled coordinates in a test set. -/
def sampledCount {n : Nat} (tests : Finset (Fin n)) (bits : Fin n → Bool) : ℝ :=
  ((tests.filter fun i => bits i = true).card : ℝ)

private theorem sampledCount_eq_sum {n : Nat} (tests : Finset (Fin n)) (bits : Fin n → Bool) :
    sampledCount tests bits = ∑ i : Fin n, if i ∈ tests ∧ bits i = true then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  have sets : (Finset.univ.filter fun i : Fin n => i ∈ tests ∧ bits i = true) =
      tests.filter (fun i => bits i = true) := by ext i; simp
  simp [sets, sampledCount]

def bernoulliTrials {n : Nat} (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1) :
    RealFiniteProbability (Fin n → Bool) :=
  independentTrials fun i => bernoulli (p i) (nonneg i) (leOne i)

/-- The usual binomial exponential moment bound, with different success
probabilities allowed at each coordinate. -/
theorem sampledCount_exp_moment {n : Nat} (p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1)
    (tests : Finset (Fin n)) (rate : ℝ) :
    (bernoulliTrials p nonneg leOne).expectation (fun bits => Real.exp (rate * sampledCount tests bits)) ≤
      Real.exp ((∑ i ∈ tests, p i) * (Real.exp rate - 1)) := by
  let trials := fun i => bernoulli (p i) (nonneg i) (leOne i)
  let f := fun i bit => Real.exp (rate * (if i ∈ tests ∧ bit = true then 1 else 0))
  have factor : (fun bits => Real.exp (rate * sampledCount tests bits)) =
      fun bits => ∏ i, f i (bits i) := by
    funext bits
    rw [sampledCount_eq_sum, Finset.mul_sum, Real.exp_sum]
  change (independentTrials trials).expectation _ ≤ _
  rw [factor, expectation_product_independentTrials]
  have perFactor (i : Fin n) : (trials i).expectation (f i) ≤
      Real.exp (if i ∈ tests then p i * (Real.exp rate - 1) else 0) := by
    by_cases h : i ∈ tests
    · simp only [trials, f, expectation, bernoulli, weightedSum, h, true_and, Bool.false_eq_true,
        if_false, if_true, mul_zero, mul_one, Real.exp_zero, add_zero]
      linarith [Real.add_one_le_exp (p i * (Real.exp rate - 1))]
    · simp [trials, f, h, expectation_const]
  have factorNonneg (i : Fin n) : 0 ≤ (trials i).expectation (f i) :=
    (trials i).expectation_nonneg (f i) (fun row _ _ => (Real.exp_pos _).le)
  calc
    _ ≤ ∏ i : Fin n, Real.exp (if i ∈ tests then p i * (Real.exp rate - 1) else 0) :=
      Finset.prod_le_prod (fun i _ => factorNonneg i) (fun i _ => perFactor i)
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_filter]; simp [Finset.sum_mul]

/-- Chernoff's exponential Markov bound for a finite test of Bernoulli bits. -/
theorem sampledCount_upper_tail {n : Nat} (p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1)
    (tests : Finset (Fin n)) (rate threshold : ℝ) (rateNonneg : 0 ≤ rate) :
    (bernoulliTrials p nonneg leOne).mass (fun bits => threshold ≤ sampledCount tests bits) ≤
      Real.exp ((∑ i ∈ tests, p i) * (Real.exp rate - 1) - rate * threshold) := by
  let P := bernoulliTrials p nonneg leOne
  have markov := P.mass_le_expectation_div (fun bits => threshold ≤ sampledCount tests bits)
    (fun bits => Real.exp (rate * sampledCount tests bits)) (Real.exp (rate * threshold))
    (Real.exp_pos _) (fun _ _ _ => (Real.exp_pos _).le)
    (fun row _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h rateNonneg))
  refine markov.trans ?_
  rw [Real.exp_sub]
  exact div_le_div_of_nonneg_right (sampledCount_exp_moment p nonneg leOne tests rate)
    (Real.exp_pos _).le

/-- A nonpositive exponential tilt bounds the lower tail. -/
theorem sampledCount_lower_tail {n : Nat} (p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1)
    (tests : Finset (Fin n)) (rate threshold : ℝ) (rateNonpos : rate ≤ 0) :
    (bernoulliTrials p nonneg leOne).mass (fun bits => sampledCount tests bits ≤ threshold) ≤
      Real.exp ((∑ i ∈ tests, p i) * (Real.exp rate - 1) - rate * threshold) := by
  let P := bernoulliTrials p nonneg leOne
  have markov := P.mass_le_expectation_div (fun bits => sampledCount tests bits ≤ threshold)
    (fun bits => Real.exp (rate * sampledCount tests bits)) (Real.exp (rate * threshold))
    (Real.exp_pos _) (fun _ _ _ => (Real.exp_pos _).le)
    (fun row _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h rateNonpos))
  refine markov.trans ?_
  rw [Real.exp_sub]
  exact div_le_div_of_nonneg_right (sampledCount_exp_moment p nonneg leOne tests rate)
    (Real.exp_pos _).le

theorem mass_mono_of_event_imp {Ω : Type u} (P : RealFiniteProbability Ω)
    {first second : Ω → Prop} (implies : ∀ x, first x → second x) :
    P.mass first ≤ P.mass second := by
  unfold mass
  apply P.expectation_mono_of_almostSure
  intro row _ _
  by_cases h : first row.1
  · simp [h, implies _ h]
  · by_cases h' : second row.1 <;> simp [h, h']

theorem mass_exists_finset_le {Ω : Type u} {A : Type*} (P : RealFiniteProbability Ω)
    (items : Finset A) (event : A → Ω → Prop) :
    P.mass (fun x => ∃ i ∈ items, event i x) ≤ ∑ i ∈ items, P.mass (event i) := by
  induction items using Finset.induction_on with
  | empty => simp
  | @insert a rest notIn ih =>
    have parts : (fun x => ∃ i ∈ insert a rest, event i x) =
        (fun x => event a x ∨ ∃ i ∈ rest, event i x) := by
      funext x
      simp [or_and_right, exists_or]
    rw [parts, Finset.sum_insert notIn]
    exact (P.mass_or_le _ _).trans (add_le_add le_rfl ih)

end
end WeakTotalColoring.RealFiniteProbability

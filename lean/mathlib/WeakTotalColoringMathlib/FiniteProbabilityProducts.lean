import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.FiniteUniformMass

namespace WeakTotalColoring.RealFiniteProbability

noncomputable section
open scoped Classical BigOperators

/-- Events in different coordinates of a rational product law have
factored real probability. -/
theorem mass_two_trial_coordinates {n : ℕ} {Ω : Fin n → Type*}
    (trials : (i : Fin n) → FiniteProbability (Ω i)) {i j : Fin n} (distinct : i ≠ j)
    (a : Ω i → Prop) (b : Ω j → Prop) :
    (FiniteProbability.independentTrials trials).toReal.mass (fun ω => a (ω i) ∧ b (ω j)) =
      (trials i).toReal.mass a * (trials j).toReal.mass b := by
  rw [FiniteProbability.real_mass_as_rat,FiniteProbability.real_mass_as_rat (trials i),
    FiniteProbability.real_mass_as_rat (trials j),← Rat.cast_mul]
  have event : (fun ω : (i : Fin n) → Ω i => @decide (a (ω i) ∧ b (ω j)) (Classical.propDecidable _)) =
      fun ω => decide (a (ω i)) && decide (b (ω j)) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    simp
  rw [event]
  exact congrArg (fun q : Rat => (q:ℝ)) (FiniteProbability.mass_two_coordinates trials distinct
    (fun v => @decide (a v) (Classical.propDecidable _)) (fun v => @decide (b v) (Classical.propDecidable _)))

theorem mass_interval {Ω : Type*} (Q : RealFiniteProbability Ω) (event : Ω → Prop) :
    0 ≤ Q.mass event ∧ Q.mass event ≤ 1 := by
  unfold RealFiniteProbability.mass
  constructor
  · apply Q.expectation_nonneg
    intro row _ _
    split <;> norm_num
  · rw [← Q.expectation_const 1]
    apply Q.expectation_mono_of_almostSure
    intro row _ _
    split <;> norm_num

theorem mass_union_eq_add_sub_inter {Ω : Type*} (Q : RealFiniteProbability Ω) (a b : Ω → Prop) :
    Q.mass (fun ω => a ω ∨ b ω) =
      Q.mass a + Q.mass b - Q.mass (fun ω => a ω ∧ b ω) := by
  unfold RealFiniteProbability.mass
  have indicator : (fun ω => (@ite ℝ (a ω ∨ b ω) (Classical.propDecidable _) 1 0) +
      (@ite ℝ (a ω ∧ b ω) (Classical.propDecidable _) 1 0)) =
      fun ω => (@ite ℝ (a ω) (Classical.propDecidable _) 1 0) +
        (@ite ℝ (b ω) (Classical.propDecidable _) 1 0) := by
    funext ω
    by_cases ha : a ω <;> by_cases hb : b ω <;> simp [ha,hb]
  have eq := congrArg Q.expectation indicator
  simp only [expectation_add] at eq
  linarith only [eq]

theorem no_union_prob_abs_diff_le {Ω : Type*} (Q : RealFiniteProbability Ω) (a b : Ω → Prop) :
    |(1-Q.mass (fun ω => a ω ∨ b ω))-(1-Q.mass a)*(1-Q.mass b)| ≤
      Q.mass (fun ω => a ω ∧ b ω) + Q.mass a*Q.mass b := by
  rw [mass_union_eq_add_sub_inter]
  have h : (1-(Q.mass a + Q.mass b - Q.mass (fun ω => a ω ∧ b ω)))-(1-Q.mass a)*(1-Q.mass b) =
      Q.mass (fun ω => a ω ∧ b ω) - Q.mass a*Q.mass b := by ring
  rw [h]
  have hA := (mass_interval Q (fun ω => a ω ∧ b ω)).1
  have hB := mul_nonneg (mass_interval Q a).1 (mass_interval Q b).1
  simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hA,abs_of_nonneg hB] using
    abs_sub_le (Q.mass (fun ω => a ω ∧ b ω)) 0 (Q.mass a*Q.mass b)

/-- Perturbing finitely many probability factors changes their product by
at most the sum of the absolute perturbations. -/
theorem prob_prod_abs_diff_le {I : Type*} (sites : Finset I) (f g : I → ℝ)
    (hf : ∀ i ∈ sites, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ sites, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ i ∈ sites, f i)-(∏ i ∈ sites, g i)| ≤ ∑ i ∈ sites, |f i-g i| := by
  induction sites using Finset.induction_on with
  | empty => simp
  | @insert i sites fresh ih =>
    let F := ∏ j ∈ sites, f j
    let G := ∏ j ∈ sites, g j
    have hG0 : 0 ≤ G := Finset.prod_nonneg (fun j hj => (hg j (Finset.mem_insert_of_mem hj)).1)
    have hG1 : G ≤ 1 := Finset.prod_le_one (fun j hj => (hg j (Finset.mem_insert_of_mem hj)).1)
      (fun j hj => (hg j (Finset.mem_insert_of_mem hj)).2)
    have fi := hf i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh,Finset.sum_insert fresh]
    change |f i*F-g i*G| ≤ _
    calc
      _ = |f i*(F-G)+(f i-g i)*G| := by congr 1; ring
      _ ≤ |f i*(F-G)|+|(f i-g i)*G| := abs_add_le _ _
      _ = f i*|F-G|+|f i-g i| * G := by rw [abs_mul,abs_mul,abs_of_nonneg fi.1,abs_of_nonneg hG0]
      _ ≤ |F-G|+|f i-g i| := by
        apply add_le_add
        · simpa only [one_mul] using (mul_le_mul_of_nonneg_right fi.2 (abs_nonneg (F-G)))
        · simpa only [mul_one] using (mul_le_mul_of_nonneg_left hG1 (abs_nonneg (f i-g i)))
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add_right (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hg j (Finset.mem_insert_of_mem hj))) _

end
end WeakTotalColoring.RealFiniteProbability

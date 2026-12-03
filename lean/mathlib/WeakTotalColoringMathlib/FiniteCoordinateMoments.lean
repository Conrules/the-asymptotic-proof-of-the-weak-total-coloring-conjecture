import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring.FiniteProbability

noncomputable section
universe u

theorem expectation_toReal_coordinate {n : ℕ} {A : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (A i)) (i : Fin n) (f : A i → ℝ) :
    (independentTrials trials).toReal.expectation (fun x => f (x i)) = (trials i).toReal.expectation f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [expectation_toReal_independentTrials_succ]
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero, RealFiniteProbability.expectation_const]
    | succ i => simp only [Fin.cases_succ, ih, RealFiniteProbability.expectation_const]

theorem expectation_toReal_product_two {n : ℕ} {A : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (A i))
    {i j : Fin n} (different : i ≠ j) (f : A i → ℝ) (g : A j → ℝ) :
    (independentTrials trials).toReal.expectation (fun x => f (x i) * g (x j)) =
      (trials i).toReal.expectation f * (trials j).toReal.expectation g := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [expectation_toReal_independentTrials_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (different rfl).elim
      | succ j =>
        simp only [Fin.cases_zero, Fin.cases_succ, RealFiniteProbability.expectation_mul,
          expectation_toReal_coordinate]
        have hComm (a : A 0) :
            f a * (trials j.succ).toReal.expectation g = (trials j.succ).toReal.expectation g * f a := mul_comm _ _
        simp_rw [hComm, RealFiniteProbability.expectation_mul, mul_comm]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ, mul_comm (f _) (g _), RealFiniteProbability.expectation_mul,
          expectation_toReal_coordinate]
        have hComm (a : A 0) : g a * (trials i.succ).toReal.expectation f =
            (trials i.succ).toReal.expectation f * g a := mul_comm _ _
        simp_rw [hComm, RealFiniteProbability.expectation_mul]
      | succ j =>
        have hn : i ≠ j := fun h => different (congrArg Fin.succ h)
        simp only [Fin.cases_succ, ih _ hn, RealFiniteProbability.expectation_const]

end
end WeakTotalColoring.FiniteProbability

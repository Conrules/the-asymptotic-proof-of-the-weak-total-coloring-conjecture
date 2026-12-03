import WeakTotalColoringMathlib.FiniteResampling

namespace WeakTotalColoring.FiniteProbability

noncomputable section

universe u v
variable {Ω : Type u} {A : Type v}

/-- Conditioning a pushforward can be done in the original sample
space with the preimage event. -/
theorem expectation_condition_map (P : FiniteProbability Ω) (h : Ω → A) (test : A → Bool)
    (positive : 0 < (P.map h).mass test) (f : A → ℚ) :
    ((P.map h).condition test positive).expectation f =
      (P.condition (fun x => test (h x)) (by rwa [mass_map] at positive)).expectation
        (fun x => f (h x)) := by
  rw [expectation_condition, expectation_condition, expectation_map, mass_map]

theorem condition_true_expression (P : FiniteProbability Ω)
    (positive : 0 < P.mass (fun _ => true)) (f : Ω → ℚ) :
    (P.condition (fun _ => true) positive).expectation f = P.expectation f := by
  simp [expectation_condition]

theorem condition_bool_identity (P : FiniteProbability Bool)
    (positive : 0 < P.mass id) (f : Bool → ℚ) :
    (P.condition id positive).expectation f = f true := by
  have layout : (fun x : Bool => if id x then f x else 0) =
      fun x => (if id x then (1 : ℚ) else 0) * f true := by
    funext x
    cases x <;> simp
  rw [expectation_condition, layout, expectation_mul_right, expectation_indicator]
  change P.mass id * f true / P.mass id = f true
  field_simp [positive.ne']

/-- Fixing one independent Boolean coordinate to true leaves the
remaining coordinate laws unchanged. -/
theorem condition_independent_coin {n : Nat} (coins : Fin n → FiniteProbability Bool)
    (i : Fin n) (positive : 0 < (independentTrials coins).mass (fun ω => ω i))
    (f : (Fin n → Bool) → ℚ) :
    ((independentTrials coins).condition (fun ω => ω i) positive).expectation f =
      (independentTrials coins).expectation (fun ω => f (fun j => if j = i then true else ω j)) := by
  let tests := fun (j : Fin n) (x : Bool) => if j = i then x else true
  have rect : rectangle tests = fun ω => ω i := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    rw [rectangle_eq_true]
    constructor
    · intro h
      simpa [tests] using h i
    · intro h j
      by_cases eq : j = i
      · subst j
        simpa [tests] using h
      · simp [tests, eq]
  have rectPositive : 0 < (independentTrials coins).mass (rectangle tests) := by rwa [rect]
  have domain := expectation_condition_rectangle coins tests rectPositive f
  rw [show ((independentTrials coins).condition (fun ω => ω i) positive).expectation f =
    ((independentTrials coins).condition (rectangle tests) rectPositive).expectation f by
      simp only [expectation_condition, rect]]
  rw [domain, expectation_independentTrials_map coins (fun j x => if j = i then true else x)]
  apply expectation_independentTrials_congr
  intro j g
  rw [expectation_map]
  by_cases eq : j = i
  · subst j
    have test : tests i = id := by funext x; simp [tests]
    generalize_proofs hj
    have h : 0 < (coins i).mass id := test ▸ hj
    rw [show ((coins i).condition (tests i) hj).expectation g =
      ((coins i).condition id h).expectation g by simp only [expectation_condition, test],
      condition_bool_identity]
    simp
  · have test : tests j = fun _ => true := by funext x; simp [tests, eq]
    simp only [if_neg eq]
    generalize_proofs hj
    have h : 0 < (coins j).mass (fun _ => true) := test ▸ hj
    rw [show ((coins j).condition (tests j) hj).expectation g =
      ((coins j).condition (fun _ => true) h).expectation g by simp only [expectation_condition, test],
      condition_true_expression]

end

end WeakTotalColoring.FiniteProbability


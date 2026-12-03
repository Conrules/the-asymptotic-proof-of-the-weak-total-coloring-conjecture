import WeakTotalColoringMathlib.ColorCutConcentration

namespace WeakTotalColoring.ColorCut

open FiniteProbability
open scoped BigOperators

noncomputable section

variable {n : Nat}

/-- Opposite-side count on a star, with repeated endpoints recording integer weights. -/
def starCount (center : Fin n) (ends : List (Fin n)) (bits : Fin n → Bool) : Nat :=
  (ends.filter fun j => bits center != bits j).length

private def trueCount (ends : List (Fin n)) (bits : Fin n → Bool) : Nat :=
  (ends.filter bits).length

private theorem abs_starCount_sub_half (center : Fin n) (ends : List (Fin n)) (bits : Fin n → Bool) :
    |(starCount center ends bits : ℝ) - (ends.length : ℝ) / 2| =
      |(trueCount ends bits : ℝ) - (ends.length : ℝ) / 2| := by
  cases atCenter : bits center
  · have eq : starCount center ends bits = trueCount ends bits := by
      unfold starCount trueCount
      rw [atCenter]
      congr 1
      apply List.filter_congr
      intro j _
      cases bits j <;> rfl
    rw [eq]
  · have eq : starCount center ends bits = (ends.filter fun j => !bits j).length := by
      unfold starCount
      rw [atCenter]
      congr 1
      apply List.filter_congr
      intro j _
      cases bits j <;> rfl
    have total := (List.filter_append_perm bits ends).length_eq
    rw [List.length_append, ← eq, ← trueCount] at total
    have realTotal : (trueCount ends bits : ℝ) + (starCount center ends bits : ℝ) = ends.length := by
      exact_mod_cast total
    rw [show (starCount center ends bits : ℝ) - (ends.length : ℝ) / 2 =
      -((trueCount ends bits : ℝ) - (ends.length : ℝ) / 2) by linarith, abs_neg]

private theorem trueCount_mean (ends : List (Fin n)) :
    (RandomCut.law n).expectation (fun bits => (trueCount ends bits : ℚ)) = (ends.length : ℚ) / 2 := by
  induction ends with
  | nil => simp [trueCount, expectation_const]
  | cons j ends ih =>
    have expand : (fun bits => (trueCount (j :: ends) bits : ℚ)) = fun bits =>
        (if bits j then 1 else 0) + (trueCount ends bits : ℚ) := by
      funext bits
      cases eq : bits j <;> simp [trueCount, eq, add_comm]
    have hit : (RandomCut.law n).mass (fun bits => bits j) = 1 / 2 := by
      change (independentTrials (fun _ : Fin n => RandomCut.fairBit)).mass (fun bits => id (bits j)) = _
      rw [mass_coordinate]
      exact mass_bernoulli_true ..
    rw [expand, expectation_add, expectation_indicator, hit, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private def endSupport (ends : List (Fin n)) : Finset Nat :=
  (ends.map Fin.val).toFinset

private theorem endSupport_bounded (ends : List (Fin n)) : endSupport ends ⊆ Finset.range n := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact Finset.mem_range.mpr j.isLt

private def starOscillation (ends : List (Fin n)) (cap : Nat) (i : Nat) : ℝ :=
  if i ∈ endSupport ends then cap else 0

private theorem starOscillation_nonneg (ends : List (Fin n)) (cap i : Nat) :
    0 ≤ starOscillation ends cap i := by
  unfold starOscillation
  split <;> positivity

private theorem starOscillation_sq (ends : List (Fin n)) (cap : Nat) :
    (∑ i ∈ Finset.range n, (starOscillation ends cap i) ^ 2) =
      ((endSupport ends).card : ℝ) * (cap : ℝ) ^ 2 := by
  have supp : (Finset.range n).filter (fun i => i ∈ endSupport ends) = endSupport ends := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨endSupport_bounded ends h, h⟩⟩
  have eq (i : Nat) : starOscillation ends cap i ^ 2 =
      if i ∈ endSupport ends then (cap : ℝ) ^ 2 else 0 := by
    by_cases h : i ∈ endSupport ends <;> simp [starOscillation, h]
  simp_rw [eq]
  rw [← Finset.sum_filter, supp]
  simp

private theorem trueCount_oscillation (ends : List (Fin n)) (cap : Nat)
    (bounded : ∀ j, (ends.filter (fun a => decide (a = j))).length ≤ cap)
    (j : Fin n) (a b : Fin n → Bool) (same : ∀ i, i ≠ j → a i = b i) :
    (trueCount ends a : ℝ) ≤ (trueCount ends b : ℝ) + starOscillation ends cap j.val := by
  by_cases h : j.val ∈ endSupport ends
  · rw [starOscillation, if_pos h]
    have bound := filter_length_changes_at_most ends a b (fun i => decide (i = j))
      (fun i _ eq => same i (of_decide_eq_false eq))
    exact_mod_cast bound.trans (Nat.add_le_add_left (bounded j) _)
  · rw [starOscillation, if_neg h, add_zero]
    have stable : ends.filter a = ends.filter b :=
      List.filter_congr (fun i hi => same i (fun eq => h (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨i, hi, congrArg Fin.val eq⟩))))
    exact le_of_eq (congrArg (fun xs : List (Fin n) => (xs.length : ℝ)) stable)

/-- The absolute deviation of a weighted star count is unchanged when its center bit
is fixed, so the shared center does not enter the bounded-differences estimate. -/
theorem starCount_tail (center : Fin n) (ends : List (Fin n)) (cap D : Nat)
    (length_le : ends.length ≤ D) (positiveCap : 0 < cap)
    (bounded : ∀ j, (ends.filter (fun a => decide (a = j))).length ≤ cap)
    {z : ℝ} (positiveZ : 0 < z) :
    (RandomCut.law n).toReal.mass (fun bits => z ≤ |(starCount center ends bits : ℝ) - (ends.length : ℝ) / 2|) ≤
      2 * Real.exp (-(2 * z ^ 2 / ((D : ℝ) * (cap : ℝ) ^ 2))) := by
  by_cases empty : ends = []
  · subst ends
    have eq : (fun bits : Fin n → Bool => z ≤ |(starCount center [] bits : ℝ) - (([] : List (Fin n)).length : ℝ) / 2|) =
          (fun _ => False) := by
      funext bits
      simp [starCount, not_le.mpr positiveZ]
    rw [eq]
    simp only [RealFiniteProbability.mass, if_false, RealFiniteProbability.expectation_const]
    positivity
  have suppPos : 0 < (endSupport ends).card := by
    apply Finset.card_pos.mpr
    cases ends with
    | nil => exact False.elim (empty rfl)
    | cons x xs => exact ⟨x.val, List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, List.mem_cons_self, rfl⟩)⟩
  have suppUpper : (endSupport ends).card ≤ D := by
    unfold endSupport
    exact (List.toFinset_card_le _).trans (by simpa using length_le)
  have oscPos : 0 < ∑ i ∈ Finset.range n, starOscillation ends cap i ^ 2 := by
    rw [starOscillation_sq]
    positivity
  have oscUpper : (∑ i ∈ Finset.range n, starOscillation ends cap i ^ 2) ≤ (D : ℝ) * (cap : ℝ) ^ 2 := by
    rw [starOscillation_sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast suppUpper) (sq_nonneg _)
  have mean : (RandomCut.law n).toReal.expectation (fun bits => (trueCount ends bits : ℝ)) =
      (ends.length : ℝ) / 2 := by
    calc
      _ = ((RandomCut.law n).expectation (fun bits => (trueCount ends bits : ℚ)) : ℝ) := by
        simpa only [Rat.cast_natCast] using expectation_toReal (RandomCut.law n) (fun bits => (trueCount ends bits : ℚ))
      _ = _ := by rw [trueCount_mean]; push_cast; rfl
  have tail := finite_mcdiarmid_independentTrials (fun _ => RandomCut.fairBit) n false
    (fun bits => (trueCount ends bits : ℝ)) (starOscillation ends cap)
    (trueCount_oscillation ends cap bounded) (fun i _ => starOscillation_nonneg ends cap i) oscPos positiveZ
  change (RandomCut.law n).toReal.mass (fun bits => z ≤
    |(trueCount ends bits : ℝ) - (RandomCut.law n).toReal.expectation (fun x => (trueCount ends x : ℝ))|) ≤ _ at tail
  rw [mean] at tail
  simp_rw [abs_starCount_sub_half]
  refine tail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  simpa only [neg_div] using
    neg_le_neg (div_le_div_of_nonneg_left (a := 2 * z ^ 2) (by positivity) oscPos oscUpper)

/-- A Boolean deviation event for the rational finite local lemma. -/
def starDeviation (center : Fin n) (ends : List (Fin n)) (z : ℚ) (bits : Fin n → Bool) : Bool :=
  decide (z ≤ |(starCount center ends bits : ℚ) - (ends.length : ℚ) / 2|)

theorem starDeviation_depends (center : Fin n) (ends : List (Fin n)) (z : ℚ) :
    FiniteProbability.DependsOn (starDeviation center ends z) (fun j => j = center ∨ j ∈ ends) := by
  intro a b same
  have equal : starCount center ends a = starCount center ends b := by
    unfold starCount
    apply congrArg List.length
    apply List.filter_congr
    intro j hj
    rw [same center (.inl rfl), same j (.inr hj)]
  rw [starDeviation, starDeviation, equal]

theorem starDeviation_mass_cast_le (center : Fin n) (ends : List (Fin n)) (cap D : Nat)
    (length_le : ends.length ≤ D) (positiveCap : 0 < cap)
    (bounded : ∀ j, (ends.filter (fun a => decide (a = j))).length ≤ cap)
    {z : ℚ} (positiveZ : 0 < z) :
    ((RandomCut.law n).mass (starDeviation center ends z) : ℝ) ≤
      2 * Real.exp (-(2 * (z : ℝ) ^ 2 / ((D : ℝ) * (cap : ℝ) ^ 2))) := by
  rw [← mass_toReal]
  have heq : (fun bits => starDeviation center ends z bits = true) =
      fun bits => (z : ℝ) ≤ |(starCount center ends bits : ℝ) - (ends.length : ℝ) / 2| := by
    funext bits
    apply propext
    rw [starDeviation, decide_eq_true_eq]
    have hcast : ((|(starCount center ends bits : ℚ) - (ends.length : ℚ) / 2| : ℚ) : ℝ) =
        |(starCount center ends bits : ℝ) - (ends.length : ℝ) / 2| := by push_cast; rfl
    rw [← hcast, Rat.cast_le]
  rw [heq]
  exact starCount_tail center ends cap D length_le positiveCap bounded (by exact_mod_cast positiveZ)

end

end WeakTotalColoring.ColorCut


import WeakTotalColoringMathlib.TalagrandMean
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.Talagrand

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u

variable {Ω : Type u} {m : Nat}

/-- A finite linear combination of component statistics, allowing signed weights. -/
def linearCombination (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, coeff i * component i x

def coefficientMass (coeff : Fin m → ℝ) : ℝ :=
  ∑ i, |coeff i|

theorem expectation_linearCombination (P : RealFiniteProbability Ω)
    (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ) :
    P.expectation (linearCombination coeff component) =
      ∑ i, coeff i * P.expectation (component i) := by
  induction m with
  | zero =>
    have h : linearCombination coeff component = fun _ => 0 := by
      funext x
      simp [linearCombination]
    simp [h]
  | succ m ih =>
    unfold linearCombination
    simp only [Fin.sum_univ_succ]
    rw [P.expectation_add, P.expectation_mul]
    exact congrArg (fun a => coeff 0 * P.expectation (component 0) + a)
      (ih (fun i => coeff i.succ) (fun i => component i.succ))

/-- A pointwise triangle inequality for centered linear combinations. -/
theorem centered_linearCombination_abs_le (P : RealFiniteProbability Ω)
    (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ) (x : Ω) :
    |linearCombination coeff component x - P.expectation (linearCombination coeff component)| ≤
      ∑ i, |coeff i| * |component i x - P.expectation (component i)| := by
  rw [expectation_linearCombination]
  unfold linearCombination
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])

private theorem mass_mono_of_inclusion (P : RealFiniteProbability Ω) {a b : Ω → Prop}
    (incl : ∀ x, a x → b x) : P.mass a ≤ P.mass b := by
  unfold RealFiniteProbability.mass
  apply P.expectation_mono_of_almostSure
  intro row _ _
  by_cases ha : a row.1
  · simp [ha, incl row.1 ha]
  · by_cases hb : b row.1 <;> simp [ha, hb]

private theorem mass_finite_union (P : RealFiniteProbability Ω) {I : Type*}
    (indices : Finset I) (event : I → Ω → Prop) :
    P.mass (fun x => ∃ i ∈ indices, event i x) ≤ ∑ i ∈ indices, P.mass (event i) := by
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert i indices h ih =>
    rw [Finset.sum_insert h]
    have he : (fun x => ∃ j ∈ insert i indices, event j x) =
        (fun x => event i x ∨ ∃ j ∈ indices, event j x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨j,hj,hx⟩
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact .inl hx
        · exact .inr ⟨j,hmem,hx⟩
      · rintro (hx | ⟨j,hj,hx⟩)
        · exact ⟨i,Finset.mem_insert_self _ _,hx⟩
        · exact ⟨j,Finset.mem_insert_of_mem hj,hx⟩
    rw [he]
    exact (P.mass_or_le _ _).trans (by linarith)

/-- A strict deviation of a linear combination forces at least one
component to exceed its allotted threshold. -/
theorem linearCombination_tail_le (P : RealFiniteProbability Ω)
    (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ)
    (threshold : Fin m → ℝ) (t : ℝ)
    (budget : (∑ i, |coeff i| * threshold i) ≤ t) :
    P.mass (fun x =>
      t < |linearCombination coeff component x - P.expectation (linearCombination coeff component)|) ≤
      ∑ i, P.mass (fun x => threshold i < |component i x - P.expectation (component i)|) := by
  apply le_trans _ (mass_finite_union P Finset.univ _)
  apply mass_mono_of_inclusion P
  intro x hx
  by_contra! noComponent
  have hSum : (∑ i, |coeff i| * |component i x - P.expectation (component i)|) ≤
      ∑ i, |coeff i| * threshold i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (noComponent i hi) (abs_nonneg _)
  exact (not_lt_of_ge ((centered_linearCombination_abs_le P coeff component x).trans
    (hSum.trans budget))) hx

/-- Abstract scalar tail premise matching Delcourt–Postle 4.4, with b=r*d. -/
def HasScalarTail (P : RealFiniteProbability Ω) (X : Ω → ℝ) (b cutoff exception : ℝ) : Prop :=
  ∀ u, cutoff < u →
    P.mass (fun x => u < |X x - P.expectation X|) ≤
      4 * Real.exp (-(u ^ 2 / (8 * b * (4 * P.expectation X + u)))) + 4 * exception

/-- Replacing the component mean by a common upper bound only weakens the scalar rate. -/
theorem scalar_rate_le {b μ M u : ℝ} (bpos : 0 < b) (mean_nonneg : 0 ≤ μ)
    (mean_bound : μ ≤ M) (upos : 0 < u) :
    Real.exp (-(u ^ 2 / (8 * b * (4 * μ + u)))) ≤
      Real.exp (-(u ^ 2 / (8 * b * (4 * M + u)))) := by
  have denom : 8 * b * (4 * μ + u) ≤ 8 * b * (4 * M + u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have denom_pos : 0 < 8 * b * (4 * μ + u) := by positivity
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) denom_pos denom)

/-- Weighted version of the finite difference tail. The absolute
coefficient sum replaces the number of summands in the threshold and
in the quadratic factor of the exponential. -/
theorem weighted_difference_tail_of_scalar (P : RealFiniteProbability Ω)
    (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ)
    {b cutoff M exception t : ℝ} (bpos : 0 < b) (tpos : 0 < t)
    (coeff_pos : 0 < coefficientMass coeff)
    (mean_nonneg : ∀ i, 0 ≤ P.expectation (component i))
    (mean_bound : ∀ i, P.expectation (component i) ≤ M)
    (above : coefficientMass coeff * cutoff < t)
    (scalar : ∀ i, HasScalarTail P (component i) b cutoff exception) :
    P.mass (fun x => t < |linearCombination coeff component x -
        P.expectation (linearCombination coeff component)|) ≤
      4 * (m : ℝ) * Real.exp (-(t ^ 2 /
        (8 * b * (coefficientMass coeff) ^ 2 * (4 * M + t / coefficientMass coeff)))) +
       4 * (m : ℝ) * exception := by
  let A := coefficientMass coeff
  let u := t / A
  have upos : 0 < u := div_pos tpos coeff_pos
  have above_u : cutoff < u := (lt_div_iff₀ coeff_pos).2 (by simpa [mul_comm] using above)
  have budget : (∑ i, |coeff i| * u) = t := by
    rw [← Finset.sum_mul]
    change A * (t / A) = t
    have hn : A ≠ 0 := ne_of_gt coeff_pos
    field_simp [hn]
  have hUnion := linearCombination_tail_le P coeff component (fun _ => u) t budget.le
  let rate := Real.exp (-(u ^ 2 / (8 * b * (4 * M + u))))
  have component_bound (i : Fin m) :
      P.mass (fun x => u < |component i x - P.expectation (component i)|) ≤
        4 * rate + 4 * exception := by
    exact (scalar i u above_u).trans (by
      have h := scalar_rate_le bpos (mean_nonneg i) (mean_bound i) upos
      have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [hh])
  have rate_identity : -(u ^ 2 / (8 * b * (4 * M + u))) =
      -(t ^ 2 / (8 * b * A ^ 2 * (4 * M + t / A))) := by
    dsimp only [u]
    rw [div_pow, div_div]
    congr 1
    ring
  calc
    _ ≤ ∑ i, P.mass (fun x => u < |component i x - P.expectation (component i)|) := hUnion
    _ ≤ ∑ _i : Fin m, (4 * rate + 4 * exception) :=
      Finset.sum_le_sum (fun i _ => component_bound i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [rate]
      rw [rate_identity]
      ring

/-- The signed case with coefficients ±1 has the exact rate and
constants of Delcourt–Postle Theorem 4.5. -/
theorem signed_difference_tail_of_scalar (P : RealFiniteProbability Ω)
    (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ)
    {b cutoff M exception t : ℝ} (bpos : 0 < b) (tpos : 0 < t) (mpos : 0 < m)
    (signs : ∀ i, coeff i = 1 ∨ coeff i = -1)
    (mean_nonneg : ∀ i, 0 ≤ P.expectation (component i))
    (mean_bound : ∀ i, P.expectation (component i) ≤ M)
    (above : (m : ℝ) * cutoff < t)
    (scalar : ∀ i, HasScalarTail P (component i) b cutoff exception) :
    P.mass (fun x => t < |linearCombination coeff component x -
        P.expectation (linearCombination coeff component)|) ≤
      4 * (m : ℝ) * Real.exp (-(t ^ 2 / (8 * b * (m : ℝ) ^ 2 * (4 * M + t)))) +
        4 * (m : ℝ) * exception := by
  have absolute (i : Fin m) : |coeff i| = 1 := by
    rcases signs i with h | h <;> simp [h]
  have coeff_eq : coefficientMass coeff = (m : ℝ) := by
    unfold coefficientMass
    simp [absolute]
  have mpos_real : 0 < (m : ℝ) := by exact_mod_cast mpos
  have m_one : (1 : ℝ) ≤ m := by exact_mod_cast mpos
  have coeff_pos : 0 < coefficientMass coeff := by rwa [coeff_eq]
  have weighted := weighted_difference_tail_of_scalar P coeff component bpos tpos coeff_pos
    mean_nonneg mean_bound (by rwa [coeff_eq]) scalar
  rw [coeff_eq] at weighted
  have u_le_t : t / (m : ℝ) ≤ t := by
    apply (div_le_iff₀ mpos_real).2
    exact (mul_one t).symm.le.trans (mul_le_mul_of_nonneg_left m_one tpos.le)
  have M_nonneg : 0 ≤ M :=
    (mean_nonneg ⟨0,mpos⟩).trans (mean_bound ⟨0,mpos⟩)
  have denom_pos : 0 < 8 * b * (m : ℝ) ^ 2 * (4 * M + t / m) := by positivity
  have denom_le : 8 * b * (m : ℝ) ^ 2 * (4 * M + t / m) ≤
      8 * b * (m : ℝ) ^ 2 * (4 * M + t) :=
    mul_le_mul_of_nonneg_left (add_le_add_right u_le_t _) (by positivity)
  have exponent : Real.exp (-(t ^ 2 / (8 * b * (m : ℝ) ^ 2 * (4 * M + t / m)))) ≤
      Real.exp (-(t ^ 2 / (8 * b * (m : ℝ) ^ 2 * (4 * M + t)))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) denom_pos denom_le)
  exact weighted.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left exponent (by positivity)) _)

/-- The minimum deviation required by the scalar DP 4.4 bound. -/
def dpScalarCutoff (b mean maxValue exception : ℝ) : ℝ :=
  96 * Real.sqrt (b * mean) + 128 * b + 8 * exception * maxValue

theorem dpScalarCutoff_mono {b μ M U W exception : ℝ}
    (nonneg_b : 0 ≤ b) (nonneg_exception : 0 ≤ exception)
    (mean : μ ≤ M) (top : U ≤ W) :
    dpScalarCutoff b μ U exception ≤ dpScalarCutoff b M W exception := by
  have h₁ : 96 * Real.sqrt (b * μ) ≤ 96 * Real.sqrt (b * M) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left mean nonneg_b)) (by norm_num)
  have h₂ : 8 * exception * U ≤ 8 * exception * W :=
    mul_le_mul_of_nonneg_left top (by positivity)
  unfold dpScalarCutoff
  linarith

/-- Theorem 4.5 specialized to the original common-mean and common-maximum
bounds. Each component's scalar theorem can use its own tighter cutoff. -/
theorem dp_4_5_of_component_tails (P : RealFiniteProbability Ω)
    (coeff : Fin m → ℝ) (component : Fin m → Ω → ℝ) (maxValue : Fin m → ℝ)
    {r d M U exception t : ℝ} (bpos : 0 < r * d) (tpos : 0 < t) (mpos : 0 < m)
    (exception_nonneg : 0 ≤ exception) (signs : ∀ i, coeff i = 1 ∨ coeff i = -1)
    (mean_nonneg : ∀ i, 0 ≤ P.expectation (component i))
    (mean_bound : ∀ i, P.expectation (component i) ≤ M) (max_bound : ∀ i, maxValue i ≤ U)
    (above : (m : ℝ) * dpScalarCutoff (r * d) M U exception < t)
    (scalar : ∀ i, HasScalarTail P (component i) (r * d)
      (dpScalarCutoff (r * d) (P.expectation (component i)) (maxValue i) exception) exception) :
    P.mass (fun x => t < |linearCombination coeff component x -
        P.expectation (linearCombination coeff component)|) ≤
      4 * (m : ℝ) * Real.exp (-(t ^ 2 / (8 * (r * d) * (m : ℝ) ^ 2 * (4 * M + t)))) +
        4 * (m : ℝ) * exception := by
  apply signed_difference_tail_of_scalar P coeff component bpos tpos mpos signs
    mean_nonneg mean_bound above
  intro i u above_u
  have h := dpScalarCutoff_mono bpos.le exception_nonneg (mean_bound i) (max_bound i)
  exact scalar i u (h.trans_lt above_u)

/-- The two-variable difference used for round-degree decompositions is
the m=2 case of the signed bound. -/
theorem two_variable_difference_tail_of_scalar (P : RealFiniteProbability Ω) (X Y : Ω → ℝ)
    {b cutoff M exception t : ℝ} (bpos : 0 < b) (tpos : 0 < t)
    (nonnegX : 0 ≤ P.expectation X) (nonnegY : 0 ≤ P.expectation Y)
    (boundX : P.expectation X ≤ M) (boundY : P.expectation Y ≤ M)
    (above : 2 * cutoff < t)
    (tailX : HasScalarTail P X b cutoff exception) (tailY : HasScalarTail P Y b cutoff exception) :
    P.mass (fun x => t < |(X x - Y x) - P.expectation (fun y => X y - Y y)|) ≤
      8 * Real.exp (-(t ^ 2 / (32 * b * (4 * M + t)))) + 8 * exception := by
  let coeff : Fin 2 → ℝ := Fin.cases 1 (fun _ => -1)
  let component : Fin 2 → Ω → ℝ := Fin.cases X (fun _ => Y)
  have hsign (i : Fin 2) : coeff i = 1 ∨ coeff i = -1 := by
    cases i using Fin.cases
    · exact .inl rfl
    · exact .inr rfl
  have hnonneg (i : Fin 2) : 0 ≤ P.expectation (component i) := by
    cases i using Fin.cases
    · exact nonnegX
    · exact nonnegY
  have hmean (i : Fin 2) : P.expectation (component i) ≤ M := by
    cases i using Fin.cases
    · exact boundX
    · exact boundY
  have htail (i : Fin 2) : HasScalarTail P (component i) b cutoff exception := by
    cases i using Fin.cases
    · exact tailX
    · exact tailY
  have h := signed_difference_tail_of_scalar P coeff component bpos tpos
    (by decide) hsign hnonneg hmean (by simpa only [Nat.cast_ofNat] using above) htail
  have hcomb : linearCombination coeff component = fun x => X x - Y x := by
    funext x
    unfold linearCombination
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := by decide
    have c0 : coeff 0 = 1 := rfl
    have c1 : coeff 1 = -1 := h1.symm ▸ (show coeff (0 : Fin 1).succ = -1 from rfl)
    have X0 : component 0 x = X x := rfl
    have Y1 : component 1 x = Y x := h1.symm ▸ (show component (0 : Fin 1).succ x = Y x from rfl)
    simp only [Fin.sum_univ_two, c0, c1, X0, Y1, one_mul, neg_one_mul, sub_eq_add_neg]
  rw [hcomb] at h
  convert h using 1
  push_cast
  ring_nf


/-- Delcourt–Postle Theorem 4.5 for finitely supported independent
trials. The signed components share the observable parameters and
exceptional event, and may have individual value bounds. -/
theorem finite_linear_talagrand_difference {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (coeff : Fin m → ℝ) (component : Fin m → Outcome domain → ℝ)
    (good : Outcome domain → Prop) (maxValue : Fin m → ℝ)
    {r d θ M U t : ℝ} (rpos : 0 < r) (dpos : 0 < d) (mpos : 0 < m)
    (signs : ∀ i, coeff i = 1 ∨ coeff i = -1)
    (observable : ∀ i, ObservableOn (component i) good r d)
    (nonneg : ∀ i x, 0 ≤ component i x) (upper : ∀ i x, component i x ≤ maxValue i)
    (mean_bound : ∀ i, (independentTrials trials).expectation (component i) ≤ M)
    (max_bound : ∀ i, maxValue i ≤ U)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : (m : ℝ) * dpScalarCutoff (r * d) M U θ < t) :
    (independentTrials trials).mass
      (fun x => t < |linearCombination coeff component x -
        (independentTrials trials).expectation (linearCombination coeff component)|) ≤
      4 * (m : ℝ) * Real.exp (-(t ^ 2 / (8 * (r * d) * (m : ℝ) ^ 2 * (4 * M + t)))) +
        4 * (m : ℝ) * θ := by
  let P := independentTrials trials
  let i0 : Fin m := ⟨0,mpos⟩
  have bpos := mul_pos rpos dpos
  have θ0 : 0 ≤ θ := (P.mass_nonneg _).trans exception
  have Epos (i : Fin m) : 0 ≤ P.expectation (component i) :=
    P.expectation_nonneg _ (fun row _ _ => nonneg i row.1)
  have M_nonneg : 0 ≤ M := (Epos i0).trans (mean_bound i0)
  have U_nonneg : 0 ≤ U := by
    obtain ⟨row, _, _⟩ := exists_finite_median P (component i0)
    exact (nonneg i0 row.1).trans ((upper i0 row.1).trans (max_bound i0))
  have cutoff_nonneg : 0 ≤ dpScalarCutoff (r * d) M U θ := by
    unfold dpScalarCutoff
    positivity
  have tpos : 0 < t := (mul_nonneg (Nat.cast_nonneg _) cutoff_nonneg).trans_lt large
  apply dp_4_5_of_component_tails P coeff component maxValue bpos tpos mpos θ0 signs
    Epos mean_bound max_bound large
  intro i u above
  exact finite_linear_talagrand trials (component i) good (observable i) rpos dpos
    (nonneg i) (upper i) exception above


end
end WeakTotalColoring.Talagrand

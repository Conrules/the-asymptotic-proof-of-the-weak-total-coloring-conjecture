import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import WeakTotalColoring.DependencyColoring
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring.DependencyClassConcentration

open FiniteProbability
open scoped Classical BigOperators

noncomputable section
universe u v

private def ValueDependsOn {n : Nat} (f : (Fin n → Bool) → ℝ) (reads : Fin n → Prop) : Prop :=
  ∀ a b, (∀ j, reads j → a j = b j) → f a = f b

private theorem tail_depends {n : Nat} {f : (Fin (n + 1) → Bool) → ℝ} {sites : Fin (n + 1) → Prop}
    (depends : ValueDependsOn f sites) (bit : Bool) :
    ValueDependsOn (fun tail => f (Fin.cases bit tail)) (fun j : Fin n => sites j.succ) := by
  intro a b agree
  apply depends
  intro i
  cases i using Fin.cases with
  | zero => intro _; rfl
  | succ i => simpa using agree i

private theorem head_unused {n : Nat} {f : (Fin (n + 1) → Bool) → ℝ} {sites : Fin (n + 1) → Prop}
    (depends : ValueDependsOn f sites) (h : ¬ sites 0) (a b : Bool) :
    (fun tail => f (Fin.cases a tail)) = (fun tail => f (Fin.cases b tail)) := by
  funext tail
  apply depends
  intro i
  cases i using Fin.cases with
  | zero => exact fun used => (h used).elim
  | succ i => intro _; rfl

private theorem real_expectation_mul_disjoint {n : Nat} (trials : Fin n → FiniteProbability Bool)
    (f g : (Fin n → Bool) → ℝ) (S T : Fin n → Prop)
    (hf : ValueDependsOn f S) (hg : ValueDependsOn g T) (separate : ∀ i, S i → ¬ T i) :
    (independentTrials trials).toReal.expectation (fun ω => f ω * g ω) =
      (independentTrials trials).toReal.expectation f * (independentTrials trials).toReal.expectation g := by
  induction n with
  | zero => simp [independentTrials]
  | succ n ih =>
    let Q := (independentTrials (fun i : Fin n => trials i.succ)).toReal
    let ef := fun a => Q.expectation (fun tail => f (Fin.cases a tail))
    let eg := fun a => Q.expectation (fun tail => g (Fin.cases a tail))
    have hRow (a : Bool) : Q.expectation (fun tail => f (Fin.cases a tail) * g (Fin.cases a tail)) =
        ef a * eg a :=
      ih (fun i => trials i.succ) _ _ (fun i => S i.succ) (fun i => T i.succ)
        (tail_depends hf a) (tail_depends hg a) (fun i => separate i.succ)
    simp only [expectation_toReal_independentTrials_succ]
    change (trials 0).toReal.expectation (fun a => Q.expectation
      (fun tail => f (Fin.cases a tail) * g (Fin.cases a tail))) =
        (trials 0).toReal.expectation ef * (trials 0).toReal.expectation eg
    rw [funext hRow]
    by_cases useHead : S 0
    · have constant : eg = fun _ => eg false :=
        funext fun a => congrArg Q.expectation (head_unused hg (separate 0 useHead) a false)
      rw [constant]
      have comm : (fun a => ef a * eg false) = fun a => eg false * ef a :=
        funext fun a => mul_comm _ _
      rw [comm, RealFiniteProbability.expectation_mul, RealFiniteProbability.expectation_const, mul_comm]
    · have constant : ef = fun _ => ef false :=
        funext fun a => congrArg Q.expectation (head_unused hf useHead a false)
      rw [constant, RealFiniteProbability.expectation_mul, RealFiniteProbability.expectation_const]

private def indicator {n : Nat} (hit : (Fin n → Bool) → Bool) (bits : Fin n → Bool) : ℝ :=
  if hit bits then 1 else 0

/-- Number of successes in a finite list of zero-one tests. -/
def indicatorCount {I : Type u} {n : Nat} (hits : I → (Fin n → Bool) → Bool)
    (tests : List I) (bits : Fin n → Bool) : ℝ :=
  (tests.map (fun i => indicator (hits i) bits)).sum

@[simp] private theorem indicatorCount_nil {I : Type u} {n : Nat} (hits : I → (Fin n → Bool) → Bool)
    (bits : Fin n → Bool) : indicatorCount hits [] bits = 0 := rfl

@[simp] private theorem indicatorCount_cons {I : Type u} {n : Nat} (hits : I → (Fin n → Bool) → Bool)
    (i : I) (tests : List I) (bits : Fin n → Bool) :
    indicatorCount hits (i :: tests) bits = indicator (hits i) bits + indicatorCount hits tests bits := rfl

theorem indicatorCount_eq_filter_length {I : Type u} {n : Nat} (hits : I → (Fin n → Bool) → Bool)
    (tests : List I) (bits : Fin n → Bool) :
    indicatorCount hits tests bits = ((tests.filter (fun i => hits i bits)).length : ℝ) := by
  induction tests with
  | nil => simp
  | cons i tests ih =>
    cases h : hits i bits <;> simp [indicator, h, ih, add_comm]

private theorem count_depends {I : Type u} {n : Nat} {hits : I → (Fin n → Bool) → Bool}
    {read : I → Fin n → Prop} (tests : List I)
    (depends : ∀ i ∈ tests, FiniteProbability.DependsOn (hits i) (read i)) :
    ValueDependsOn (indicatorCount hits tests) (fun j => ∃ i ∈ tests, read i j) := by
  intro a b agree
  unfold indicatorCount
  congr 1
  apply List.map_congr_left
  intro i hi
  unfold indicator
  rw [depends i hi a b (fun j hj => agree j ⟨i, hi, hj⟩)]

private theorem expectation_indicator_eq_mass (P : RealFiniteProbability (Fin n → Bool))
    (hit : (Fin n → Bool) → Bool) :
    P.expectation (indicator hit) = P.mass (fun bits => hit bits = true) := by
  unfold RealFiniteProbability.mass
  apply congrArg P.expectation
  funext bits
  cases h : hit bits <;> simp [indicator, h]

private theorem exp_indicator_le (P : RealFiniteProbability (Fin n → Bool)) (hit : (Fin n → Bool) → Bool)
    (rate : ℝ) :
    P.expectation (fun bits => Real.exp (rate * indicator hit bits)) ≤
      Real.exp ((Real.exp rate - 1) * P.mass (fun bits => hit bits = true)) := by
  have pointwise (bits : Fin n → Bool) :
      Real.exp (rate * indicator hit bits) =
        1 + (Real.exp rate - 1) * indicator hit bits := by
    cases h : hit bits <;> simp [indicator, h]
  rw [funext pointwise, P.expectation_add, P.expectation_const, P.expectation_mul,
    expectation_indicator_eq_mass]
  linarith [Real.add_one_le_exp ((Real.exp rate - 1) * P.mass (fun bits => hit bits = true))]

/-- Independent indicators in a class obey the usual Bernoulli exponential bound. -/
theorem independent_indicator_mgf {I : Type u} {n : Nat} (trials : Fin n → FiniteProbability Bool)
    (hits : I → (Fin n → Bool) → Bool) (read : I → Fin n → Prop) (tests : List I)
    (depends : ∀ i ∈ tests, FiniteProbability.DependsOn (hits i) (read i))
    (separate : tests.Pairwise (fun i j => ∀ k, read i k → ¬ read j k))
    (rate : ℝ) :
    let P := (independentTrials trials).toReal
    P.expectation (fun bits => Real.exp (rate * indicatorCount hits tests bits)) ≤
      Real.exp ((Real.exp rate - 1) * P.expectation (indicatorCount hits tests)) := by
  let P := (independentTrials trials).toReal
  induction tests with
  | nil =>
    change P.expectation (fun _ => Real.exp (rate * 0)) ≤
      Real.exp ((Real.exp rate - 1) * P.expectation (fun _ => 0))
    simp
  | cons i tests ih =>
    obtain ⟨headDisjoint, tailDisjoint⟩ := List.pairwise_cons.mp separate
    have tailDepends : ∀ j ∈ tests, FiniteProbability.DependsOn (hits j) (read j) :=
      fun j hj => depends j (List.mem_cons_of_mem _ hj)
    let f := fun bits => Real.exp (rate * indicator (hits i) bits)
    let g := fun bits => Real.exp (rate * indicatorCount hits tests bits)
    have hSource : ValueDependsOn f (read i) := by
      intro a b h
      have agree := depends i List.mem_cons_self a b h
      simp [f, indicator, agree]
    have hTail : ValueDependsOn g (fun k => ∃ j ∈ tests, read j k) := by
      intro a b h
      exact congrArg (fun c => Real.exp (rate * c)) (count_depends tests tailDepends a b h)
    have disjoint : ∀ k, read i k → ¬ (∃ j ∈ tests, read j k) := by
      rintro k hi ⟨j, hj, readj⟩
      exact headDisjoint j hj k hi readj
    have expand : (fun bits => Real.exp (rate * indicatorCount hits (i :: tests) bits)) =
        fun bits => f bits * g bits := by
      funext bits
      simp only [indicatorCount_cons, mul_add, Real.exp_add, f, g]
    have hHead := exp_indicator_le P (hits i) rate
    have hRest := ih tailDepends tailDisjoint
    have nong : 0 ≤ P.expectation g := P.expectation_nonneg _ (fun _ _ _ => (Real.exp_pos _).le)
    change P.expectation _ ≤ _
    rw [expand, real_expectation_mul_disjoint trials f g (read i) _
      hSource hTail disjoint]
    calc
      _ ≤ Real.exp ((Real.exp rate - 1) * P.mass (fun bits => hits i bits = true)) *
          Real.exp ((Real.exp rate - 1) * P.expectation (indicatorCount hits tests)) :=
        mul_le_mul hHead hRest nong (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        rw [show indicatorCount hits (i :: tests) =
            fun bits => indicator (hits i) bits + indicatorCount hits tests bits from rfl]
        rw [P.expectation_add, expectation_indicator_eq_mass]
        congr 1
        change _ = (Real.exp rate - 1) * (P.mass _ + P.expectation (indicatorCount hits tests))
        ring

private theorem expectation_sum {I : Type u} {Ω : Type v} (P : RealFiniteProbability Ω)
    (items : Finset I) (f : I → Ω → ℝ) :
    P.expectation (fun ω => ∑ i ∈ items, f i ω) = ∑ i ∈ items, P.expectation (f i) := by
  induction items using Finset.induction_on with
  | empty => simp
  | @insert i items outside ih => simp [Finset.sum_insert outside, P.expectation_add, ih]

/-- Finite Jensen for the exponential, using only its tangent-line inequality. -/
theorem exp_average_le {r : ℕ} (positive : 0 < r) (z : Fin r → ℝ) :
    Real.exp ((∑ j, z j) / (r : ℝ)) ≤ (∑ j, Real.exp (z j)) / (r : ℝ) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast positive
  let a := (∑ j, z j) / (r : ℝ)
  have sumCentered : ∑ j, (z j - a) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [a]
    field_simp
    ring
  have aggregate : (∑ j, (1 + (z j - a))) ≤ ∑ j, Real.exp (z j - a) :=
    Finset.sum_le_sum (fun j _ => by simpa only [add_comm] using Real.add_one_le_exp (z j - a))
  have hForm : (∑ j, Real.exp (z j - a)) = (∑ j, Real.exp (z j)) / Real.exp a := by
    simp only [Real.exp_sub, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_add_distrib, sumCentered, add_zero, hForm] at aggregate
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at aggregate
  exact (le_div_iff₀ hr).mpr (by
    have h := (le_div_iff₀ (Real.exp_pos a)).mp aggregate
    simpa only [mul_comm] using h)

/-- Counts from classes can depend on one another. Applying finite Jensen
to their compensated exponents gives the exact class-count penalty. -/
theorem colored_indicator_mgf {I : Type u} {n r : Nat} (trials : Fin n → FiniteProbability Bool)
    (hits : I → (Fin n → Bool) → Bool) (read : I → Fin n → Prop) (classes : Fin r → List I)
    (positive : 0 < r) (depends : ∀ j, ∀ i ∈ classes j, FiniteProbability.DependsOn (hits i) (read i))
    (separate : ∀ j, (classes j).Pairwise (fun i k => ∀ a, read i a → ¬ read k a))
    (rate : ℝ) :
    let P := (independentTrials trials).toReal
    let count := fun bits => ∑ j, indicatorCount hits (classes j) bits
    P.expectation (fun bits => Real.exp (rate * count bits)) ≤
      Real.exp (P.expectation count * (Real.exp ((r : ℝ) * rate) - 1) / (r : ℝ)) := by
  let P := (independentTrials trials).toReal
  let countj := fun j => indicatorCount hits (classes j)
  let count := fun bits => ∑ j, countj j bits
  let meanj := fun j => P.expectation (countj j)
  let rate' := (r : ℝ) * rate
  let α := Real.exp rate' - 1
  let z := fun j bits => rate' * countj j bits - α * meanj j
  let offset := P.expectation count * α / (r : ℝ)
  have hr : (0 : ℝ) < r := by exact_mod_cast positive
  have classMGF (j : Fin r) : P.expectation (fun bits => Real.exp (z j bits)) ≤ 1 := by
    have expansion : (fun bits => Real.exp (z j bits)) =
        fun bits => Real.exp (-(α * meanj j)) * Real.exp (rate' * countj j bits) := by
      funext bits
      rw [← Real.exp_add]
      congr 1
      dsimp [z]
      ring
    rw [expansion, P.expectation_mul]
    have h := independent_indicator_mgf trials hits read (classes j) (depends j) (separate j) rate'
    calc
      _ ≤ Real.exp (-(α * meanj j)) * Real.exp (α * meanj j) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have compensate (bits : Fin n → Bool) :
      rate * count bits - offset = (∑ j, z j bits) / (r : ℝ) := by
    have meanEq : P.expectation count = ∑ j, meanj j := expectation_sum P Finset.univ countj
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, offset, meanEq]
    change rate * count bits - (∑ j, meanj j) * α / (r : ℝ) =
      (rate' * count bits - α * (∑ j, meanj j)) / (r : ℝ)
    dsimp only [rate']
    field_simp
  have hCenter : P.expectation (fun bits => Real.exp (rate * count bits - offset)) ≤ 1 := by
    calc
      _ ≤ P.expectation (fun bits => (∑ j, Real.exp (z j bits)) / (r : ℝ)) := by
        apply P.expectation_mono_of_almostSure
        intro row _ _
        rw [compensate]
        exact exp_average_le positive (fun j => z j row.1)
      _ = (∑ j, P.expectation (fun bits => Real.exp (z j bits))) / (r : ℝ) := by
        simp only [div_eq_inv_mul, P.expectation_mul, expectation_sum]
      _ ≤ 1 := by
        apply (div_le_iff₀ hr).mpr
        have h : (∑ j : Fin r, P.expectation (fun bits => Real.exp (z j bits))) ≤ ∑ _ : Fin r, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => classMGF j)
        simpa only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  change P.expectation (fun bits => Real.exp (rate * count bits)) ≤ Real.exp offset
  have scale : (fun bits => Real.exp (rate * count bits)) =
      fun bits => Real.exp offset * Real.exp (rate * count bits - offset) := by
    funext bits
    rw [← Real.exp_add]
    congr 1
    ring
  rw [scale, P.expectation_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hCenter (Real.exp_pos offset).le

/-- Exponential upper tail for a group of indicators with common weight.
The concentration penalty depends on the number of classes times that weight. -/
theorem colored_indicator_weighted_upper_tail {I : Type u} {n r : Nat}
    (trials : Fin n → FiniteProbability Bool)
    (hits : I → (Fin n → Bool) → Bool) (read : I → Fin n → Prop) (classes : Fin r → List I)
    (positive : 0 < r) (depends : ∀ j, ∀ i ∈ classes j, FiniteProbability.DependsOn (hits i) (read i))
    (separate : ∀ j, (classes j).Pairwise (fun i k => ∀ a, read i a → ¬ read k a))
    (weight rate excess : ℝ) (rateNonneg : 0 ≤ rate) :
    let P := (independentTrials trials).toReal
    let count := fun bits => ∑ j, indicatorCount hits (classes j) bits
    let scale := (r : ℝ) * weight * rate
    P.mass (fun bits => weight * P.expectation count + excess ≤ weight * count bits) ≤
      Real.exp (P.expectation count * (Real.exp scale - 1 - scale) / (r : ℝ) - rate * excess) := by
  let P := (independentTrials trials).toReal
  let count := fun bits => ∑ j, indicatorCount hits (classes j) bits
  let cutoff := weight * P.expectation count + excess
  let scale := (r : ℝ) * weight * rate
  let exponents := fun bits => Real.exp ((weight * rate) * count bits)
  have markov := P.mass_le_expectation_div
    (fun bits => cutoff ≤ weight * count bits) exponents (Real.exp (rate * cutoff))
    (Real.exp_pos _) (fun _ _ _ => (Real.exp_pos _).le)
    (fun row _ _ hit => Real.exp_le_exp.mpr (by
      rw [mul_comm weight rate, mul_assoc]
      exact mul_le_mul_of_nonneg_left hit rateNonneg))
  have h := colored_indicator_mgf trials hits read classes positive depends separate (weight * rate)
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  refine markov.trans ?_
  calc
    _ ≤ Real.exp (P.expectation count * (Real.exp ((r : ℝ) * (weight * rate)) - 1) / (r : ℝ)) /
        Real.exp (rate * cutoff) := div_le_div_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [scale, cutoff]
      rw [← mul_assoc (r : ℝ) weight rate]
      field_simp
      ring

private theorem indicatorCount_classes {I : Type u} {n r : Nat}
    (hits : I → (Fin n → Bool) → Bool) (assign : I → Fin r) (tests : List I) (bits : Fin n → Bool) :
    (∑ j, indicatorCount hits (DependencyColoring.classFor assign tests j) bits) =
      indicatorCount hits tests bits := by
  induction tests with
  | nil => simp [DependencyColoring.classFor]
  | cons i tests ih =>
    have row (j : Fin r) :
        indicatorCount hits (DependencyColoring.classFor assign (i :: tests) j) bits =
          (if assign i = j then indicator (hits i) bits else 0) +
            indicatorCount hits (DependencyColoring.classFor assign tests j) bits := by
      by_cases one : assign i = j <;> simp [DependencyColoring.classFor, one]
    simp only [row, Finset.sum_add_distrib, ih, indicatorCount_cons]
    congr 1
    rw [Finset.sum_eq_single (assign i)]
    · simp
    · intro other _ different
      exact if_neg (Ne.symm different)
    · simp

/-- Weighted concentration from a cardinal bound on overlapping test supports. -/
theorem indicator_weighted_upper_tail_of_degree {I : Type u} {n : Nat}
    (trials : Fin n → FiniteProbability Bool)
    (hits : I → (Fin n → Bool) → Bool) (read : I → Fin n → Prop) (tests : List I)
    (nd : tests.Nodup) (degree : Nat)
    (cap : ∀ i ∈ tests, (tests.filter (DependencyColoring.adjacent read i)).length ≤ degree)
    (depends : ∀ i ∈ tests, FiniteProbability.DependsOn (hits i) (read i))
    (weight rate excess : ℝ) (rateNonneg : 0 ≤ rate) :
    let P := (independentTrials trials).toReal
    let count := indicatorCount hits tests
    let scale := ((degree + 1 : Nat) : ℝ) * weight * rate
    P.mass (fun bits => weight * P.expectation count + excess ≤ weight * count bits) ≤
      Real.exp (P.expectation count * (Real.exp scale - 1 - scale) / ((degree + 1 : Nat) : ℝ) - rate * excess) := by
  obtain ⟨assign, proper⟩ := DependencyColoring.exists_assign_classes read tests degree cap
  have h := colored_indicator_weighted_upper_tail trials hits read (DependencyColoring.classFor assign tests)
    (Nat.succ_pos degree)
    (fun j i hi => depends i ((DependencyColoring.mem_classFor assign tests j i).mp hi).1)
    (DependencyColoring.classFor_pairwise_disjoint read tests nd assign proper)
    weight rate excess rateNonneg
  simpa only [indicatorCount_classes] using h

end
end WeakTotalColoring.DependencyClassConcentration

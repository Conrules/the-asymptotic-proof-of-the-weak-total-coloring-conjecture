import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import WeakTotalColoringMathlib.RationalRealProbability
import WeakTotalColoring.Options

namespace WeakTotalColoring.FiniteProbability

open scoped Classical BigOperators
noncomputable section

universe u v

theorem uniformFin_mass_card (n : Nat) (positive : 0 < n) (event : Fin n → Prop) :
    (uniformFin n positive).toReal.mass event = ((Finset.univ.filter event).card : ℝ) / n := by
  classical
  have eq : (fun x => decide (event x) = true) = event := by funext x; simp
  rw [← eq, mass_toReal]
  unfold mass expectation
  simp only [decide_eq_true_eq]
  change ((weightedSum (fun x => if event x then 1 else 0)
    ((List.finRange n).map fun a => (a, (n : ℚ)⁻¹)) : ℚ) : ℝ) = _
  have weighted (xs : List (Fin n)) :
      ((weightedSum (fun x => if event x then 1 else 0) (xs.map fun a => (a, (n : ℚ)⁻¹)) : ℚ) : ℝ) =
        ((xs.filter (fun x => decide (event x))).length : ℝ) * (n : ℝ)⁻¹ := by
    induction xs with
    | nil => simp [weightedSum]
    | cons x xs ih =>
      by_cases has : event x <;>
        simp [weightedSum, has, ih, add_mul, Rat.cast_inv, add_comm]
  rw [weighted, div_eq_mul_inv]
  congr 1

/-- The mass below a discrete threshold in the uniform priority grid. -/
theorem uniformFin_mass_initial (n : Nat) (positive : 0 < n) (m : Nat) (upper : m ≤ n) :
    (uniformFin n positive).toReal.mass (fun i => i.val < m) = (m : ℝ) / n := by
  rw [uniformFin_mass_card]
  let embed : Fin m ↪ Fin n := ⟨fun j => ⟨j.val, j.isLt.trans_le upper⟩,
    fun _ _ eq => Fin.ext (congrArg (fun x : Fin n => x.val) eq)⟩
  let p : Fin n → Prop := fun i => i.val < m
  let dec : DecidablePred p := fun _ => Classical.propDecidable _
  have inFilter (i : Fin n) : i ∈ @Finset.filter _ p dec Finset.univ ↔ i.val < m := by
    rw [@Finset.mem_filter _ p dec]
    simp [p]
  have eq : @Finset.filter _ p dec Finset.univ =
      (Finset.univ : Finset (Fin m)).map embed := by
    ext i
    constructor
    · intro h
      have lt := (inFilter i).mp h
      exact Finset.mem_map.mpr ⟨⟨i.val, lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro h
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
      exact (inFilter _).mpr j.isLt
  rw [eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem real_mass_true (P : FiniteProbability A) :
    P.toReal.mass (fun _ => True) = 1 := by
  simp [RealFiniteProbability.mass]

theorem real_mass_false (P : FiniteProbability A) :
    P.toReal.mass (fun _ => False) = 0 := by
  simp [RealFiniteProbability.mass]

theorem real_mass_compl (P : FiniteProbability A) (event : A → Prop) :
    P.toReal.mass (fun x => ¬ event x) = 1 - P.toReal.mass event := by
  classical
  rw [← show (fun x => (!decide (event x)) = true) = (fun x => ¬ event x) by
    funext x; simp, mass_toReal, ← show (fun x => decide (event x) = true) = event by
    funext x; simp, mass_toReal, mass_not]
  push_cast
  simp

theorem real_mass_as_rat {A : Type u} (P : FiniteProbability A) (e : A → Prop) :
    P.toReal.mass e = (P.mass (fun x => decide (e x)) : ℝ) := by
  have eq : (fun x => decide (e x) = true) = e := by funext x; simp
  exact (congrArg P.toReal.mass eq.symm).trans (mass_toReal P _)

theorem real_mass_product_and {A : Type u} {B : Type v} (P : FiniteProbability A) (Q : FiniteProbability B)
    (a : A → Prop) (b : B → Prop) :
    (P.product Q).toReal.mass (fun x => a x.1 ∧ b x.2) = P.toReal.mass a * Q.toReal.mass b := by
  classical
  have predicate : (fun x : A × B => (decide (a x.1) && decide (b x.2)) = true) =
      fun x => a x.1 ∧ b x.2 := by
    funext x
    simp
  rw [← predicate, mass_toReal]
  rw [real_mass_as_rat P a, real_mass_as_rat Q b, ← Rat.cast_mul]
  apply congrArg (fun q : ℚ => (q : ℝ))
  rw [mass_product]
  have row (x : A) : Q.mass (fun y => decide (a x) && decide (b y)) =
      (if a x then 1 else 0) * Q.mass (fun y => decide (b y)) := by
    by_cases h : a x <;> simp [h, mass_const]
  simp_rw [row]
  rw [expectation_mul_right]
  congr 1
  simpa only [decide_eq_true_eq] using expectation_indicator P (fun x => decide (a x))


/-- For an event with at most one eligible index, its mass is either one
point mass or zero according to whether the index exists. -/
theorem uniformFin_mass_unique (n : Nat) (positive : 0 < n) (event : Fin n → Prop)
    (unique : ∀ i j, event i → event j → i = j) :
    (uniformFin n positive).toReal.mass event = (if ∃ i, event i then 1 else 0) / (n : ℝ) := by
  rw [uniformFin_mass_card]
  by_cases h : ∃ i, event i
  · obtain ⟨i, hi⟩ := h
    have eq : Finset.univ.filter event = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => unique j i hj hi, fun eq => eq.symm ▸ hi⟩
    simp [eq, show ∃ j, event j from ⟨i, hi⟩]
  · have no (i : Fin n) : ¬ event i := fun hi => h ⟨i, hi⟩
    simp [no]

/-- The mass of two pointwise disjoint events is additive. -/
theorem real_mass_disjoint_add {A : Type u} (P : RealFiniteProbability A) (p q : A → Prop)
    (disjoint : ∀ x, p x → q x → False) :
    P.mass (fun x => p x ∨ q x) = P.mass p + P.mass q := by
  have eq : (fun x => @ite ℝ (p x ∨ q x) (Classical.propDecidable _) 1 0) =
      fun x => (@ite ℝ (p x) (Classical.propDecidable _) 1 0) + (@ite ℝ (q x) (Classical.propDecidable _) 1 0) := by
    funext x
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq, disjoint x]
  unfold RealFiniteProbability.mass
  rw [eq, RealFiniteProbability.expectation_add]

/-- Mutually exclusive events on a finite index set have mass equal to
the sum of the individual masses. -/
theorem real_mass_union_unique {A : Type u} {I : Type v} (P : RealFiniteProbability A)
    (indices : Finset I) (event : I → A → Prop)
    (unique : ∀ x i j, i ∈ indices → j ∈ indices → event i x → event j x → i = j) :
    P.mass (fun x => ∃ i ∈ indices, event i x) = ∑ i ∈ indices, P.mass (event i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [RealFiniteProbability.mass]
  | @insert i tail away ih =>
    have subset : ∀ x j k, j ∈ tail → k ∈ tail → event j x → event k x → j = k := by
      intro x j k hj hk ej ek
      exact unique x j k (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) ej ek
    have disjoint : ∀ x, event i x → (∃ j ∈ tail, event j x) → False := by
      rintro x ei ⟨j, hj, ej⟩
      have eq := unique x i j (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) ei ej
      exact away (eq.symm ▸ hj)
    have layout : (fun x => ∃ j ∈ insert i tail, event j x) =
        fun x => event i x ∨ ∃ j ∈ tail, event j x := by
      funext x
      apply propext
      simp only [Finset.mem_insert]
      aesop
    rw [layout, real_mass_disjoint_add P _ _ disjoint, Finset.sum_insert away, ih subset]

end

end WeakTotalColoring.FiniteProbability


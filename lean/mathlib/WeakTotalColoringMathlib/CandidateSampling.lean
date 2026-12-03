import WeakTotalColoring.MainOperationSampling
import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical BigOperators

namespace FiniteProbability

private theorem expectation_independentTrials_toReal {m : ℕ} {domain : Fin m → Type u}
    (trials : (i : Fin m) → FiniteProbability (domain i)) (f : ((i : Fin m) → domain i) → ℝ) :
    (independentTrials trials).toReal.expectation f =
      (RealFiniteProbability.independentTrials (fun i => (trials i).toReal)).expectation f := by
  induction m with
  | zero => simp [independentTrials, RealFiniteProbability.independentTrials]
  | succ m ih =>
    rw [expectation_toReal_independentTrials_succ, RealFiniteProbability.expectation_independentTrials_succ]
    simp_rw [ih]

theorem expectation_toReal_product {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (f : A × B → ℝ) :
    (P.product Q).toReal.expectation f = P.toReal.expectation (fun a => Q.toReal.expectation (fun b => f (a,b))) := by
  unfold product
  rw [toReal_bind, RealFiniteProbability.expectation_bind]
  simp only [toReal_map, RealFiniteProbability.expectation_map]

private theorem real_mass_as_decide {A : Type u} (P : FiniteProbability A) (event : A → Prop) :
    P.toReal.mass event = (P.mass (fun a => decide (event a)) : ℝ) := by
  rw [← mass_toReal]
  congr 1
  funext a
  simp

private theorem real_product_mass_rectangle {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (f : A → Prop) (g : B → Prop) :
    (P.product Q).toReal.mass (fun x => f x.1 ∧ g x.2) = P.toReal.mass f * Q.toReal.mass g := by
  rw [real_mass_as_decide, real_mass_as_decide, real_mass_as_decide]
  have h : (fun x : A × B => @decide (f x.1 ∧ g x.2) (Classical.propDecidable _)) =
      fun x => decide (f x.1) && decide (g x.2) := by
    funext x
    by_cases h₁ : f x.1 <;> by_cases h₂ : g x.2 <;> simp [h₁, h₂]
  rw [h, mass_product_and P Q (fun x => decide (f x)) (fun x => decide (g x)), Rat.cast_mul]

/-- Read an independent bit vector as two consecutive groups of bits. -/
def splitBits {a b : ℕ} (bits : Fin (a + b) → Bool) : (Fin a → Bool) × (Fin b → Bool) :=
  (fun i => bits (Fin.castAdd b i), fun i => bits (Fin.natAdd a i))

private theorem splitBits_addCases {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    splitBits (Fin.addCases x y) = (x, y) := by
  apply Prod.ext <;> funext i <;> simp [splitBits]

private theorem trials_atom_mass {m : ℕ} (trials : Fin m → FiniteProbability Bool) (x : Fin m → Bool) :
    (independentTrials trials).toReal.mass (fun y => y = x) = ∏ i, (trials i).toReal.mass (fun b => b = x i) := by
  have h : (fun y => y = x) = fun y => ∀ i, y i = x i := by
    funext y
    exact propext ⟨fun e => congrFun e, fun e => funext e⟩
  rw [h]
  calc
    _ = (RealFiniteProbability.independentTrials (fun i => (trials i).toReal)).mass (fun y => ∀ i, y i = x i) :=
      expectation_independentTrials_toReal trials
        (fun y => @ite ℝ (∀ i, y i = x i) (Classical.propDecidable _) 1 0)
    _ = _ := RealFiniteProbability.mass_all_coordinates (fun i => (trials i).toReal) (fun i a => a = x i)

private theorem split_bits_atom_mass {a b : ℕ} (left : Fin a → FiniteProbability Bool)
    (right : Fin b → FiniteProbability Bool) (x : (Fin a → Bool) × (Fin b → Bool)) :
    ((independentTrials (Fin.addCases left right)).toReal.map splitBits).mass (fun y => y = x) =
      ((independentTrials left).product (independentTrials right)).toReal.mass (fun y => y = x) := by
  rcases x with ⟨l,r⟩
  rw [RealFiniteProbability.mass_map]
  have hLeft : (fun y => splitBits y = (l,r)) = fun y => y = Fin.addCases l r := by
    funext y
    apply propext
    constructor
    · intro h
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [splitBits] using congrArg (fun p : (Fin a → Bool) × (Fin b → Bool) => p.1 j) h
      · simpa [splitBits] using congrArg (fun p : (Fin a → Bool) × (Fin b → Bool) => p.2 j) h
    · intro h
      rw [h, splitBits_addCases]
  have hRight : (fun y : (Fin a → Bool) × (Fin b → Bool) => y = (l,r)) =
      fun y => y.1 = l ∧ y.2 = r := by
    funext y
    cases y
    simp
  rw [hLeft, hRight, real_product_mass_rectangle (independentTrials left) (independentTrials right)
    (fun x => x = l) (fun x => x = r)]
  rw [trials_atom_mass (Fin.addCases left right) (Fin.addCases l r), trials_atom_mass left l,
    trials_atom_mass right r, Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

private theorem expectation_eq_of_atoms {A : Type u} [Fintype A]
    (P Q : RealFiniteProbability A) (h : ∀ x, P.mass (fun y => y = x) = Q.mass (fun y => y = x))
    (f : A → ℝ) : P.expectation f = Q.expectation f := by
  have hExpansion (L : RealFiniteProbability A) :
      L.expectation f = ∑ x, f x * L.mass (fun y => y = x) := by
    let g (x y : A) := f x * (if y = x then 1 else 0)
    have hFn : f = fun y => ∑ x, g x y := by
      funext y
      symm
      rw [Finset.sum_eq_single y]
      · simp [g]
      · intro x _ hne
        simp [g, Ne.symm hne]
      · simp
    have hLinear (s : Finset A) : L.expectation (fun y => ∑ x ∈ s, g x y) = ∑ x ∈ s, L.expectation (g x) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp only [Finset.sum_insert hi, RealFiniteProbability.expectation_add, ih]
    conv_lhs => rw [hFn]
    rw [hLinear]
    apply Finset.sum_congr rfl
    intro x _
    exact L.expectation_mul _ _
  rw [hExpansion P, hExpansion Q]
  exact Finset.sum_congr rfl (fun x _ => by rw [h x])

/-- Splitting a product of consecutive coordinates gives the product of the block laws. -/
theorem expectation_splitBits {a b : ℕ} (left : Fin a → FiniteProbability Bool)
    (right : Fin b → FiniteProbability Bool) (f : (Fin a → Bool) × (Fin b → Bool) → ℝ) :
    (independentTrials (Fin.addCases left right)).toReal.expectation (f ∘ splitBits) =
      ((independentTrials left).product (independentTrials right)).toReal.expectation f := by
  calc
    _ = ((independentTrials (Fin.addCases left right)).toReal.map splitBits).expectation f :=
      (RealFiniteProbability.expectation_map _ (@splitBits a b) f).symm
    _ = _ := expectation_eq_of_atoms _ _ (split_bits_atom_mass left right) f

/-- A finite permission mask succeeds with the product of the coordinate masses. -/
theorem permissionMask_mass_toReal_eq_product {a : ℕ} (trials : Fin a → FiniteProbability Bool)
    (mask : PermissionMask.Mask a) :
    ((independentTrials trials).mass (PermissionMask.event mask) : ℝ) =
      ∏ i, ((trials i).mass (PermissionMask.test (mask i)) : ℝ) := by
  let condition (i : Fin a) (b : Bool) := PermissionMask.test (mask i) b = true
  rw [← mass_toReal]
  have hEvent : (fun x => PermissionMask.event mask x = true) = fun x => ∀ i, condition i (x i) := by
    funext x
    exact propext (rectangle_eq_true _ _)
  rw [hEvent]
  calc
    _ = (RealFiniteProbability.independentTrials (fun i => (trials i).toReal)).mass
          (fun x => ∀ i, condition i (x i)) :=
        expectation_independentTrials_toReal trials
          (fun x => @ite ℝ (∀ i, condition i (x i)) (Classical.propDecidable _) 1 0)
    _ = ∏ i, (trials i).toReal.mass (condition i) :=
      RealFiniteProbability.mass_all_coordinates (fun i => (trials i).toReal) condition
    _ = _ := Finset.prod_congr rfl (fun i _ => mass_toReal (trials i) (PermissionMask.test (mask i)))

end FiniteProbability

namespace MainOperationExperiment

open FiniteProbability

variable {a n : ℕ} {Label : Type u}
variable (d : MainOperationExperiment n Label (Fin a → Bool))

abbrev SamplingBits (a n : ℕ) := Fin (a + (n + n)) → Bool

def ambientIndex (a n : ℕ) (i : Fin a) : Fin (a + (n + n)) := Fin.castAdd (n + n) i

def proposalIndex (a n : ℕ) (i : Fin n) : Fin (a + (n + n)) := Fin.natAdd a (Fin.castAdd n i)

def acceptanceIndex (a n : ℕ) (i : Fin n) : Fin (a + (n + n)) := Fin.natAdd a (Fin.natAdd n i)

/-- Read the ambient trials, proposals and independent acceptance trials in their original groups. -/
def decodeBits (bits : SamplingBits a n) : Outcomes (Fin a → Bool) n :=
  ((fun i => bits (ambientIndex a n i), fun i => bits (proposalIndex a n i)),
    fun i => bits (acceptanceIndex a n i))

def flatTrials (ambient : Fin a → FiniteProbability Bool) {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) : Fin (a + (n + n)) → FiniteProbability Bool :=
  Fin.addCases ambient (Fin.addCases d.proposalTrial (d.acceptanceTrial nonneg small))

/-- One indexed product realizes the three independent groups used to retain operations. -/
theorem expectation_flatTrials (ambient : Fin a → FiniteProbability Bool)
    (ambientLaw : d.ambient = independentTrials ambient) {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (g : Outcomes (Fin a → Bool) n → ℝ) :
    (independentTrials (d.flatTrials ambient nonneg small)).toReal.expectation (g ∘ decodeBits) =
      (d.retentionLaw nonneg small).toReal.expectation g := by
  let q : Fin (n + n) → FiniteProbability Bool := Fin.addCases d.proposalTrial (d.acceptanceTrial nonneg small)
  let f : (Fin a → Bool) × (Fin (n + n) → Bool) → ℝ := fun x =>
    g ((x.1, (splitBits x.2).1), (splitBits x.2).2)
  change (independentTrials (Fin.addCases ambient q)).toReal.expectation (f ∘ splitBits) = _
  rw [expectation_splitBits, expectation_toReal_product, retentionLaw, expectation_toReal_product,
    attemptLaw, expectation_toReal_product, ambientLaw, proposalLaw]
  apply congrArg (independentTrials ambient).toReal.expectation
  funext x
  change (independentTrials q).toReal.expectation ((fun z => g ((x, z.1), z.2)) ∘ splitBits) = _
  rw [expectation_splitBits, expectation_toReal_product]

end MainOperationExperiment

end
end WeakTotalColoring

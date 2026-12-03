import WeakTotalColoringMathlib.FiniteResampling

namespace WeakTotalColoring.FiniteProbability

universe u

/-- A dependent family with all coordinates of the first experiment
followed by all coordinates of the second experiment. -/
def concatenatedDomain {b : Nat} :
    {a : Nat} → (Fin a → Type u) → (Fin b → Type u) → Fin (b + a) → Type u
  | 0, _, B => B
  | _ + 1, A, B => Fin.cases (A 0) (concatenatedDomain (fun i => A i.succ) B)

def concatenatedTrials {b : Nat} {B : Fin b → Type u} (Q : (i : Fin b) → FiniteProbability (B i)) :
    {a : Nat} → {A : Fin a → Type u} →
      ((i : Fin a) → FiniteProbability (A i)) →
        (i : Fin (b+a)) → FiniteProbability (concatenatedDomain A B i)
  | 0, _, _, i => Q i
  | _ + 1, A, P, i =>
    Fin.cases (motive := fun j => FiniteProbability (concatenatedDomain A B j))
      (P 0) (concatenatedTrials Q (fun j => P j.succ)) i

def concatenatedLeft {b : Nat} {B : Fin b → Type u} :
    {a : Nat} → {A : Fin a → Type u} → ((i : Fin (b+a)) → concatenatedDomain A B i) →
      (i : Fin a) → A i
  | 0, _, _, i => i.elim0
  | _ + 1, A, ω, i => Fin.cases (motive := A) (ω 0) (concatenatedLeft (fun j => ω j.succ)) i

def concatenatedRight {b : Nat} {B : Fin b → Type u} :
    {a : Nat} → {A : Fin a → Type u} → ((i : Fin (b+a)) → concatenatedDomain A B i) →
      (i : Fin b) → B i
  | 0, _, ω => ω
  | _ + 1, _, ω => concatenatedRight (fun j => ω j.succ)

@[simp] theorem concatenatedTrials_zero {a b : Nat} {A : Fin (a+1) → Type u} {B : Fin b → Type u}
    (P : (i : Fin (a+1)) → FiniteProbability (A i))
    (Q : (i : Fin b) → FiniteProbability (B i)) :
    concatenatedTrials Q P 0 = P 0 := rfl

@[simp] theorem concatenatedTrials_succ {a b : Nat} {A : Fin (a+1) → Type u} {B : Fin b → Type u}
    (P : (i : Fin (a+1)) → FiniteProbability (A i))
    (Q : (i : Fin b) → FiniteProbability (B i)) (i : Fin (b+a)) :
    concatenatedTrials Q P i.succ = concatenatedTrials Q (fun j => P j.succ) i := rfl

/-- Splitting one independent trial vector into its consecutive
blocks gives the product of the two experiments. -/
theorem expectation_concatenatedTrials {a b : Nat} {A : Fin a → Type u} {B : Fin b → Type u}
    (P : (i : Fin a) → FiniteProbability (A i))
    (Q : (i : Fin b) → FiniteProbability (B i))
    (f : ((i : Fin a) → A i) → ((i : Fin b) → B i) → Rat) :
    (independentTrials (concatenatedTrials Q P)).expectation
      (fun ω => f (concatenatedLeft ω) (concatenatedRight ω)) =
      (independentTrials P).expectation
        (fun left => (independentTrials Q).expectation (f left)) := by
  induction a with
  | zero =>
    change (independentTrials Q).expectation (fun ω => f (fun i => i.elim0) ω) =
      (point (fun i : Fin 0 => i.elim0)).expectation
        (fun left => (independentTrials Q).expectation (f left))
    rw [expectation_point]
  | succ a ih =>
    rw [expectation_independentTrials_succ, expectation_independentTrials_succ]
    simp only [concatenatedTrials_zero, concatenatedTrials_succ]
    apply congrArg (P 0).expectation
    funext head
    simp only [concatenatedLeft, concatenatedRight, Fin.cases_zero, Fin.cases_succ]
    exact ih (fun j => P j.succ) (fun left => f (Fin.cases head left))

/-- The position of a coordinate from the first experiment in the
combined experiment. -/
def concatenatedLeftIndex (b : Nat) : {a : Nat} → Fin a → Fin (b+a)
  | 0, i => i.elim0
  | _+1, i => Fin.cases 0 (fun j => (concatenatedLeftIndex b j).succ) i

/-- The position of a coordinate from the second experiment in the
combined experiment. -/
def concatenatedRightIndex {b : Nat} (i : Fin b) : (a : Nat) → Fin (b+a)
  | 0 => i
  | a+1 => (concatenatedRightIndex i a).succ

def splitConcatenatedIndex (b : Nat) : {a : Nat} → Fin (b+a) → Fin a ⊕ Fin b
  | 0, k => .inr k
  | _+1, k => Fin.cases (.inl 0) (fun j =>
      match splitConcatenatedIndex b j with
      | .inl i => .inl i.succ
      | .inr i => .inr i) k

@[simp] theorem splitConcatenated_left {a b : Nat} (i : Fin a) :
    splitConcatenatedIndex b (concatenatedLeftIndex b i) = .inl i := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [concatenatedLeftIndex, splitConcatenatedIndex, Fin.cases_succ, ih]

@[simp] theorem splitConcatenated_right {b : Nat} (i : Fin b) (a : Nat) :
    splitConcatenatedIndex b (concatenatedRightIndex i a) = .inr i := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [concatenatedRightIndex, splitConcatenatedIndex, Fin.cases_succ, ih]

theorem concatenatedLeft_type {a b : Nat} (A : Fin a → Type u) (B : Fin b → Type u) (i : Fin a) :
    concatenatedDomain A B (concatenatedLeftIndex b i) = A i := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => A j.succ) i

theorem concatenatedRight_type {a b : Nat} (A : Fin a → Type u) (B : Fin b → Type u) (i : Fin b) :
    concatenatedDomain A B (concatenatedRightIndex i a) = B i := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih (fun j => A j.succ)

theorem concatenatedLeft_val {a b : Nat} {A : Fin a → Type u} {B : Fin b → Type u}
    (ω : (i : Fin (b+a)) → concatenatedDomain A B i) (i : Fin a) :
    concatenatedLeft ω i = cast (concatenatedLeft_type A B i) (ω (concatenatedLeftIndex b i)) := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => ω j.succ) i

theorem concatenatedRight_val {a b : Nat} {A : Fin a → Type u} {B : Fin b → Type u}
    (ω : (i : Fin (b+a)) → concatenatedDomain A B i) (i : Fin b) :
    concatenatedRight ω i = cast (concatenatedRight_type A B i) (ω (concatenatedRightIndex i a)) := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih (fun j => ω j.succ)

theorem concatenatedLeftIndex_injective (a b : Nat) :
    Function.Injective (@concatenatedLeftIndex b a) := by
  induction a with
  | zero => intro i; exact i.elim0
  | succ a ih =>
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim (Fin.succ_ne_zero _ eq.symm)
    · exact False.elim (Fin.succ_ne_zero _ eq)
    · exact congrArg Fin.succ (ih (Fin.succ_inj.mp eq))

theorem concatenatedRightIndex_injective (a b : Nat) :
    Function.Injective (fun i : Fin b => concatenatedRightIndex i a) := by
  induction a with
  | zero => exact fun _ _ eq => eq
  | succ a ih => exact fun _ _ eq => ih (Fin.succ_inj.mp eq)

theorem concatenated_indices_disjoint {a b : Nat} (i : Fin a) (j : Fin b) :
    concatenatedLeftIndex b i ≠ concatenatedRightIndex j a := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    cases i using Fin.cases with
    | zero => exact Ne.symm (Fin.succ_ne_zero _)
    | succ i => exact fun eq => ih i (Fin.succ_inj.mp eq)

theorem concatenated_index_cases {a b : Nat} (k : Fin (b+a)) :
    (∃ i : Fin a, concatenatedLeftIndex b i = k) ∨
      (∃ j : Fin b, concatenatedRightIndex j a = k) := by
  induction a with
  | zero => exact Or.inr ⟨k,rfl⟩
  | succ a ih =>
    cases k using Fin.cases with
    | zero => exact Or.inl ⟨0,rfl⟩
    | succ k =>
      rcases ih k with ⟨i,eq⟩ | ⟨j,eq⟩
      · exact Or.inl ⟨i.succ, congrArg Fin.succ eq⟩
      · exact Or.inr ⟨j, congrArg Fin.succ eq⟩

theorem mass_concatenatedLeft {a b : Nat} {A : Fin a → Type u} {B : Fin b → Type u}
    (P : (i : Fin a) → FiniteProbability (A i))
    (Q : (i : Fin b) → FiniteProbability (B i)) (i : Fin a) (test : A i → Bool) :
    (concatenatedTrials Q P (concatenatedLeftIndex b i)).mass
      (fun x => test (cast (concatenatedLeft_type A B i) x)) = (P i).mass test := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => P j.succ) i test

theorem mass_concatenatedRight {a b : Nat} {A : Fin a → Type u} {B : Fin b → Type u}
    (P : (i : Fin a) → FiniteProbability (A i))
    (Q : (i : Fin b) → FiniteProbability (B i)) (i : Fin b) (test : B i → Bool) :
    (concatenatedTrials Q P (concatenatedRightIndex i a)).mass
      (fun x => test (cast (concatenatedRight_type A B i) x)) = (Q i).mass test := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih (fun j => P j.succ)

end WeakTotalColoring.FiniteProbability


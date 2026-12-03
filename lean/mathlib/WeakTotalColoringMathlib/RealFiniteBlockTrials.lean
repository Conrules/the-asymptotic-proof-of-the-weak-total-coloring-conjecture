import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.RealFiniteProbability

open scoped BigOperators Classical

noncomputable section

universe u v w

variable {I : Type u} {J : Type v} {A B : Type w}

theorem mass_congr_event {Ω : Type*} (P : RealFiniteProbability Ω) {a b : Ω → Prop}
    (h : ∀ x, a x ↔ b x) : P.mass a = P.mass b := by
  apply le_antisymm
  · exact P.mass_mono_of_event_imp (fun x => (h x).mp)
  · exact P.mass_mono_of_event_imp (fun x => (h x).mpr)

/-- Independent draws from two finite laws. -/
def independentPair (P : RealFiniteProbability A) (Q : RealFiniteProbability B) :
    RealFiniteProbability (A × B) :=
  P.bind fun a => Q.map fun b => (a, b)

theorem expectation_independentPair (P : RealFiniteProbability A) (Q : RealFiniteProbability B)
    (f : A × B → ℝ) :
    (independentPair P Q).expectation f = P.expectation (fun a => Q.expectation fun b => f (a,b)) := by
  simp [independentPair, expectation_bind]

theorem mass_independentPair_bind (P : RealFiniteProbability A) (Q : RealFiniteProbability B)
    (event : A × B → Prop) :
    (independentPair P Q).mass event = P.expectation (fun a => Q.mass fun b => event (a,b)) := by
  simp [independentPair, mass, expectation_bind]

theorem mass_independentPair (P : RealFiniteProbability A) (Q : RealFiniteProbability B)
    (a : A → Prop) (b : B → Prop) :
    (independentPair P Q).mass (fun z => a z.1 ∧ b z.2) = P.mass a * Q.mass b := by
  rw [mass_independentPair_bind, mul_comm]
  change P.expectation (fun x => Q.mass (fun y => a x ∧ b y)) =
    Q.mass b * P.expectation (fun x => if a x then 1 else 0)
  rw [← expectation_mul]
  congr 1
  funext x
  by_cases hx : a x
  · rw [if_pos hx]
    simp [hx]
  · rw [if_neg hx]
    simp [hx]

theorem mass_independentPair_fst (P : RealFiniteProbability A) (Q : RealFiniteProbability B)
    (a : A → Prop) : (independentPair P Q).mass (fun z => a z.1) = P.mass a := by
  simpa using mass_independentPair P Q a (fun _ => True)

/-- A product law indexed by an arbitrary finite set. -/
def finiteTrials [Fintype I] {X : I → Type w}
    (P : (i : I) → RealFiniteProbability (X i)) : RealFiniteProbability ((i : I) → X i) :=
  let e := (Fintype.equivFin I).symm
  (independentTrials fun i => P (e i)).map (Equiv.piCongrLeft X e)

theorem mass_finiteTrials_all [Fintype I] {X : I → Type w}
    (P : (i : I) → RealFiniteProbability (X i)) (event : (i : I) → X i → Prop) :
    (finiteTrials P).mass (fun x => ∀ i, event i (x i)) = ∏ i, (P i).mass (event i) := by
  let e := (Fintype.equivFin I).symm
  unfold finiteTrials
  rw [mass_map]
  change (independentTrials fun i => P (e i)).mass (fun x => ∀ i, event i ((Equiv.piCongrLeft X e) x i)) = _
  have atIndex (x : (i : Fin (Fintype.card I)) → X (e i)) (i : Fin (Fintype.card I)) :
      (Equiv.piCongrLeft X e) x (e i) = x i := by simp
  calc
    _ = (independentTrials fun i => P (e i)).mass (fun x => ∀ j, event (e j) (x j)) := by
      apply mass_congr_event
      intro x
      constructor
      · intro h j
        simpa [atIndex] using h (e j)
      · intro h i
        obtain ⟨j, rfl⟩ := e.surjective i
        simpa [atIndex] using h j
    _ = ∏ j, (P (e j)).mass (event (e j)) := mass_all_coordinates _ _
    _ = _ := e.prod_comp (fun i => (P i).mass (event i))

theorem mass_finiteTrials_eq_independentTrials {n : Nat} {X : Fin n → Type w}
    [∀ i, Fintype (X i)] (P : (i : Fin n) → RealFiniteProbability (X i))
    (event : ((i : Fin n) → X i) → Prop) :
    (finiteTrials P).mass event = (independentTrials P).mass event := by
  apply mass_eq_of_point_masses
  intro x
  have heq : (fun y : (i : Fin n) → X i => y = x) = (fun y => ∀ i, y i = x i) := by
    funext y
    exact propext ⟨fun h i => congrFun h i, funext⟩
  rw [heq, mass_finiteTrials_all P (fun i value => value = x i),
    mass_all_coordinates P (fun i value => value = x i)]

theorem mass_finiteTrials_map_each [Fintype I] {X Y : I → Type w} [∀ i, Fintype (Y i)]
    (P : (i : I) → RealFiniteProbability (X i)) (f : (i : I) → X i → Y i)
    (event : ((i : I) → Y i) → Prop) :
    (finiteTrials P).mass (fun x => event (fun i => f i (x i))) =
      (finiteTrials fun i => (P i).map (f i)).mass event := by
  rw [← mass_map (finiteTrials P)]
  apply mass_eq_of_point_masses
  intro x
  rw [mass_map]
  have heq (y : (i : I) → Y i) : y = x ↔ ∀ i, y i = x i :=
    ⟨fun h i => congrFun h i, funext⟩
  have rhs := mass_finiteTrials_all (fun i => (P i).map (f i)) (fun i y => y = x i)
  calc
    _ = (finiteTrials P).mass (fun y => ∀ i, f i (y i) = x i) :=
      mass_congr_event _ (fun y => heq (fun i => f i (y i)))
    _ = ∏ i, (P i).mass (fun y => f i y = x i) :=
      mass_finiteTrials_all P (fun i y => f i y = x i)
    _ = ∏ i, ((P i).map (f i)).mass (fun y => y = x i) := by simp only [mass_map]
    _ = _ := rhs.symm.trans (mass_congr_event _ (fun y => (heq y).symm))

/-- Grouping a product draw by an arbitrary function leaves the assembled
law unchanged. Fibers may be empty. -/
theorem mass_finiteTrials_group [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    (key : I → J) (P : I → RealFiniteProbability A) (event : (I → A) → Prop) :
    (finiteTrials fun j : J => finiteTrials (fun i : {i // key i = j} => P i.val)).mass
      (fun block => event (fun i => block (key i) ⟨i,rfl⟩)) =
        (finiteTrials P).mass event := by
  let Q := finiteTrials fun j : J => finiteTrials (fun i : {i // key i = j} => P i.val)
  let assemble := fun (block : (j : J) → {i // key i = j} → A) i => block (key i) ⟨i,rfl⟩
  change Q.mass (fun block => event (assemble block)) = _
  rw [← mass_map Q assemble event]
  apply mass_eq_of_point_masses
  intro x
  rw [mass_map]
  have grouped : (fun block => assemble block = x) =
      (fun block => ∀ (j : J) (i : {i // key i = j}), block j i = x i.val) := by
    funext block
    apply propext
    constructor
    · intro eq j i
      obtain ⟨i,rfl⟩ := i
      exact congrFun eq i
    · intro all
      exact funext fun i => all (key i) ⟨i,rfl⟩
  have plain : (fun y : I → A => y = x) = (fun y => ∀ i, y i = x i) := by
    funext y
    exact propext ⟨fun h i => congrFun h i, funext⟩
  rw [grouped, plain]
  let blocks := fun j : J => finiteTrials (fun i : {i // key i = j} => P i.val)
  calc
    _ = ∏ j, (blocks j).mass (fun block => ∀ i : {i // key i = j}, block i = x i.val) :=
      mass_finiteTrials_all blocks (fun j block => ∀ i : {i // key i = j}, block i = x i.val)
    _ = ∏ j : J, ∏ i : {i // key i = j}, (P i.val).mass (fun a => a = x i.val) := by
      apply Finset.prod_congr rfl
      intro j _
      exact mass_finiteTrials_all (fun i : {i // key i = j} => P i.val) (fun i a => a = x i.val)
    _ = ∏ i : I, (P i).mass (fun a => a = x i) := by
      let f := fun (t : Sigma fun j : J => {i // key i = j}) => (P t.2.val).mass (fun a => a = x t.2.val)
      exact (Fintype.prod_sigma f).symm.trans ((Equiv.sigmaFiberEquiv key).prod_comp
        (fun i => (P i).mass (fun a => a = x i)))
    _ = _ := (mass_finiteTrials_all P (fun i a => a = x i)).symm

theorem mass_finiteTrials_coordinate [Fintype I] {X : I → Type w}
    (P : (i : I) → RealFiniteProbability (X i)) (i : I) (event : X i → Prop) :
    (finiteTrials P).mass (fun x => event (x i)) = (P i).mass event := by
  let test := fun (j : I) (v : X j) => ∀ e : j = i, event (e ▸ v)
  have heq : (fun x : (i : I) → X i => event (x i)) = (fun x => ∀ j, test j (x j)) := by
    funext x
    apply propext
    exact ⟨fun h j e => by subst j; exact h, fun h => h i rfl⟩
  rw [heq, mass_finiteTrials_all]
  have each (j : I) : (P j).mass (test j) = if h : j = i then (P i).mass event else 1 := by
    by_cases h : j = i
    · subst j
      simp [test]
    · simp [test, h]
  simp_rw [each]
  simp [Finset.prod_ite_eq']

theorem mass_finiteTrials_coordinates [Fintype I] {X : I → Type w}
    (P : (i : I) → RealFiniteProbability (X i)) {i j : I} (different : i ≠ j)
    (left : X i → Prop) (right : X j → Prop) :
    (finiteTrials P).mass (fun x => left (x i) ∧ right (x j)) =
      (P i).mass left * (P j).mass right := by
  let test := fun (k : I) (v : X k) => (∀ e : k = i, left (e ▸ v)) ∧ (∀ e : k = j, right (e ▸ v))
  have heq : (fun x : (i : I) → X i => left (x i) ∧ right (x j)) =
      (fun x => ∀ k, test k (x k)) := by
    funext x
    apply propext
    constructor
    · intro h k
      exact ⟨fun e => by subst k; exact h.1, fun e => by subst k; exact h.2⟩
    · intro h
      exact ⟨(h i).1 rfl, (h j).2 rfl⟩
  rw [heq, mass_finiteTrials_all]
  have each (k : I) : (P k).mass (test k) =
      (if k = i then (P i).mass left else 1) * (if k = j then (P j).mass right else 1) := by
    by_cases hi : k = i
    · subst k
      simp [test, different]
    · by_cases hj : k = j
      · subst k
        simp [test, different.symm]
      · simp [test, hi, hj]
  simp_rw [each]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

theorem mass_finiteTrials_coordinate_pair [Fintype I] [Fintype A]
    (P : I → RealFiniteProbability A) {i j : I} (different : i ≠ j) (event : A × A → Prop) :
    (finiteTrials P).mass (fun x => event (x i,x j)) =
      (independentPair (P i) (P j)).mass event := by
  rw [← mass_map (finiteTrials P) (fun x => (x i,x j))]
  apply mass_eq_of_point_masses
  intro x
  rw [mass_map]
  have heq (a b : A) : (a,b) = x ↔ a = x.1 ∧ b = x.2 := by
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · intro h
      exact Prod.ext h.1 h.2
  calc
    _ = (finiteTrials P).mass (fun y => y i = x.1 ∧ y j = x.2) :=
      mass_congr_event _ (fun y => heq (y i) (y j))
    _ = (P i).mass (fun a => a = x.1) * (P j).mass (fun b => b = x.2) :=
      mass_finiteTrials_coordinates P different (fun a => a = x.1) (fun b => b = x.2)
    _ = (independentPair (P i) (P j)).mass (fun y => y.1 = x.1 ∧ y.2 = x.2) :=
      (mass_independentPair _ _ _ _).symm
    _ = _ := mass_congr_event _ (fun y => (heq y.1 y.2).symm.trans (by simp))

theorem mass_finiteTrials_replace [Fintype I] {X : I → Type w} [∀ i, Fintype (X i)]
    (P Q : (i : I) → RealFiniteProbability (X i))
    (same : ∀ i (event : X i → Prop), (P i).mass event = (Q i).mass event)
    (event : ((i : I) → X i) → Prop) :
    (finiteTrials P).mass event = (finiteTrials Q).mass event := by
  apply mass_eq_of_point_masses
  intro x
  have heq : (fun y : (i : I) → X i => y = x) = (fun y => ∀ i, y i = x i) := by
    funext y
    exact propext ⟨fun h i => congrFun h i, funext⟩
  rw [heq, mass_finiteTrials_all P (fun i y => y = x i), mass_finiteTrials_all Q (fun i y => y = x i)]
  simp only [same]

theorem mass_finiteTrials_pairs [Fintype I] [Fintype A] [Fintype B]
    (P : I → RealFiniteProbability A) (Q : I → RealFiniteProbability B)
    (event : (I → A × B) → Prop) :
    (finiteTrials fun i => independentPair (P i) (Q i)).mass event =
      (independentPair (finiteTrials P) (finiteTrials Q)).mass
        (fun z => event (fun i => (z.1 i,z.2 i))) := by
  rw [← mass_map (independentPair (finiteTrials P) (finiteTrials Q)) (fun z i => (z.1 i,z.2 i))]
  apply mass_eq_of_point_masses
  intro x
  rw [mass_map]
  have leftEq : (fun y : I → A × B => y = x) = (fun y => ∀ i, (y i).1 = (x i).1 ∧ (y i).2 = (x i).2) := by
    funext y
    apply propext
    exact ⟨fun h i => by subst y; exact ⟨rfl,rfl⟩, fun h => funext fun i => Prod.ext (h i).1 (h i).2⟩
  have rightEq : (fun y : (I → A) × (I → B) => (fun i => (y.1 i, y.2 i)) = x) =
      (fun y => (∀ i, y.1 i = (x i).1) ∧ (∀ i, y.2 i = (x i).2)) := by
    funext y
    apply propext
    constructor
    · intro h
      exact ⟨fun i => congrArg Prod.fst (congrFun h i), fun i => congrArg Prod.snd (congrFun h i)⟩
    · intro h
      exact funext fun i => Prod.ext (h.1 i) (h.2 i)
  rw [leftEq, rightEq]
  let law := fun i : I => independentPair (P i) (Q i)
  let a := fun (i : I) (z : A) => z = (x i).1
  let b := fun (i : I) (z : B) => z = (x i).2
  rw [mass_finiteTrials_all law (fun i (y : A × B) => a i y.1 ∧ b i y.2)]
  calc
    _ = ∏ i, (P i).mass (a i) * (Q i).mass (b i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact mass_independentPair (P i) (Q i) (a i) (b i)
    _ = (∏ i, (P i).mass (a i)) * (∏ i, (Q i).mass (b i)) := Finset.prod_mul_distrib
    _ = (finiteTrials P).mass (fun y => ∀ i, a i (y i)) *
        (finiteTrials Q).mass (fun y => ∀ i, b i (y i)) := by
      rw [mass_finiteTrials_all P a, mass_finiteTrials_all Q b]
    _ = _ := (mass_independentPair (finiteTrials P) (finiteTrials Q)
      (fun y => ∀ i, a i (y i)) (fun y => ∀ i, b i (y i))).symm

end

end WeakTotalColoring.RealFiniteProbability

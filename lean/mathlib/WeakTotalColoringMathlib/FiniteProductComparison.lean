import WeakTotalColoringMathlib.FiniteConditionalFibers
import WeakTotalColoringMathlib.FiniteProbabilityProducts
import WeakTotalColoringMathlib.IndependentWeightedTail
import WeakTotalColoringMathlib.RealFiniteBlockTrials

namespace WeakTotalColoring.RealFiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u v

theorem expectation_eq_sum_points {Ω : Type u} [Fintype Ω] (P : RealFiniteProbability Ω) (f : Ω → ℝ) :
    P.expectation f = ∑ x : Ω, f x*P.mass (fun y => y = x) := by
  have layout : f = fun y => ∑ x : Ω, f x *
      (@ite ℝ (y = x) (Classical.propDecidable _) 1 0) := by
    funext y
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  calc
    _ = P.expectation (fun y => ∑ x : Ω, f x * (@ite ℝ (y = x) (Classical.propDecidable _) 1 0)) :=
      congrArg P.expectation layout
    _ = _ := by
      rw [expectation_finset_sum]
      simp only [expectation_mul, mass]

theorem expectation_abs_sub_le {Ω : Type u} (P : RealFiniteProbability Ω) (f g : Ω → ℝ) (δ : ℝ)
    (pointwise : P.AlmostSure (fun x => |f x-g x| ≤ δ)) :
    |P.expectation f-P.expectation g| ≤ δ := by
  have upper : P.expectation f ≤ P.expectation (fun x => g x+δ) :=
    P.expectation_mono_of_almostSure (pointwise.mono fun x h => by linarith only [(abs_le.mp h).2])
  have lower : P.expectation g ≤ P.expectation (fun x => f x+δ) :=
    P.expectation_mono_of_almostSure (pointwise.mono fun x h => by linarith only [(abs_le.mp h).1])
  simp only [expectation_add,expectation_const] at upper lower
  exact abs_le.mpr ⟨by linarith only [lower],by linarith only [upper]⟩

/-- Changing independent coordinate laws has additive error, provided
each coordinate comparison holds for every event in that coordinate. -/
theorem independentTrials_mass_abs_sub_le {n : ℕ} {A : Fin n → Type u}
    (P Q : (w : Fin n) → RealFiniteProbability (A w)) (δ : Fin n → ℝ)
    (site : ∀ w (test : A w → Prop), |(P w).mass test-(Q w).mass test| ≤ δ w)
    (event : ((w : Fin n) → A w) → Prop) :
    |(independentTrials P).mass event-(independentTrials Q).mass event| ≤ ∑ w, δ w := by
  induction n with
  | zero => simp [independentTrials]
  | succ n ih =>
    let L := independentTrials (fun i : Fin n => P i.succ)
    let R := independentTrials (fun i : Fin n => Q i.succ)
    let H (a : A 0) (z : (i : Fin n) → A i.succ) := event (Fin.cases a z)
    let middle := (Q 0).expectation (fun a => L.mass (H a))
    rw [mass_independentTrials_succ,mass_independentTrials_succ,Fin.sum_univ_succ]
    have heads : |(P 0).expectation (fun a => L.mass (H a))-middle| ≤ δ 0 := by
      unfold middle mass
      rw [expectation_comm (P 0) L,expectation_comm (Q 0) L]
      exact L.expectation_abs_sub_le _ _ _ (fun row _ _ => site 0 (fun a => H a row.1))
    have tails : |middle-(Q 0).expectation (fun a => R.mass (H a))| ≤ ∑ i : Fin n, δ i.succ :=
      (Q 0).expectation_abs_sub_le _ _ _ (fun row _ _ => ih _ _ _ (fun i => site i.succ) (H row.1))
    exact (abs_sub_le _ middle _).trans (add_le_add heads tails)

theorem finiteTrials_mass_abs_sub_le {I : Type u} [Fintype I] {A : I → Type v}
    (P Q : (w : I) → RealFiniteProbability (A w)) (δ : I → ℝ)
    (site : ∀ w (test : A w → Prop), |(P w).mass test-(Q w).mass test| ≤ δ w)
    (event : ((w : I) → A w) → Prop) :
    |(finiteTrials P).mass event-(finiteTrials Q).mass event| ≤ ∑ w, δ w := by
  let e := (Fintype.equivFin I).symm
  unfold finiteTrials
  rw [mass_map,mass_map]
  refine (independentTrials_mass_abs_sub_le (fun i => P (e i)) (fun i => Q (e i)) (fun i => δ (e i))
    (fun i => site (e i)) (fun x => event ((Equiv.piCongrLeft A e) x))).trans_eq ?_
  exact e.sum_comp δ

theorem bernoulli_mass_abs_sub_le {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (event : Bool → Prop) :
    |(bernoulli p p0 p1).mass event-(bernoulli q q0 q1).mass event| ≤ |p-q| := by
  unfold mass bernoulli expectation
  by_cases a : event false <;> by_cases b : event true <;>
    simp only [weightedSum,a,b,if_true,if_false,mul_one,mul_zero,add_zero,zero_add]
  · rw [show 1-p+p-(1-q+q) = 0 by ring,abs_zero]
    exact abs_nonneg _
  · rw [show 1-p-(1-q) = -(p-q) by ring,abs_neg]
  · exact le_rfl
  · simpa only [sub_self,abs_zero] using (abs_nonneg (p-q))

theorem mass_bernoulli_eq_prob {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (bernoulli p p0 p1).mass (fun b => b = true) = p := by
  simp [mass,bernoulli,expectation,weightedSum]

theorem mass_bool_eq_bernoulli (P : RealFiniteProbability Bool) (event : Bool → Prop) :
    P.mass event =
      (bernoulli (P.mass (fun b => b = true)) (P.mass_nonneg _) (P.mass_le_one _)).mass event := by
  let rate := P.mass (fun b => b = true)
  apply mass_eq_of_point_masses
  intro b
  cases b
  · have sum : P.mass (fun x => x = false) + P.mass (fun x => x = true) = 1 := by
      rw [← FiniteProbability.real_mass_disjoint_add P (fun x => x = false) (fun x => x = true)
        (fun x a z => by cases x <;> contradiction)]
      have event : (fun x => x = false ∨ x = true) = fun _ => True := by
        funext x
        cases x <;> simp
      rw [event]
      simp
    have massFalse : P.mass (fun x => x = false) = 1-rate := by dsimp only [rate]; linarith only [sum]
    rw [massFalse]
    simp [mass,bernoulli,expectation,weightedSum,rate]
  · exact (mass_bernoulli_eq_prob _ _).symm

theorem mass_finiteTrials_restrict {I : Type u} {A : Type v} [Fintype I] [Fintype A]
    (S : Finset I) (P : I → RealFiniteProbability A) (event : ({i // i ∈ S} → A) → Prop) :
    (finiteTrials P).mass (fun x => event (fun i => x i.1)) =
      (finiteTrials (fun i : {i // i ∈ S} => P i.1)).mass event := by
  rw [← mass_map (finiteTrials P) (fun (x : I → A) (i : {i // i ∈ S}) => x i.1)]
  apply mass_eq_of_point_masses
  intro y
  rw [mass_map]
  let test (i : I) (a : A) := ∀ h : i ∈ S, a = y ⟨i,h⟩
  have source : (fun x : I → A => (fun i : {i // i ∈ S} => x i.1) = y) = fun x => ∀ i, test i (x i) := by
    funext x
    exact propext ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext (fun i => h i.1 i.2)⟩
  have target : (fun x : {i // i ∈ S} → A => x = y) = fun x => ∀ i, x i = y i := by
    funext x
    exact propext ⟨congrFun,funext⟩
  rw [source,target,mass_finiteTrials_all P test,
    mass_finiteTrials_all (fun (i : {i // i ∈ S}) => P i.1) (fun i x => x = y i)]
  have reduced : (∏ i ∈ S, (P i).mass (test i)) = ∏ i, (P i).mass (test i) := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    exact (mass_congr_event _ (b := fun _ => True) (fun _ => ⟨fun _ => trivial,fun _ h => (hi h).elim⟩)).trans (by simp)
  let embed : {i // i ∈ S} ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have enum : Finset.univ.map embed = S := by
    ext i
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      exact j.2
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  calc
    _ = ∏ i ∈ S, (P i).mass (test i) := reduced.symm
    _ = ∏ i ∈ Finset.univ.map embed, (P i).mass (test i) :=
      congrArg (fun s : Finset I => ∏ i ∈ s, (P i).mass (test i)) enum.symm
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      exact mass_congr_event _ (fun x => ⟨fun h => h i.2,fun h _ => h⟩)

theorem mass_finiteTrials_transpose {I : Type u} {J : Type v} {A : Type*}
    [Fintype I] [Fintype J] [Fintype A]
    (P : I → J → RealFiniteProbability A) (event : (J → I → A) → Prop) :
    (finiteTrials (fun i => finiteTrials (P i))).mass (fun r => event (fun j i => r i j)) =
      (finiteTrials (fun j => finiteTrials (fun i => P i j))).mass event := by
  let law := finiteTrials (fun i => finiteTrials (P i))
  rw [← mass_map law (fun r j i => r i j)]
  apply mass_eq_of_point_masses
  intro y
  rw [mass_map]
  have l : (fun r : I → J → A => (fun j i => r i j) = y) = fun r => ∀ i j, r i j = y j i := by
    funext r
    apply propext
    exact ⟨fun h i j => congrFun (congrFun h j) i,fun h => funext (fun j => funext (fun i => h i j))⟩
  have r : (fun s : J → I → A => s = y) = fun s => ∀ j i, s j i = y j i := by
    funext s
    apply propext
    exact ⟨fun h j i => congrFun (congrFun h j) i,fun h => funext (fun j => funext (h j))⟩
  rw [l,r]
  unfold law
  rw [mass_finiteTrials_all (fun i => finiteTrials (P i)) (fun i x => ∀ j, x j = y j i),
    mass_finiteTrials_all (fun j => finiteTrials (fun i => P i j)) (fun j x => ∀ i, x i = y j i)]
  have left (i : I) := mass_finiteTrials_all (P i) (fun j x => x = y j i)
  have right (j : J) := mass_finiteTrials_all (fun i => P i j) (fun i x => x = y j i)
  simp only [left,right]
  exact Finset.prod_comm

theorem expectation_independentTrials_map {n : ℕ} {A : Fin n → Type u} {B : Fin n → Type v}
    (P : (w : Fin n) → RealFiniteProbability (A w)) (f : (w : Fin n) → A w → B w)
    (value : ((w : Fin n) → B w) → ℝ) :
    (independentTrials (fun w => (P w).map (f w))).expectation value =
      (independentTrials P).expectation (fun a => value (fun w => f w (a w))) := by
  induction n with
  | zero =>
    simp only [independentTrials,expectation_point]
    apply congrArg value
    funext w
    exact w.elim0
  | succ n ih =>
    rw [expectation_independentTrials_succ,expectation_independentTrials_succ,expectation_map]
    apply congrArg (P 0).expectation
    funext head
    rw [ih]
    apply congrArg (independentTrials (fun i : Fin n => P i.succ)).expectation
    funext tail
    apply congrArg value
    funext w
    cases w using Fin.cases <;> simp

/-- Sampling row kernels independently agrees with independent outer
rows followed by independent inner rows conditional on the outer sample. -/
theorem expectation_independentTrials_bind {n : ℕ} {A : Fin n → Type u} {B : Fin n → Type v}
    (P : (w : Fin n) → RealFiniteProbability (A w)) (Q : (w : Fin n) → A w → RealFiniteProbability (B w))
    (value : ((w : Fin n) → B w) → ℝ) :
    (independentTrials (fun w => (P w).bind (Q w))).expectation value =
      (independentTrials P).expectation (fun a => (independentTrials (fun w => Q w (a w))).expectation value) := by
  induction n with
  | zero => simp only [independentTrials,expectation_point]
  | succ n ih =>
    rw [expectation_independentTrials_succ,expectation_independentTrials_succ,expectation_bind]
    apply congrArg (P 0).expectation
    funext head
    simp_rw [ih (fun i : Fin n => P i.succ) (fun i : Fin n => Q i.succ)]
    rw [expectation_comm]
    apply congrArg (independentTrials (fun i : Fin n => P i.succ)).expectation
    funext tail
    rw [expectation_independentTrials_succ]
    rfl

end
end WeakTotalColoring.RealFiniteProbability

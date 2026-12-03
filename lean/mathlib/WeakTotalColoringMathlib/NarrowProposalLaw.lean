import WeakTotalColoringMathlib.NarrowEligibilityMeans
import WeakTotalColoringMathlib.FiniteUniformMass
import Mathlib.Data.List.Nodup

namespace WeakTotalColoring.FiniteProbability

universe u v

/-- Adding independent randomness at each site preserves every expectation
that only uses the original sites. -/
theorem expectation_independentTrials_product_fst {n : ℕ} {A : Fin n → Type u} {E : Fin n → Type v}
    (base : (x : Fin n) → FiniteProbability (A x)) (more : (x : Fin n) → FiniteProbability (E x))
    (value : ((x : Fin n) → A x) → Rat) :
    (independentTrials (fun x => (base x).product (more x))).expectation (fun a => value (fun x => (a x).1)) =
      (independentTrials base).expectation value := by
  induction n with
  | zero =>
    simp only [independentTrials,expectation_point]
    congr 1
    funext x
    exact x.elim0
  | succ n ih =>
    rw [expectation_independentTrials_succ,expectation_independentTrials_succ,expectation_product]
    apply congrArg (base 0).expectation
    funext head
    have step (extra : E 0) (tail : (i : Fin n) → A i.succ × E i.succ) :
        (fun i : Fin (n+1) => (Fin.cases (motive := fun j => A j × E j) (head,extra) tail i).1) =
          Fin.cases (motive := A) head (fun i => (tail i).1) := by
      funext i
      cases i using Fin.cases <;> simp
    simp_rw [step]
    rw [expectation_const]
    exact ih (fun i => base i.succ) (fun i => more i.succ) (fun tail => value (Fin.cases head tail))

theorem mass_independentTrials_product_fst {n : ℕ} {A : Fin n → Type u} {E : Fin n → Type v}
    (base : (x : Fin n) → FiniteProbability (A x)) (more : (x : Fin n) → FiniteProbability (E x))
    (bad : ((x : Fin n) → A x) → Bool) :
    (independentTrials (fun x => (base x).product (more x))).mass (fun a => bad (fun x => (a x).1)) =
      (independentTrials base).mass bad :=
  expectation_independentTrials_product_fst base more (fun a => if bad a then 1 else 0)

end WeakTotalColoring.FiniteProbability

namespace WeakTotalColoring.NarrowCells

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

/-- Raw proposal (including its priority) and independent neutral thinning coin. -/
abbrev NarrowDraw (G : Graph (Fin n)) (bits : Fin n → Bool) (M : ℕ) (x : Fin n) :=
  RawDraw G bits M x × Bool

def narrowTrials (p : Fin n → Rat) (nonneg : ∀ x, 0 ≤ p x) (leOne : ∀ x, p x ≤ 1)
    (x : Fin n) : FiniteProbability (NarrowDraw G bits M x) :=
  (rowTrials bits nonempty timePositive x).product (bernoulli (p x) (nonneg x) (leOne x))

private theorem real_mass_product_left {A B : Type*} (P : FiniteProbability A) (Q : FiniteProbability B)
    (event : A → Prop) : (P.product Q).toReal.mass (fun draw => event draw.1) = P.toReal.mass event := by
  simpa only [and_true,real_mass_true,mul_one] using real_mass_product_and P Q event (fun _ => True)

private theorem real_mass_product_right {A B : Type*} (P : FiniteProbability A) (Q : FiniteProbability B)
    (event : B → Prop) : (P.product Q).toReal.mass (fun draw => event draw.2) = Q.toReal.mass event := by
  simpa only [true_and,real_mass_true,one_mul] using real_mass_product_and P Q (fun _ => True) event

private theorem rowTrials_mass_head_index_le (x : Fin n)
    (event : Fin (crossingHeads G bits x).length → Prop)
    (unique : ∀ i j, event i → event j → i = j) :
    (rowTrials bits nonempty timePositive x).toReal.mass (fun draw => event draw.1) ≤
      1 / ((crossingHeads G bits x).length : ℝ) := by
  rw [rowTrials,real_mass_product_left,uniformFin_mass_unique _ _ event unique]
  split
  · exact le_rfl
  · simp

variable (p : Fin n → Rat) (nonneg : ∀ x, 0 ≤ p x) (leOne : ∀ x, p x ≤ 1)

@[simp] theorem narrowTrials_mass_neutral (x : Fin n) :
    (narrowTrials bits nonempty timePositive p nonneg leOne x).toReal.mass (fun draw => draw.2 = true) =
      (p x : ℝ) := by
  rw [narrowTrials,real_mass_product_right _ _ (fun coin => coin = true)]
  simpa only [mass_bernoulli_true,id] using (mass_toReal (bernoulli (p x) (nonneg x) (leOne x)) id)

theorem narrowTrials_mass_head_le (x y : Fin n) :
    (narrowTrials bits nonempty timePositive p nonneg leOne x).toReal.mass
      (fun draw => drawnHead bits x draw.1 = y) ≤ 1 / ((crossingHeads G bits x).length : ℝ) := by
  rw [narrowTrials,real_mass_product_left _ _ (fun draw => drawnHead bits x draw = y)]
  apply rowTrials_mass_head_index_le bits nonempty timePositive x (fun i => (crossingHeads G bits x).get i = y)
  intro i j hi hj
  exact (crossingHeads_nodup bits x).get_inj_iff.mp (hi.trans hj.symm)

theorem narrowTrials_mass_color_le (x : Fin n) (c : Fin (D+1)) :
    (narrowTrials bits nonempty timePositive p nonneg leOne x).toReal.mass
      (fun draw => drawnColor old bits x draw.1 = c) ≤ 1 / ((crossingHeads G bits x).length : ℝ) := by
  rw [narrowTrials,real_mass_product_left _ _ (fun draw => drawnColor old bits x draw = c)]
  let time : Fin M := ⟨0,timePositive⟩
  apply rowTrials_mass_head_index_le bits nonempty timePositive x (fun i => drawnColor old bits x (i,time) = c)
  intro i j hi hj
  have first := drawnCell old bits x (i,time)
  have second := drawnCell old bits x (j,time)
  exact (crossingHeads_nodup bits x).get_inj_iff.mp (old.headCell_unique_head (hi ▸ first) (hj ▸ second))

end
end WeakTotalColoring.NarrowCells

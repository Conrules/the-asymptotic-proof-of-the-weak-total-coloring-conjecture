import WeakTotalColoringMathlib.NarrowProposalLaw

namespace WeakTotalColoring.FiniteProbability

universe u v

/-- Independent coordinates split into two independent vectors when every
site has product law. -/
theorem expectation_independentTrials_product_mul {n : ℕ} {A : Fin n → Type u} {E : Fin n → Type v}
    (first : (x : Fin n) → FiniteProbability (A x)) (second : (x : Fin n) → FiniteProbability (E x))
    (f : ((x : Fin n) → A x) → Rat) (g : ((x : Fin n) → E x) → Rat) :
    (independentTrials (fun x => (first x).product (second x))).expectation
      (fun a => f (fun x => (a x).1) * g (fun x => (a x).2)) =
      (independentTrials first).expectation f * (independentTrials second).expectation g := by
  induction n with
  | zero =>
    simp only [independentTrials,expectation_point]
    have hF : (fun x : Fin 0 => ((x.elim0 : A x × E x)).1) = (fun x => x.elim0) := funext (fun x => x.elim0)
    have hG : (fun x : Fin 0 => ((x.elim0 : A x × E x)).2) = (fun x => x.elim0) := funext (fun x => x.elim0)
    rw [hF,hG]
  | succ n ih =>
    rw [expectation_independentTrials_succ,expectation_independentTrials_succ,expectation_independentTrials_succ,
      expectation_product]
    let firstTail (a : A 0) (tail : (i : Fin n) → A i.succ) := f (Fin.cases a tail)
    let secondTail (e : E 0) (tail : (i : Fin n) → E i.succ) := g (Fin.cases e tail)
    let firstMean (a : A 0) := (independentTrials (fun i => first i.succ)).expectation (firstTail a)
    let secondMean (e : E 0) := (independentTrials (fun i => second i.succ)).expectation (secondTail e)
    let draw (a : A 0) (e : E 0) (tail : (i : Fin n) → A i.succ × E i.succ) :=
      Fin.cases (motive := fun i => A i × E i) (a,e) tail
    have stepF (a : A 0) (e : E 0) (tail : (i : Fin n) → A i.succ × E i.succ) :
        (fun i => (draw a e tail i).1) = Fin.cases a (fun i => (tail i).1) := by
      funext i; cases i using Fin.cases <;> simp [draw]
    have stepG (a : A 0) (e : E 0) (tail : (i : Fin n) → A i.succ × E i.succ) :
        (fun i => (draw a e tail i).2) = Fin.cases e (fun i => (tail i).2) := by
      funext i; cases i using Fin.cases <;> simp [draw]
    have split (a : A 0) (e : E 0) :
        (independentTrials (fun i : Fin n => (first i.succ).product (second i.succ))).expectation
          (fun tail => f (fun i => (draw a e tail i).1) * g (fun i => (draw a e tail i).2)) =
        firstMean a * secondMean e := by
      simp_rw [stepF,stepG]
      exact ih (fun i => first i.succ) (fun i => second i.succ) (firstTail a) (secondTail e)
    change (first 0).expectation (fun a => (second 0).expectation (fun e =>
      (independentTrials (fun i : Fin n => (first i.succ).product (second i.succ))).expectation
        (fun tail => f (fun i => (draw a e tail i).1) * g (fun i => (draw a e tail i).2)))) =
      (first 0).expectation firstMean * (second 0).expectation secondMean
    simp_rw [split,expectation_mul_left]
    exact expectation_mul_right (first 0) ((second 0).expectation secondMean) firstMean

theorem mass_independentTrials_product_and {n : ℕ} {A : Fin n → Type u} {E : Fin n → Type v}
    (first : (x : Fin n) → FiniteProbability (A x)) (second : (x : Fin n) → FiniteProbability (E x))
    (f : ((x : Fin n) → A x) → Bool) (g : ((x : Fin n) → E x) → Bool) :
    (independentTrials (fun x => (first x).product (second x))).mass
      (fun a => f (fun x => (a x).1) && g (fun x => (a x).2)) =
      (independentTrials first).mass f * (independentTrials second).mass g := by
  have indicator (a b : Bool) : (if a && b then 1 else 0 : Rat) =
      (if a then 1 else 0) * (if b then 1 else 0) := by cases a <;> cases b <;> simp
  unfold mass
  simp_rw [indicator]
  exact expectation_independentTrials_product_mul first second (fun a => if f a then 1 else 0)
    (fun a => if g a then 1 else 0)

end WeakTotalColoring.FiniteProbability

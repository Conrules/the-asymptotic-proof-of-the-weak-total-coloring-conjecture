import WeakTotalColoringMathlib.BernoulliBoundedDifferences
import WeakTotalColoringMathlib.IndependentWeightedTail

namespace WeakTotalColoring.FiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u
variable {A : Type u} {n : Nat}

def colorFiberSize (s : Finset A) (label : A → Fin n) (c : Fin n) : Nat :=
  (s.filter (fun e => label e = c)).card

theorem colorFiberSize_sum (s : Finset A) (label : A → Fin n) :
    (∑ c, (colorFiberSize s label c : ℝ)) = (s.card : ℝ) := by
  have expand (c : Fin n) :
      (colorFiberSize s label c : ℝ) = ∑ e ∈ s, if label e = c then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [colorFiberSize]
  simp only [expand]
  rw [Finset.sum_comm]
  simp

theorem colorFilter_card_eq_weighted_sum (s : Finset A) (label : A → Fin n) (yes : Fin n → Bool) :
    ((s.filter (fun e => yes (label e) = true)).card : ℝ) =
      ∑ c, (colorFiberSize s label c : ℝ)*(if yes c then 1 else 0) := by
  have expand (c : Fin n) :
      (colorFiberSize s label c : ℝ)*(if yes c then 1 else 0) =
        ∑ e ∈ s, if label e = c then (if yes c then 1 else 0) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  simp only [expand]
  rw [Finset.sum_comm]
  have pick (e : A) : (∑ c : Fin n, if label e = c then (if yes c then (1 : ℝ) else 0) else 0) =
      if yes (label e) then 1 else 0 := by
    rw [Finset.sum_eq_single (label e)]
    · simp
    · intro c _ ne
      simp [Ne.symm ne]
    · simp
  simp only [pick]
  rw [← Finset.sum_filter]
  simp

private theorem weightedCoin_oscillation (weight : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (i : Fin n) (a b : Fin n → Bool) (agree : ∀ j ≠ i, a j = b j) :
    |(∑ j, if a j then weight j else 0) - (∑ j, if b j then weight j else 0)| ≤ weight i := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · cases a i <;> cases b i <;> simp [abs_of_nonneg (nonnegative i),nonnegative i]
  · intro j _ neq
    rw [agree j neq,sub_self]
  · simp

theorem weightedCoinCount_abs_tail (s : Finset A) (label : A → Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (K z : ℝ) (K0 : 0 < K) (z0 : 0 < z)
    (cap : ∀ c, (colorFiberSize s label c : ℝ) ≤ K) :
    (independentTrials (fun _ : Fin n => bernoulli p p0 p1)).toReal.mass (fun yes =>
      z ≤ |((s.filter (fun e => yes (label e) = true)).card : ℝ)-(p : ℝ)*(s.card : ℝ)|) ≤
      2*Real.exp (-(z^2)/(2*((n : ℝ)*K^2+1+K*z))) := by
  let Q := (independentTrials (fun _ : Fin n => bernoulli p p0 p1)).toReal
  let w (i : Fin n) : ℝ := colorFiberSize s label i
  let value (yes : Fin n → Bool) : ℝ := ∑ i, if yes i then w i else 0
  let V := (n : ℝ)*K^2+1
  have variance : (∑ i, (p : ℝ)*w i^2) ≤ V := by
    have p1r : (p : ℝ) ≤ 1 := by exact_mod_cast p1
    have each (i : Fin n) : (p : ℝ)*w i^2 ≤ K^2 := by
      calc
        _ ≤ 1*w i^2 := mul_le_mul_of_nonneg_right p1r (sq_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (cap i) 2
    refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
    dsimp only [V]
    simp
  have point (yes : Fin n → Bool) : value yes = ((s.filter (fun e => yes (label e) = true)).card : ℝ) := by
    rw [colorFilter_card_eq_weighted_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : yes i <;> simp [hi,w]
  have mean : Q.expectation value = (p : ℝ)*(s.card : ℝ) := by
    unfold value
    rw [RealFiniteProbability.expectation_finset_sum]
    have each (i : Fin n) : Q.expectation (fun yes => if yes i then w i else 0) = w i*(p : ℝ) := by
      have formula : (fun yes : Fin n → Bool => if yes i then w i else 0) =
          (fun yes => w i * (if yes i then 1 else 0)) := by
        funext yes
        cases hi : yes i <;> simp [hi]
      rw [formula,RealFiniteProbability.expectation_mul]
      have hit : Q.expectation (fun yes => if yes i then 1 else 0) = (p : ℝ) := by
        have marginal := (mass_coordinate (fun _ : Fin n => bernoulli p p0 p1) i (fun a : Bool => a)).trans
          (mass_bernoulli_true p p0 p1)
        exact (expectation_toReal_indicator _ _).trans (congrArg (fun q : Rat => (q : ℝ)) marginal)
      rw [hit]
    simp_rw [each,← Finset.sum_mul]
    rw [show (∑ i, w i) = (s.card : ℝ) from colorFiberSize_sum s label,mul_comm]
  have negMean : Q.expectation (fun yes => -value yes) = -((p : ℝ)*(s.card : ℝ)) := by
    simpa only [neg_one_mul,mean] using Q.expectation_mul (-1) value
  have window (i : Fin n) (a b : Fin n → Bool) (agree : ∀ j ≠ i, a j = b j) :
      |value a-value b| ≤ w i := weightedCoin_oscillation w (fun i => Nat.cast_nonneg _) i a b agree
  have up := finite_bernoulli_bernstein (fun _ : Fin n => p) w (fun _ => p0) (fun _ => p1) value
    (fun i a b h => by have k := (abs_le.mp (window i a b h)).2; linarith only [k])
    K V z K0 cap (by dsimp [V]; positivity) variance z0
  have down := finite_bernoulli_bernstein (fun _ : Fin n => p) w (fun _ => p0) (fun _ => p1) (fun yes => -value yes)
    (fun i a b h => by have k := (abs_le.mp (window i a b h)).1; linarith only [k])
    K V z K0 cap (by dsimp [V]; positivity) variance z0
  dsimp only at up down
  change Q.mass (fun yes => z ≤ value yes - Q.expectation value) ≤ _ at up
  change Q.mass (fun yes => z ≤ -value yes - Q.expectation (fun yes => -value yes)) ≤ _ at down
  rw [mean] at up
  rw [negMean] at down
  have eventEq : (fun yes => z ≤ |((s.filter (fun e => yes (label e) = true)).card : ℝ)-
        (p : ℝ)*(s.card : ℝ)|) =
      (fun yes => z ≤ value yes-(p : ℝ)*(s.card : ℝ) ∨ z ≤ -value yes + (p : ℝ)*(s.card : ℝ)) := by
    funext yes
    rw [← point yes,le_abs]
    apply propext
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr (by linarith only [h])
    · rintro (h | h)
      · exact .inl h
      · exact .inr (by linarith only [h])
  rw [eventEq]
  refine (Q.mass_or_le _ _).trans ?_
  have bound := add_le_add up (by simpa only [sub_neg_eq_add] using down)
  dsimp only [V] at bound
  linarith only [bound]

end
end WeakTotalColoring.FiniteProbability

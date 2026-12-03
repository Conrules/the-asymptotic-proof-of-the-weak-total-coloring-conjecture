import Mathlib.Analysis.Complex.Exponential
import WeakTotalColoringMathlib.RealFiniteProbability

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators

universe u v

namespace RealFiniteProbability

def independentTrials : {n : Nat} → {domain : Fin n → Type u} →
    ((i : Fin n) → RealFiniteProbability (domain i)) → RealFiniteProbability ((i : Fin n) → domain i)
  | 0, _, _ => point (fun i => Fin.elim0 i)
  | n + 1, _, trials => (trials 0).bind fun head =>
      (independentTrials fun i : Fin n => trials i.succ).map (fun tail => Fin.cases head tail)

theorem expectation_independentTrials_succ {n : Nat} {domain : Fin (n + 1) → Type u}
    (trials : (i : Fin (n + 1)) → RealFiniteProbability (domain i))
    (f : ((i : Fin (n + 1)) → domain i) → ℝ) :
    (independentTrials trials).expectation f = (trials 0).expectation fun head =>
      (independentTrials fun i : Fin n => trials i.succ).expectation fun tail => f (Fin.cases head tail) := by
  change ((trials 0).bind (fun head =>
    (independentTrials fun i : Fin n => trials i.succ).map (fun tail => Fin.cases head tail))).expectation f = _
  rw [expectation_bind]
  simp only [expectation_map]

@[simp] theorem mass_const (P : RealFiniteProbability (Ω : Type u)) (p : Prop) :
    P.mass (fun _ => p) = if p then 1 else 0 := by
  unfold mass
  rw [P.expectation_const]

theorem mass_nonneg {Ω : Type u} (P : RealFiniteProbability Ω) (event : Ω → Prop) : 0 ≤ P.mass event := by
  apply P.expectation_nonneg
  intro row _ _
  split <;> norm_num

theorem mass_le_one {Ω : Type u} (P : RealFiniteProbability Ω) (event : Ω → Prop) : P.mass event ≤ 1 := by
  unfold mass
  rw [← P.expectation_const 1]
  apply P.expectation_mono_of_almostSure
  intro row _ _
  split <;> norm_num

theorem mass_map {Ω : Type u} {A : Type v} (P : RealFiniteProbability Ω) (f : Ω → A) (event : A → Prop) :
    (P.map f).mass event = P.mass (fun ω => event (f ω)) := by
  simp [mass, expectation_map]

theorem mass_independentTrials_succ {n : Nat} {domain : Fin (n + 1) → Type u}
    (trials : (i : Fin (n + 1)) → RealFiniteProbability (domain i))
    (event : ((i : Fin (n + 1)) → domain i) → Prop) :
    (independentTrials trials).mass event = (trials 0).expectation fun head =>
      (independentTrials fun i : Fin n => trials i.succ).mass (fun tail => event (Fin.cases head tail)) := by
  unfold mass
  rw [expectation_independentTrials_succ]

def bernoulli (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) : RealFiniteProbability Bool where
  support := [(false, 1 - p), (true, p)]
  nonneg := by
    intro row h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact sub_nonneg.mpr leOne
    · exact nonneg
  normalized := by simp [weightedSum]

/-- The first law gets weight `1 - p`, and the second gets weight `p`. -/
def mixture {Ω : Type u} (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (first second : RealFiniteProbability Ω) : RealFiniteProbability Ω :=
  (bernoulli p nonneg leOne).bind (fun b => if b then second else first)

theorem expectation_mixture {Ω : Type u} (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (first second : RealFiniteProbability Ω) (f : Ω → ℝ) :
    (mixture p nonneg leOne first second).expectation f =
      (1 - p) * first.expectation f + p * second.expectation f := by
  unfold mixture
  rw [expectation_bind]
  simp [expectation, bernoulli, weightedSum]

theorem mass_mixture {Ω : Type u} (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (first second : RealFiniteProbability Ω) (event : Ω → Prop) :
    (mixture p nonneg leOne first second).mass event =
      (1 - p) * first.mass event + p * second.mass event := by
  unfold mass
  rw [expectation_mixture]

end RealFiniteProbability

namespace Talagrand

private theorem exp_mul_one_sub_le (u : ℝ) : Real.exp u * (1 - u) ≤ 1 := by
  calc
    _ ≤ Real.exp u * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos u).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  linarith [exp_mul_one_sub_le (1 / 4 : ℝ)]

/-- The scalar bound for the product induction. This uses a mixture of the
current fiber and the largest fiber, followed by convexity of the exponential. -/
theorem fiber_ratio_bound {r : ℝ} (positive : 1 / 2 < r) (leOne : r ≤ 1) :
    Real.exp ((2 * (1 - r)) ^ 2 / 4) * ((1 - 2 * (1 - r)) / r + 2 * (1 - r)) ≤ 2 - r := by
  let x := 1 - r
  have rPos : 0 < r := by linarith
  have rhsNonneg : 0 ≤ 2 - r := by linarith
  have algebra : (1 - 2 * x) / r + 2 * x ≤ (2 - r) * (1 - x ^ 2) := by
    apply le_of_mul_le_mul_right _ rPos
    calc
      _ = 1 - 2 * x ^ 2 := by rw [add_mul, div_mul_cancel₀ _ rPos.ne']; dsimp [x]; ring
      _ ≤ (1 - x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2)]
      _ = (2 - r) * (1 - x ^ 2) * r := by dsimp [x]; ring
  have exponent : (2 * (1 - r)) ^ 2 / 4 = x ^ 2 := by dsimp [x]; ring
  rw [exponent]
  change Real.exp (x ^ 2) * ((1 - 2 * x) / r + 2 * x) ≤ _
  calc
    _ ≤ Real.exp (x ^ 2) * ((2 - r) * (1 - x ^ 2)) :=
      mul_le_mul_of_nonneg_left algebra (Real.exp_pos _).le
    _ = (2 - r) * (Real.exp (x ^ 2) * (1 - x ^ 2)) := by ring
    _ ≤ (2 - r) * 1 := mul_le_mul_of_nonneg_left (exp_mul_one_sub_le _) rhsNonneg
    _ = _ := mul_one _

theorem exp_mixture_le (x y p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    Real.exp ((1 - p) * x + p * y) ≤ (1 - p) * Real.exp x + p * Real.exp y := by
  let avg := (1 - p) * x + p * y
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - avg)) (sub_nonneg.mpr leOne)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - avg)) nonneg
  have bound : 1 ≤ (1 - p) * Real.exp (x - avg) + p * Real.exp (y - avg) := by
    have equal : (1 - p) * (x - avg + 1) + p * (y - avg + 1) = 1 := by dsimp [avg]; ring
    calc
      1 = _ := equal.symm
      _ ≤ _ := add_le_add h₁ h₂
  change Real.exp avg ≤ _
  calc
    _ = Real.exp avg * 1 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Real.exp_pos avg).le
    _ = _ := by
      have hx : Real.exp avg * Real.exp (x - avg) = Real.exp x := by rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp avg * Real.exp (y - avg) = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ = (1 - p) * (Real.exp avg * Real.exp (x - avg)) + p * (Real.exp avg * Real.exp (y - avg)) := by ring
        _ = _ := by rw [hx, hy]

end Talagrand
end
end WeakTotalColoring

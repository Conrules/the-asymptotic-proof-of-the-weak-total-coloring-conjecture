import Mathlib.Data.Rat.Cast.Order
import WeakTotalColoring.Conditioning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WeakTotalColoringMathlib.TalagrandProduct

namespace WeakTotalColoring

universe u v

noncomputable section

namespace RealFiniteProbability

theorem ext_support {Ω : Type u} {P Q : RealFiniteProbability Ω} (h : P.support = Q.support) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

end RealFiniteProbability

namespace FiniteProbability

variable {Ω : Type u} {A : Type v}

private theorem weightedSum_cast (f : Ω → Rat) (rows : List (Ω × Rat)) :
    RealFiniteProbability.weightedSum (fun x => (f x : ℝ)) (rows.map fun row => (row.1, (row.2 : ℝ))) =
      (weightedSum f rows : ℝ) := by
  induction rows with
  | nil => simp [RealFiniteProbability.weightedSum, weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp [RealFiniteProbability.weightedSum, weightedSum, ih]

/-- Regard the rational weights of a finite distribution as real weights on the same outcomes. -/
def toReal (P : FiniteProbability Ω) : RealFiniteProbability Ω where
  support := P.support.map fun row => (row.1, (row.2 : ℝ))
  nonneg := by
    intro row hm
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
    change (0 : ℝ) ≤ (source.2 : ℝ)
    exact_mod_cast P.nonneg source hs
  normalized := by
    simpa [P.normalized] using weightedSum_cast (fun (_ : Ω) => (1 : Rat)) P.support

@[simp] theorem expectation_toReal (P : FiniteProbability Ω) (f : Ω → Rat) :
    P.toReal.expectation (fun x => (f x : ℝ)) = (P.expectation f : ℝ) :=
  weightedSum_cast f P.support

theorem expectation_toReal_indicator (P : FiniteProbability Ω) (event : Ω → Bool) :
    P.toReal.expectation (fun x => if event x then 1 else 0) = (P.mass event : ℝ) := by
  rw [mass, ← expectation_toReal]
  apply congrArg P.toReal.expectation
  funext x
  by_cases h : event x = true <;> simp [h]

@[simp] theorem mass_toReal (P : FiniteProbability Ω) (p : Ω → Bool) :
    P.toReal.mass (fun x => p x = true) = (P.mass p : ℝ) := by
  rw [RealFiniteProbability.mass, mass, ← expectation_toReal]
  apply congrArg P.toReal.expectation
  funext x
  by_cases h : p x = true <;> simp [h]

@[simp] theorem almostSure_toReal (P : FiniteProbability Ω) (p : Ω → Prop) :
    P.toReal.AlmostSure p ↔ P.AlmostSure p := by
  constructor
  · intro h row hm hp
    have hpositive : (0 : ℝ) < (row.2 : ℝ) := by exact_mod_cast hp
    exact h (row.1, (row.2 : ℝ)) (List.mem_map.mpr ⟨row, hm, rfl⟩) hpositive
  · intro h row hm hp
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
    change (0 : ℝ) < (source.2 : ℝ) at hp
    exact h source hs (by exact_mod_cast hp)

@[simp] theorem toReal_point (x : Ω) : (point x).toReal = RealFiniteProbability.point x := by
  apply RealFiniteProbability.ext_support
  simp [toReal, point, RealFiniteProbability.point]

@[simp] theorem toReal_map (P : FiniteProbability Ω) (f : Ω → A) :
    (P.map f).toReal = P.toReal.map f := by
  apply RealFiniteProbability.ext_support
  simp [toReal, map, RealFiniteProbability.map]

@[simp] theorem toReal_bind (P : FiniteProbability Ω) (k : Ω → FiniteProbability A) :
    (P.bind k).toReal = P.toReal.bind (fun x => (k x).toReal) := by
  apply RealFiniteProbability.ext_support
  change (P.support.flatMap (fun row => (k row.1).support.map (fun next => (next.1, row.2 * next.2)))).map
      (fun row => (row.1, (row.2 : ℝ))) =
    (P.support.map (fun row => (row.1, (row.2 : ℝ)))).flatMap (fun row =>
      ((k row.1).support.map (fun next => (next.1, (next.2 : ℝ)))).map (fun next => (next.1, row.2 * next.2)))
  simp [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, Rat.cast_mul]

theorem expectation_toReal_independentTrials_succ {n : Nat} {domain : Fin (n + 1) → Type u}
    (trial : (i : Fin (n + 1)) → FiniteProbability (domain i))
    (f : ((i : Fin (n + 1)) → domain i) → ℝ) :
    (independentTrials trial).toReal.expectation f = (trial 0).toReal.expectation (fun x =>
      (independentTrials (fun i => trial i.succ)).toReal.expectation (fun tail => f (Fin.cases x tail))) := by
  rw [independentTrials, toReal_map, RealFiniteProbability.expectation_map, product, toReal_bind,
    RealFiniteProbability.expectation_bind]
  simp [RealFiniteProbability.expectation_map]

private theorem weightedSum_real_filtered (event : Ω → Bool) (f : Ω → ℝ) (scale : Rat)
    (rows : List (Ω × Rat)) :
    RealFiniteProbability.weightedSum f (((rows.filter fun row => event row.1).map fun row =>
      (row.1, scale * row.2)).map fun row => (row.1, (row.2 : ℝ))) =
      (scale : ℝ) * RealFiniteProbability.weightedSum (fun x => if event x then f x else 0)
        (rows.map fun row => (row.1, (row.2 : ℝ))) := by
  induction rows with
  | nil => simp [RealFiniteProbability.weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    rcases Bool.eq_false_or_eq_true (event ω) with ht | hf
    · simp only [List.filter_cons, ht, ↓reduceIte, List.map_cons, RealFiniteProbability.weightedSum, Rat.cast_mul, ih]
      ring
    · simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        RealFiniteProbability.weightedSum, ih, mul_zero, zero_add]

/-- The real expectation of a rational conditional law, written as a masked expectation. -/
theorem expectation_toReal_condition (P : FiniteProbability Ω) (event : Ω → Bool)
    (h : 0 < P.mass event) (f : Ω → ℝ) :
    (P.condition event h).toReal.expectation f =
      P.toReal.expectation (fun x => if event x then f x else 0) / (P.mass event : ℝ) := by
  have hr := weightedSum_real_filtered event f (P.mass event)⁻¹ P.support
  simpa only [toReal, condition, RealFiniteProbability.expectation, Rat.cast_inv, div_eq_inv_mul] using hr

/-- Conditional real expectation splits according to the two answers of a binary query. -/
theorem expectation_toReal_condition_query_split (P : FiniteProbability Ω) (prior query : Ω → Bool)
    (hPrior : 0 < P.mass prior) (hHit : 0 < P.mass (fun x => query x && prior x))
    (hMiss : 0 < P.mass (fun x => !query x && prior x)) (hitFn missFn : Ω → ℝ) :
    let p := ((P.condition prior hPrior).mass query : ℝ)
    (P.condition prior hPrior).toReal.expectation (fun x => if query x then hitFn x else missFn x) =
      p * (P.condition (fun x => query x && prior x) hHit).toReal.expectation hitFn +
        (1 - p) * (P.condition (fun x => !query x && prior x) hMiss).toReal.expectation missFn := by
  let hit := fun x => query x && prior x
  let miss := fun x => !query x && prior x
  let A := (P.mass prior : ℝ)
  let B := (P.mass hit : ℝ)
  let C := (P.mass miss : ℝ)
  have hA : 0 < A := by dsimp [A]; exact_mod_cast hPrior
  have hB : 0 < B := by dsimp [B, hit]; exact_mod_cast hHit
  have hC : 0 < C := by dsimp [C, miss]; exact_mod_cast hMiss
  have hsum : C + B = A := by dsimp [A, B, C, hit, miss]; exact_mod_cast P.mass_partition prior query
  have hprob : ((P.condition prior hPrior).mass query : ℝ) = B / A := by
    have hEvent : (fun x => prior x && query x) = hit := funext (fun x => Bool.and_comm _ _)
    rw [mass_condition, Rat.cast_div, hEvent]
  have hcompl : 1 - B / A = C / A := by
    field_simp [hA.ne']
    linarith only [hsum]
  have hPartition : P.toReal.expectation (fun x => if prior x then (if query x then hitFn x else missFn x) else 0) =
      P.toReal.expectation (fun x => if hit x then hitFn x else 0) +
        P.toReal.expectation (fun x => if miss x then missFn x else 0) := by
    rw [← RealFiniteProbability.expectation_add]
    apply congrArg P.toReal.expectation
    funext x
    rcases Bool.eq_false_or_eq_true (prior x) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (query x) with hq | hq <;> simp [hp, hq, hit, miss]
  dsimp only
  rw [hprob, hcompl, expectation_toReal_condition P prior, expectation_toReal_condition P hit,
    expectation_toReal_condition P miss, hPartition]
  change (_ + _) / A = B / A * (_ / B) + C / A * (_ / C)
  field_simp [hA.ne', hB.ne', hC.ne']

/-- Converting the probability weights commutes with independent
finite products at the level of real expectation. -/
theorem expectation_toReal_independentTrials {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i))
    (f : ((i : Fin n) → domain i) → ℝ) :
    (independentTrials trials).toReal.expectation f =
      (RealFiniteProbability.independentTrials fun i => (trials i).toReal).expectation f := by
  induction n with
  | zero => simp [independentTrials, RealFiniteProbability.independentTrials]
  | succ n ih =>
    rw [expectation_toReal_independentTrials_succ, RealFiniteProbability.expectation_independentTrials_succ]
    simp_rw [ih]

theorem expectation_toReal_bernoulli (p : Rat) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (f : Bool → ℝ) :
    (bernoulli p h₀ h₁).toReal.expectation f = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  simp [toReal, bernoulli, RealFiniteProbability.expectation, RealFiniteProbability.weightedSum, Rat.cast_sub]

end FiniteProbability
end
end WeakTotalColoring

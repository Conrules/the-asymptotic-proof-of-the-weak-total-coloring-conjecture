import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.VirtualAuxiliary

open RealFiniteProbability

noncomputable section
open scoped Classical

/-- Two independent Bernoulli marks on one old-color edge. -/
def independentMarkPair (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : RealFiniteProbability (Bool × Bool) :=
  (bernoulli p p0 p1).bind fun a => (bernoulli p p0 p1).map fun b => (a,b)

/-- On a random cut, an old-color edge crosses with probability one
half. Otherwise neither endpoint can carry that color. -/
def cutMarkPair (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : RealFiniteProbability (Bool × Bool) :=
  mixture (1 / 2) (by norm_num) (by norm_num) (point (false,false)) (independentMarkPair p p0 p1)

/-- An explicit coupling of the cut-averaged marks and independent marks
of mean `p/2` at the two endpoints. -/
def markPairCoupling (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    RealFiniteProbability ((Bool × Bool) × (Bool × Bool)) where
  support := [
    (((false,false),(false,false)), (1 - p / 2) ^ 2),
    (((false,false),(false,true)),  (p / 2) ^ 2),
    (((false,true),(false,true)),   (p / 2) * (1 - p)),
    (((true,false),(true,false)),   (p / 2) * (1 - p)),
    (((true,true),(true,false)),    (p / 2) ^ 2),
    (((true,true),(true,true)),     (p / 2) ^ 2)]
  nonneg := by
    intro row h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | positivity | exact mul_nonneg (by positivity) (sub_nonneg.mpr p1)
  normalized := by simp [weightedSum]; ring

private theorem independentMarkPair_point (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (a b : Bool) :
    (independentMarkPair p p0 p1).mass (fun q => q = (a,b)) =
      (if a then p else 1-p) * (if b then p else 1-p) := by
  unfold independentMarkPair RealFiniteProbability.mass
  rw [expectation_bind]
  simp only [expectation_map]
  cases a <;> cases b <;> simp [expectation, weightedSum, bernoulli]

theorem markPairCoupling_left (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (event : Bool × Bool → Prop) :
    (markPairCoupling p p0 p1).mass (fun pair => event pair.1) = (cutMarkPair p p0 p1).mass event := by
  rw [← mass_map]
  apply mass_eq_of_point_masses
  rintro ⟨a,b⟩
  rw [mass_map, cutMarkPair, mass_mixture, independentMarkPair_point]
  cases a <;> cases b <;>
    simp [markPairCoupling, RealFiniteProbability.mass, expectation, weightedSum, point] <;> ring

theorem markPairCoupling_right (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (event : Bool × Bool → Prop) :
    (markPairCoupling p p0 p1).mass (fun pair => event pair.2) =
      (independentMarkPair (p / 2) (by positivity) (by linarith)).mass event := by
  rw [← mass_map]
  apply mass_eq_of_point_masses
  rintro ⟨a,b⟩
  rw [mass_map, independentMarkPair_point]
  cases a <;> cases b <;>
    simp [markPairCoupling, RealFiniteProbability.mass, expectation, weightedSum] <;> ring

/-- The two endpoint configurations disagree with probability `p²/2`. -/
theorem markPairCoupling_mismatch (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (markPairCoupling p p0 p1).mass (fun pair => pair.1 ≠ pair.2) = p ^ 2 / 2 := by
  simp [markPairCoupling, RealFiniteProbability.mass, expectation, weightedSum]
  ring

end

end WeakTotalColoring.VirtualAuxiliary


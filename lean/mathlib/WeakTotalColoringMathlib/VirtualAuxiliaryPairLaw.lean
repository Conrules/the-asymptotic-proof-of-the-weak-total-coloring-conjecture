import WeakTotalColoringMathlib.RealFiniteBlockTrials

namespace WeakTotalColoring.VirtualAuxiliary

open RealFiniteProbability
open scoped Classical

noncomputable section

abbrev TwoMarks := Bool × Bool
abbrev CoupledMarks := TwoMarks × TwoMarks

/-- Each block contains the favored first and second endpoint in this order. -/
def pairMarkAt (value : TwoMarks) (first : Bool) : Bool :=
  if first then value.1 else value.2

/-- An exact coupling between the common-cut-gated and the independent
two-site mark laws. Their only off-diagonal atoms each have weight p². -/
def coupledMarkPair (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) :
    RealFiniteProbability CoupledMarks where
  support := [
    (((false,false),(false,false)), (1-p)^2),
    (((true,false),(true,false)), p*(1-2*p)),
    (((false,true),(false,true)), p*(1-2*p)),
    (((true,true),(true,true)), p^2),
    (((false,false),(true,false)), p^2),
    (((true,true),(false,true)), p^2)]
  nonneg := by
    intro row present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sq_nonneg _
    · exact mul_nonneg p0 (by linarith)
    · exact mul_nonneg p0 (by linarith)
    · exact sq_nonneg _
    · exact sq_nonneg _
    · exact sq_nonneg _
  normalized := by
    simp [weightedSum]
    ring

/-- The singleton block lacks an old edge. Its cut-gated mark is zero. -/
def coupledMarkSingleton (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    RealFiniteProbability CoupledMarks :=
  (bernoulli p p0 p1).map fun b => ((false,false),(b,false))

/-- At each vertex the cut bit and carrier mark are independently sampled. -/
def rawCutSite (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : RealFiniteProbability (Bool × Bool) :=
  independentPair (bernoulli (1/2) (by norm_num) (by norm_num)) (bernoulli p p0 p1)

/-- Two endpoints share an eligibility test on their cut bits. -/
def cutPairMarks (z : (Bool × Bool) × (Bool × Bool)) : TwoMarks :=
  if z.1.1 = z.2.1 then (false,false) else (z.1.2,z.2.2)

private theorem coupledMarkPair_mass_fst_point (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2)
    (target : TwoMarks) :
    (coupledMarkPair p p0 pHalf).mass (fun x => x.1 = target) =
      let raw := rawCutSite (2*p) (by positivity) (by linarith)
      (independentPair raw raw).mass (fun x => cutPairMarks x = target) := by
  rcases target with ⟨b,c⟩
  cases b <;> cases c <;>
    simp only [mass, rawCutSite, expectation_independentPair] <;>
    simp [coupledMarkPair, cutPairMarks, bernoulli, expectation, weightedSum] <;> ring

theorem coupledMarkPair_mass_fst (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2)
    (event : TwoMarks → Prop) :
    (coupledMarkPair p p0 pHalf).mass (fun x => event x.1) =
      let raw := rawCutSite (2*p) (by positivity) (by linarith)
      (independentPair raw raw).mass (fun x => event (cutPairMarks x)) := by
  dsimp only
  rw [← mass_map (coupledMarkPair p p0 pHalf), ← mass_map (independentPair _ _)]
  apply mass_eq_of_point_masses
  intro target
  simp only [mass_map]
  exact coupledMarkPair_mass_fst_point p p0 pHalf target

private theorem coupledMarkPair_mass_snd_point (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2)
    (target : TwoMarks) :
    (coupledMarkPair p p0 pHalf).mass (fun x => x.2 = target) =
      let bern := bernoulli p p0 (by linarith)
      (independentPair bern bern).mass (fun x => x = target) := by
  rcases target with ⟨b,c⟩
  cases b <;> cases c <;>
    simp only [mass, expectation_independentPair] <;>
    simp [coupledMarkPair, bernoulli, expectation, weightedSum] <;> ring

theorem coupledMarkPair_mass_snd (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2)
    (event : TwoMarks → Prop) :
    (coupledMarkPair p p0 pHalf).mass (fun x => event x.2) =
      let bern := bernoulli p p0 (by linarith)
      (independentPair bern bern).mass event := by
  dsimp only
  rw [← mass_map (coupledMarkPair p p0 pHalf)]
  apply mass_eq_of_point_masses
  intro target
  simp only [mass_map]
  exact coupledMarkPair_mass_snd_point p p0 pHalf target

theorem coupledMarkPair_mismatch_le (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (first : Bool) :
    (coupledMarkPair p p0 pHalf).mass (fun x => pairMarkAt x.1 first ≠ pairMarkAt x.2 first) ≤ 2*p^2 := by
  cases first <;> simp [coupledMarkPair, pairMarkAt, mass, expectation, weightedSum] <;>
    nlinarith [sq_nonneg p]

theorem coupledMarkPair_union_le (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (first : Bool) :
    (coupledMarkPair p p0 pHalf).mass
      (fun x => pairMarkAt x.1 first = true ∨ pairMarkAt x.2 first = true) ≤ 2*p := by
  have h : p*(1-p) ≥ 0 := mul_nonneg p0 (by linarith)
  cases first <;> simp [coupledMarkPair, pairMarkAt, mass, expectation, weightedSum] <;>
    nlinarith [sq_nonneg p]

theorem coupledMarkSingleton_mismatch (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (coupledMarkSingleton p p0 p1).mass (fun x => x.1.1 ≠ x.2.1) = p := by
  rw [coupledMarkSingleton, mass_map]
  simp [bernoulli, mass, expectation, weightedSum]

theorem coupledMarkSingleton_union (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (coupledMarkSingleton p p0 p1).mass (fun x => x.1.1 = true ∨ x.2.1 = true) = p := by
  rw [coupledMarkSingleton, mass_map]
  simp [bernoulli, mass, expectation, weightedSum]

end

end WeakTotalColoring.VirtualAuxiliary

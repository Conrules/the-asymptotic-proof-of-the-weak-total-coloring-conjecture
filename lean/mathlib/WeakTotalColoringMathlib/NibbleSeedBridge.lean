import WeakTotalColoring.SeededMatching
import WeakTotalColoringMathlib.NibbleWitnessDegree
import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators

universe u

namespace Talagrand.NibbleConcentration

open RealFiniteProbability

private theorem seed_pair_mass {cap : Nat} (rates : Nibble.RoundRates cap)
    (d : Fin (cap + 1)) (a b : Bool) :
    rates.law.mass (fun seed => decide (seed.1 = a ∧ seed.2 d = b)) =
      rates.proposalLaw.mass (fun x => decide (x = a)) *
        (rates.trialLaw d).mass (fun x => decide (x = b)) := by
  let first := rates.proposalLaw
  let rest := FiniteProbability.independentTrials rates.trialLaw
  let B := (rates.trialLaw d).mass (fun x => decide (x = b))
  unfold Nibble.RoundRates.law
  rw [FiniteProbability.mass_product]
  have factors : (fun p : Bool => rest.mass (fun coin =>
        decide (p = a ∧ coin d = b))) = fun p => B * (if p = a then 1 else 0) := by
    funext p
    by_cases eq : p = a
    · simp only [eq, true_and, if_true, Rat.mul_one]
      exact FiniteProbability.mass_coordinate (domain := fun _ => Bool) rates.trialLaw d
        (fun x => decide (x = b))
    · simp [eq, FiniteProbability.mass_const]
  change first.expectation (fun p => rest.mass (fun coin => decide (p = a ∧ coin d = b))) = _
  rw [factors, FiniteProbability.expectation_mul_left, Rat.mul_comm B]
  congr 1
  unfold FiniteProbability.mass
  simp [first]

private theorem bernoulli_mass_cast {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) :
    ((FiniteProbability.bernoulli p p0 p1).mass (fun x => decide (x = b)) : ℝ) =
      (bernoulli (p : ℝ) (by exact_mod_cast p0) (by exact_mod_cast p1)).mass (fun x => x = b) := by
  cases b <;>
    simp [FiniteProbability.bernoulli, FiniteProbability.mass, FiniteProbability.expectation,
      FiniteProbability.weightedSum, bernoulli, mass, expectation, weightedSum, Rat.cast_sub]

/-- Put the proposal and veto-trial bits in two disjoint coordinate blocks. -/
def proposalTrialCoordinates (n : Nat) : RoundCoordinates (Fin n) (n + n) where
  proposal := Fin.castAdd n
  trial := Fin.natAdd n

theorem proposalTrialCoordinates_separated (n : Nat) :
    RoundCoordinates.Separated (proposalTrialCoordinates n) := by
  constructor
  · intro i j same
    have eq : i.val = j.val := congrArg (fun x : Fin (n + n) => x.val) same
    exact Fin.ext eq
  · intro i j same
    have eq := congrArg Fin.val same
    apply Fin.ext
    change n + i.val = n + j.val at eq
    omega
  · intro i j conflict
    have eq := congrArg Fin.val conflict
    change i.val = n + j.val at eq
    have hi := i.isLt
    omega

def bitsFromSeeds {n cap : Nat} (degree : Fin n → Fin (cap + 1))
    (seed : Fin n → Nibble.RoundSeed cap) : Fin (n + n) → Bool :=
  Fin.addCases (fun i => (seed i).1) (fun i => (seed i).2 (degree i))

def roundBitProbability {n cap : Nat} (rates : Nibble.RoundRates cap) (degree : Fin n → Fin (cap + 1)) :
    Fin (n + n) → ℝ :=
  Fin.addCases (fun _ => (rates.proposal : ℝ)) (fun i => (rates.keep (degree i) : ℝ))

theorem roundBitProbability_nonneg {n cap : Nat} (rates : Nibble.RoundRates cap)
    (degree : Fin n → Fin (cap + 1)) (i : Fin (n + n)) : 0 ≤ roundBitProbability rates degree i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [roundBitProbability] using (show (0 : ℝ) ≤ (rates.proposal : ℝ) by exact_mod_cast rates.proposal_nonneg)
  · intro j
    simpa only [roundBitProbability, Fin.addCases_right] using
      (show (0 : ℝ) ≤ (rates.keep (degree j) : ℝ) by exact_mod_cast rates.keep_nonneg (degree j))

theorem roundBitProbability_le_one {n cap : Nat} (rates : Nibble.RoundRates cap)
    (degree : Fin n → Fin (cap + 1)) (i : Fin (n + n)) : roundBitProbability rates degree i ≤ 1 := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [roundBitProbability] using (show (rates.proposal : ℝ) ≤ 1 by exact_mod_cast rates.proposal_le_one)
  · intro j
    simpa only [roundBitProbability, Fin.addCases_right] using
      (show (rates.keep (degree j) : ℝ) ≤ 1 by exact_mod_cast rates.keep_le_one (degree j))

private theorem bitsFromSeeds_eq_iff {n cap : Nat} (degree : Fin n → Fin (cap + 1))
    (seed : Fin n → Nibble.RoundSeed cap) (bits : Fin (n + n) → Bool) :
    bitsFromSeeds degree seed = bits ↔ ∀ i, (seed i).1 = bits (Fin.castAdd n i) ∧
      (seed i).2 (degree i) = bits (Fin.natAdd n i) := by
  constructor
  · intro eq i
    exact ⟨by simpa [bitsFromSeeds] using congrFun eq (Fin.castAdd n i),
      by simpa only [bitsFromSeeds, Fin.addCases_right] using congrFun eq (Fin.natAdd n i)⟩
  · intro h
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i; simpa [bitsFromSeeds] using (h i).1
    · intro i; simpa only [bitsFromSeeds, Fin.addCases_right] using (h i).2

/-- Once the preceding state fixes every conflict-degree index, the
selected proposal and trial bits of the rational seed law are independent
Bernoulli draws with the same probabilities as the real round model. -/
theorem round_seed_mass_eq_bernoulli {n cap : Nat} (rates : Nibble.RoundRates cap)
    (degree : Fin n → Fin (cap + 1)) (event : (Fin (n + n) → Bool) → Prop) :
    (FiniteProbability.independentTrials (fun _ : Fin n => rates.law)).toReal.mass
      (fun seed => event (bitsFromSeeds degree seed)) =
      (bernoulliTrials (roundBitProbability rates degree) (roundBitProbability_nonneg rates degree)
        (roundBitProbability_le_one rates degree)).mass event := by
  let P := (FiniteProbability.independentTrials (fun _ : Fin n => rates.law)).toReal
  change P.mass (fun seed => event (bitsFromSeeds degree seed)) = _
  rw [← P.mass_map]
  apply mass_eq_of_point_masses
  intro target
  rw [mass_map]
  let one := fun (i : Fin n) (seed : Nibble.RoundSeed cap) =>
    seed.1 = target (Fin.castAdd n i) ∧ seed.2 (degree i) = target (Fin.natAdd n i)
  have events : (fun seed => bitsFromSeeds degree seed = target) = fun seed => ∀ i, one i (seed i) := by
    funext seed
    exact propext (bitsFromSeeds_eq_iff degree seed target)
  have equivalence : P.mass (fun seed => ∀ i, one i (seed i)) =
      (independentTrials (fun _ : Fin n => rates.law.toReal)).mass (fun seed => ∀ i, one i (seed i)) :=
    FiniteProbability.expectation_toReal_independentTrials _ _
  have componentEq : (fun x : Fin (n + n) → Bool => x = target) = fun x => ∀ j, x j = target j := by
    funext x
    exact propext ⟨fun h j => congrFun h j, fun h => funext h⟩
  rw [events, equivalence, mass_all_coordinates, componentEq, bernoulliTrials,
    mass_all_coordinates _ (fun j b => b = target j), Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let pre := target (Fin.castAdd n i)
  let trial := target (Fin.natAdd n i)
  have exactEvent : one i = fun seed => decide (seed.1 = pre ∧ seed.2 (degree i) = trial) = true := by
    funext seed
    simp [one, pre, trial]
  rw [exactEvent, FiniteProbability.mass_toReal, seed_pair_mass, Rat.cast_mul]
  unfold Nibble.RoundRates.proposalLaw Nibble.RoundRates.trialLaw
  rw [bernoulli_mass_cast, bernoulli_mass_cast]
  simp only [roundBitProbability, Fin.addCases_left, Fin.addCases_right, pre, trial]

end Talagrand.NibbleConcentration
end
end WeakTotalColoring

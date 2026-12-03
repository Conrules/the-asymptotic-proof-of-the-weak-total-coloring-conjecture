import WeakTotalColoring.CoordinateRoundSelection
import WeakTotalColoringMathlib.CoordinateMixingConcentration
import WeakTotalColoringMathlib.MixingConcentration

namespace WeakTotalColoring.CoordinateKempeMixing

open FiniteProbability BinaryCoordinateMixing

noncomputable section
universe u v

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable {Test : Type v} [DecidableEq Test]

def coordinateRounds (D : Nat) : Nat := (D + 1).log2

def weightedAllowance (D : Nat) (δ wMax : ℚ) : ℚ :=
  1000 * wMax * MixingPotentials.logarithmicReserve D / δ

def collisionMeanBound (D : Nat) (initial deviation : ℚ) : ℚ :=
  initial + (D : ℚ) + (coordinateRounds D : ℚ) *
    (((binaryExponents (D + 1)).length : ℚ) * deviation)

/-- Jointly select the complete coordinate history. The hypotheses are finite
numeric inequalities for the local lemma, singleton cap, and group-score tails. -/
theorem exists_coordinate_history
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (large : 2 ≤ D)
    (tests : List Test) (weights : Test → V → ℚ) (targets : Test → Fin (D + 1)) (nodup : tests.Nodup)
    (wMax : Test → ℚ) (wPositive : ∀ i ∈ tests, 0 < wMax i)
    (wBound : ∀ i ∈ tests, ∀ x, 0 ≤ weights i x ∧ weights i x ≤ wMax i)
    (δ : ℚ) (hδ : 0 < δ) (hδUpper : δ ≤ 1)
    (K initialCollision deviation : ℚ) (deviationPositive : 0 < deviation)
    (initial : ∀ v, localPotential old regular 0 v ≤ initialCollision)
    (singletonTests : ∀ v c, ∃ i ∈ tests,
      weights i = (fun x => if G.Adj v x then 1 else 0) ∧ targets i = c ∧
      ∀ j ≤ coordinateRounds D, MixingPotentials.repeatedBound (1 + δ) (weightedAllowance D δ (wMax i))
        (MixingPotentials.potential regular (weights i) (kernel 0 (targets i)) old) j ≤ K)
    (sites incidences : Nat)
    (bounded : ∀ i ∈ tests, (weightScope (G := G) weights i).length ≤ sites)
    (reuse : ∀ x, (tests.filter (fun i => decide (weights i x ≠ 0))).length ≤ incidences)
    (small : ∀ j < coordinateRounds D,
      let deg := max sites (D + D * D) * (2 * (incidences + (D + D * D) * (activeGroups D j).length))
      4 * (1 / (D : ℚ) ^ (50 : Nat)) * ((deg : ℚ) + 1) ≤ 1)
    (candidateCap : Nat → Nat → Nat)
    (rounded : ∀ j < coordinateRounds D, ∀ group ∈ activeGroups D j,
      K ≤ (candidateCap j group : ℚ) * remainingWeight (group - j))
    (growth : ∀ j < coordinateRounds D, ∀ group ∈ activeGroups D j,
      (50 * MixingPotentials.logarithmicReserve D) *
        (4 * ((8 * candidateCap j group + 1 : Nat) : ℚ) * remainingWeight (group - (j + 1)) *
          (collisionMeanBound D initialCollision deviation + deviation)) ≤ deviation ^ (2 : Nat)) :
    ∃ history : Nat → MixingPotentials.Coin G D → Bool,
      HistoryGood old regular tests weights targets (1 + δ) (fun i => weightedAllowance D δ (wMax i))
        deviation history (coordinateRounds D) := by
  let add := fun i => weightedAllowance D δ (wMax i)
  let p := 1 / (D : ℚ) ^ (50 : Nat)
  have factorNonneg : (0 : ℚ) ≤ 1 + δ := by positivity
  have deviationNonneg := deviationPositive.le
  refine exists_history_of_round_extension old regular tests weights targets (1 + δ) add deviation
    (coordinateRounds D) ?_
  intro history j before good
  let current := coloringAfter old history j
  let weightBound := fun i =>
    (1 + δ) * MixingPotentials.potential regular (weights i) (kernel j (targets i)) current + add i
  let groupMean := fun v group => (KempeRound.law G (D + 1)).expectation (fun bits =>
    groupScore (recolor current j bits) regular (j + 1) group v)
  let collisionBound := fun v group => groupMean v group + deviation
  have weightMass : ∀ i ∈ tests, (KempeRound.law G (D + 1)).mass
      (MixingPotentials.exceeds current regular (partner j) (weights i)
        (kernel (j + 1) (targets i)) (partner_involutive j) (weightBound i)) ≤ p := by
    intro i hi
    have tail := MixingPotentials.exceeds_mass_le_inversePow current regular (partner j) (weights i)
      (kernel (j + 1) (targets i)) (partner_involutive j) (wMax i) δ (MixingPotentials.logarithmicReserve D)
      (wPositive i hi) hδ hδUpper (wBound i hi) (kernel_unit (j + 1) (targets i))
      D large (MixingPotentials.logarithmicReserve_exponential D (by omega))
    rw [show MixingPotentials.average (kernel (j + 1) (targets i)) (partner j) = kernel j (targets i)
      from funext (kernel_average_partner j (targets i))] at tail
    exact tail
  have hSingleton : ∀ v c, singletonNeighborhoodPotential current regular j v c ≤ K := by
    intro v c
    obtain ⟨i, hi, eqWeight, eqTarget, reserve⟩ := singletonTests v c
    rw [singletonNeighborhoodPotential_eq_potential, ← eqWeight, ← eqTarget]
    have h := weightedPotential_of_good_history old regular tests weights targets (1 + δ) add deviation
      history j good factorNonneg i hi
    exact h.trans (reserve j before.le)
  have collisionMass : ∀ v group, group ∈ activeGroups D j →
      (KempeRound.law G (D + 1)).mass
        (groupScoreExceeds current regular j group v (collisionBound v group)) ≤ p := by
    intro v group member
    have active := activeGroups_lt member
    have hCount := groupNeighbors_length_le_of_singletons current regular j group K (candidateCap j group)
      hSingleton (rounded j before group member)
    have hMean : groupMean v group ≤ collisionMeanBound D initialCollision deviation := by
      have first := next_group_mean_of_good_history old regular tests weights targets (1 + δ) add deviation
        history j good deviationNonneg v group (List.mem_filter.mp member).1
      have hRounds : (j : ℚ) ≤ (coordinateRounds D : ℚ) := by exact_mod_cast before.le
      have final := mul_le_mul_of_nonneg_right hRounds
        (show 0 ≤ (((binaryExponents (D + 1)).length : ℚ) * deviation) by positivity)
      rw [regular v] at first
      dsimp [collisionMeanBound]
      exact first.trans (add_le_add (add_le_add (initial v) (le_refl _)) final)
    exact groupScoreExceeds_mass_le_inversePow current regular j group v active (candidateCap j group)
      hCount deviation (collisionMeanBound D initialCollision deviation) deviationPositive D 50 large
      (MixingPotentials.logarithmicReserve D)
      (MixingPotentials.logarithmicReserve_exponential D (by omega)) hMean (growth j before group member)
  exact exists_mixed_round current regular j tests weights targets weightBound collisionBound p
    sites incidences nodup bounded reuse (small j before) weightMass collisionMass

end
end WeakTotalColoring.CoordinateKempeMixing

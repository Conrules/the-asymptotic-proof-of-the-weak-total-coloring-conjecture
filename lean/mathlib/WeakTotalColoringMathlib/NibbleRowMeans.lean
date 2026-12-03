import WeakTotalColoringMathlib.NibbleSeededRounds
import WeakTotalColoringMathlib.MatchingRowConcentration

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical
open Nibble

universe u v

variable {n cap : Nat} {Slot : Type u} {Seed : Type v} {R : Relations (Fin n)}

private theorem length_filter_cast_eq_indicators (row : List Slot) (event : Slot → Bool) :
    (((row.filter event).length : Nat) : ℚ) =
      (row.map fun z => if event z then (1 : ℚ) else 0).sum := by
  induction row with
  | nil => simp
  | cons z row ih =>
    cases h : event z <;>
      simp [h, ih, Nat.cast_add, add_comm]

theorem uncoveredCount_cast_eq_indicators (state : State R) (incident : Fin n → Slot → Prop)
    (row : List Slot) :
    (state.uncoveredCount incident row : ℚ) =
      (row.map fun z => if decide (¬ state.CoversSlot incident z) then (1 : ℚ) else 0).sum := by
  let event := fun z => decide (¬ state.CoversSlot incident z)
  change (((row.filter (fun z => @decide (¬ state.CoversSlot incident z) (Classical.propDecidable _))).length :
      Nat) : ℚ) = (row.map fun z => if event z then (1 : ℚ) else 0).sum
  have same : row.filter (fun z => @decide (¬ state.CoversSlot incident z) (Classical.propDecidable _)) =
      row.filter event := by
    apply List.filter_congr
    intro z _
    exact decide_eq_decide.mpr Iff.rfl
  rw [same]
  exact length_filter_cast_eq_indicators row event

/-- Linearity of expectation turns the uncovered-slot marginal bound
into the real mean bound used by the row-level concentration theorem. -/
theorem finalUncovered_expectation_le_of_marginals
    (H : MultiHypergraph Slot (Fin n)) (rules : Nat → LocalRule R Seed) (initial : State R)
    (rounds : Nat) (fallback : Seed) (trials : Fin n → FiniteProbability (Fin rounds → Seed))
    (row : List Slot) (q : ℚ)
    (marginals : ∀ z ∈ row, (FiniteProbability.independentTrials trials).mass (fun stream =>
      decide (¬ (LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds).CoversSlot
        (fun i s => H.contains i s = true) z)) ≤ q) :
    (FiniteProbability.independentTrials trials).toReal.expectation
      (finalUncovered H rules initial rounds fallback row) ≤ (row.length : ℝ)*(q : ℝ) := by
  let P := FiniteProbability.independentTrials trials
  let stateOf := fun stream => LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds
  let miss := fun z stream => decide (¬ (stateOf stream).CoversSlot (fun i s => H.contains i s = true) z)
  have rational := expected_uncovered_count_le P row miss q marginals
  have eq : finalUncovered H rules initial rounds fallback row =
      (fun stream => ((row.map fun z => if miss z stream then (1 : ℚ) else 0).sum : ℝ)) := by
    funext stream
    have h := congrArg (fun x : ℚ => (x : ℝ))
      (uncoveredCount_cast_eq_indicators (stateOf stream) (fun i s => H.contains i s = true) row)
    simpa only [finalUncovered, Rat.cast_natCast] using h
  rw [eq, FiniteProbability.expectation_toReal]
  exact_mod_cast rational

/-- Under a calibrated schedule, the expected uncovered count in
any row is at most its size times the checked one-slot bound. The
seed law and the statistic are the inputs to the final row selection. -/
theorem seeded_finalUncovered_expectation_le
    (H : MultiHypergraph Slot (Fin n)) (C : ItemConflicts (Fin n))
    (conflictNeighbors : Fin n → List (Fin n))
    (rightNeighbors : ∀ i j, j ∈ conflictNeighbors i ↔ (H.nibbleRelations C).conflicts i j)
    (boundedConflict : ∀ i, (conflictNeighbors i).length ≤ cap)
    (nodupConflict : ∀ i, (conflictNeighbors i).Nodup)
    (slots : Fin n → Finset Slot)
    {k ℓ : Nat} (geometry : ∀ state : State (H.nibbleRelations C), RoundHostGeometry state Finset.univ
      (fun i z => H.contains i z = true) slots k ℓ)
    (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ (H.nibbleRelations C).Neighbor i j)
    (graphCap : Nat) (positiveCap : 0 < graphCap) (bounded : ∀ i, (neighbors i).length ≤ graphCap)
    (initial : State (H.nibbleRelations C)) (rounds : Nat) (fallback : RoundSeed cap) (row : List Slot)
    (anchors : ∀ z ∈ row, ∃ i, z ∈ slots i)
    (h w : Nat → ℚ) (γ : Nat → ℝ) (ε : ℚ) (ε0 : 0 ≤ ε) (stay_nonnegative : 0 ≤ 1-ε/2)
    (admissible : ∀ t < rounds, 0 < h t ∧ ε < h t ∧ ε*w t ≤ 1)
    (initialGood : ∀ test : DegreeTest n Slot,
      test.Passes (fun i z => H.contains i z = true) (h 0 : ℝ) (γ 0) (w 0 : ℝ) initial)
    (step : ∀ t < rounds, SmallRoundParameters (k : ℝ) (h t : ℝ) (γ t) (ε : ℝ) (w t : ℝ))
    (bands : ∀ t < rounds, RoundBandTransfer k (h t : ℝ) (γ t) (w t : ℝ) (ε : ℝ)
      (h (t+1) : ℝ) (γ (t+1)) (w (t+1) : ℝ))
    (Q : Nat → Nat) (θ : Nat → ℝ) (η : ℚ) (η0 : 0 ≤ η)
    (cutoff : ∀ t < rounds, 4 ≤ Q t) (mixed_le : ∀ t < rounds, ℓ ≤ Q t)
    (exception : ∀ t < rounds, localCountBound k (h t : ℝ) (w t : ℝ)*(graphCap : ℝ)^2*((k : ℝ)+1)*
      Real.exp (-(Q t : ℝ)/4) ≤ θ t)
    (large : ∀ t < rounds, 1000 * Real.sqrt
      ((localWitnessBound k (Q t) : ℝ)*localCountBound k (h t : ℝ) (w t : ℝ)) +
      2000*(localWitnessBound k (Q t) : ℝ) + 1000*θ t*localCountBound k (h t : ℝ) (w t : ℝ) <
      oneRoundTolerance k (h t : ℝ) (γ t) (ε : ℝ) (w t : ℝ))
    (failure : ∀ t < rounds, localFailureBound k (Q t) (h t : ℝ) (γ t) (ε : ℝ) (w t : ℝ) (θ t) ≤ (η : ℝ)) :
    let rules := fun _ => seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict
    let draw := seededScheduleDraw (n := n) cap rounds h w ε ε0 admissible fallback
    let q : ℚ := (1-ε/2)^rounds + (rounds : ℚ) * (((graphCap^(3*rounds)*(k+1) : Nat) : ℚ)*η)
    (FiniteProbability.independentTrials (independentTimeSeeds draw rounds)).toReal.expectation
      (finalUncovered H rules initial rounds fallback row) ≤ (row.length : ℝ)*(q : ℝ) := by
  dsimp only
  apply finalUncovered_expectation_le_of_marginals
  intro z membership
  obtain ⟨anchor, attached⟩ := anchors z membership
  exact seeded_uncovered_mass_le conflictNeighbors rightNeighbors boundedConflict nodupConflict
    (fun i s => H.contains i s = true) slots geometry neighbors adjacent graphCap positiveCap bounded
    initial rounds fallback z anchor attached h w γ ε ε0 stay_nonnegative admissible initialGood
    step bands Q θ η η0 cutoff mixed_le exception large failure

end
end WeakTotalColoring.Talagrand.NibbleConcentration

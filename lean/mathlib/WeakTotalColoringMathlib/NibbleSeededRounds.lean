import WeakTotalColoringMathlib.NibbleSeededStability

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical
open Nibble

universe u

variable {n cap : Nat} {Slot : Type u} {R : Relations (Fin n)}

private theorem mass_decide_le_of_canonical {Ω : Type u} (P : FiniteProbability Ω)
    (event : Ω → Prop) (d : DecidablePred event) {bound : ℚ}
    (normal : P.mass (fun x => @decide (event x) (Classical.propDecidable _)) ≤ bound) :
    P.mass (fun x => @decide (event x) (d x)) ≤ bound := by
  have same : (fun x => @decide (event x) (d x)) =
      (fun x => @decide (event x) (Classical.propDecidable _)) := by
    funext x
    exact congrArg (fun e : Decidable (event x) => @decide (event x) e) (Subsingleton.elim _ _)
  rwa [same]

private theorem complementary_mass_eq {Ω : Type u} (P : RealFiniteProbability Ω) (event : Ω → Prop) :
    P.mass (fun x => ¬ event x) = 1 - P.mass event := by
  have h : P.mass (fun x => ¬ event x) + P.mass event = 1 := by
    unfold RealFiniteProbability.mass
    rw [← P.expectation_add]
    calc
      _ = P.expectation (fun _ => (1 : ℝ)) := by
        apply P.expectation_congr_of_almostSure
        intro row _ _
        by_cases xEvent : event row.1 <;> simp [xEvent]
      _ = _ := P.expectation_const _
  linarith

/-- Good degree tests give a one-step probability of remaining
uncovered at most 1−ε/2 for the actual rational seed law. -/
theorem seeded_good_slot_stay_le
    (conflictNeighbors : Fin n → List (Fin n))
    (rightNeighbors : ∀ i j, j ∈ conflictNeighbors i ↔ R.conflicts i j)
    (boundedConflict : ∀ i, (conflictNeighbors i).length ≤ cap)
    (nodup : ∀ i, (conflictNeighbors i).Nodup)
    (state : State R) (incident : Fin n → Slot → Prop) (slots : Fin n → Finset Slot)
    {k ℓ : Nat} (geometry : RoundHostGeometry state Finset.univ incident slots k ℓ)
    {h ε w : ℚ} {γ : ℝ} (step : SmallRoundParameters (k : ℝ) (h : ℝ) γ (ε : ℝ) (w : ℝ))
    (h0 : 0 < h) (ε0 : 0 ≤ ε) (εlt : ε < h) (loss : ε*w ≤ 1)
    (root : Slot)
    (degree : (h : ℝ)*(1-γ) ≤ ((liveThrough state Finset.univ incident root).card : ℝ))
    (degrees : RoundRegionDegreeBounds state Finset.univ (slotRow state incident Finset.univ root)
      incident slots (h : ℝ) γ (w : ℝ)) :
    (FiniteProbability.independentTrials (fun _ : Fin n =>
        (RoundRates.calibrated cap h w ε h0 ε0 εlt loss).law)).mass
      (fun seeds => decide (¬ ((seededRule conflictNeighbors
        (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict).applyRound state seeds).CoversSlot
          incident root)) ≤ 1-ε/2 := by
  let law := seededCalibratedLaw conflictNeighbors rightNeighbors boundedConflict state nodup h w ε h0 ε0 εlt loss
  let coordinates := proposalTrialCoordinates n
  let event := fun bits => state.Covered incident (coordinates.input bits).proposal
    (coordinates.input bits).trial root
  have covered := fixed_slot_round_coverage geometry step law (proposalTrialCoordinates_separated n)
    root degree degrees
  have lawEq := seeded_successor_mass_eq conflictNeighbors rightNeighbors boundedConflict state nodup
    h w ε h0 ε0 εlt loss (fun next => ¬ next.CoversSlot incident root)
  have bound : law.measure.mass (fun bits => ¬ (state.round (coordinates.input bits).proposal
      (coordinates.input bits).trial).CoversSlot incident root) ≤ 1-(ε : ℝ)/2 := by
    calc
      _ ≤ law.measure.mass (fun bits => ¬ event bits) := by
        apply law.measure.mass_mono_of_almostSure
        rintro row _ _ uncovered ⟨i, incid, accepted⟩
        exact uncovered ⟨i, .inr accepted, incid⟩
      _ = 1-law.measure.mass event := complementary_mass_eq law.measure event
      _ ≤ _ := by linarith only [covered]
  have result := lawEq.trans_le bound
  let P := FiniteProbability.independentTrials (fun _ : Fin n =>
    (RoundRates.calibrated cap h w ε h0 ε0 εlt loss).law)
  let uncovered := fun seeds => ¬ ((seededRule conflictNeighbors
    (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict).applyRound state seeds).CoversSlot incident root
  have normal : P.mass (fun seeds => @decide (uncovered seeds) (Classical.propDecidable _)) ≤ 1-ε/2 := by
    exact_mod_cast result
  exact mass_decide_le_of_canonical P uncovered _ normal

/-- Time seeds from the calibrated law; the values beyond the finite
execution horizon are immaterial. -/
def seededScheduleDraw (cap rounds : Nat) (h w : Nat → ℚ) (ε : ℚ) (ε0 : 0 ≤ ε)
    (admissible : ∀ t < rounds, 0 < h t ∧ ε < h t ∧ ε*w t ≤ 1)
    (fallback : RoundSeed cap) (t : Nat) (_i : Fin n) : FiniteProbability (RoundSeed cap) :=
  if ht : t < rounds then
    (RoundRates.calibrated cap (h t) (w t) ε
      (admissible t ht).1 ε0 (admissible t ht).2.1 (admissible t ht).2.2).law
  else FiniteProbability.point fallback

/-- The final target's uncovered probability for the calibrated
matching rounds. The hypothesis on next bands permits rational centers;
the other numerical inputs are the explicit per-round cutoffs. -/
theorem seeded_uncovered_mass_le
    (conflictNeighbors : Fin n → List (Fin n))
    (rightNeighbors : ∀ i j, j ∈ conflictNeighbors i ↔ R.conflicts i j)
    (boundedConflict : ∀ i, (conflictNeighbors i).length ≤ cap)
    (nodupConflict : ∀ i, (conflictNeighbors i).Nodup)
    (incident : Fin n → Slot → Prop) (slots : Fin n → Finset Slot)
    {k ℓ : Nat} (geometry : ∀ state : State R, RoundHostGeometry state Finset.univ incident slots k ℓ)
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (graphCap : Nat) (positiveCap : 0 < graphCap) (bounded : ∀ i, (neighbors i).length ≤ graphCap)
    (initial : State R) (rounds : Nat) (fallback : RoundSeed cap) (target : Slot)
    (anchor : Fin n) (targetIncidence : target ∈ slots anchor)
    (h w : Nat → ℚ) (γ : Nat → ℝ) (ε : ℚ) (ε0 : 0 ≤ ε) (stay_nonnegative : 0 ≤ 1-ε/2)
    (admissible : ∀ t < rounds, 0 < h t ∧ ε < h t ∧ ε*w t ≤ 1)
    (initialGood : ∀ test : DegreeTest n Slot,
      test.Passes incident (h 0 : ℝ) (γ 0) (w 0 : ℝ) initial)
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
    (FiniteProbability.independentTrials (independentTimeSeeds draw rounds)).mass (fun stream =>
      decide (¬ (LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds).CoversSlot
        incident target)) ≤ (1-ε/2)^rounds + (rounds : ℚ) *
      (((graphCap^(3*rounds)*(k+1) : Nat) : ℚ)*η) := by
  let rules : Nat → LocalRule R (RoundSeed cap) := fun _ =>
    seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict
  let draw := seededScheduleDraw (n := n) cap rounds h w ε ε0 admissible fallback
  let passes : Nat → DegreeTest n Slot → State R → Prop := fun t test =>
    DegreeTest.Passes incident (h t : ℝ) (γ t) (w t : ℝ) test
  have draw_eq (t : Nat) (before : t < rounds) : draw t = fun _ : Fin n =>
      (RoundRates.calibrated cap (h t) (w t) ε (admissible t before).1 ε0
        (admissible t before).2.1 (admissible t before).2.2).law := by
    funext i
    simp [draw, seededScheduleDraw, before]
  have bound := uncovered_mass_le_from_shrinking_tests rules draw initial rounds 3 fallback incident target
    neighbors adjacent [anchor] (degreeTestsAt slots) passes (fun test _ => initialGood test)
    graphCap (k+1) positiveCap bounded (fun i => by
      rw [degreeTestsAt_length, (geometry initial).uniform i])
    η (1-ε/2) η0 stay_nonnegative
  have oneTest : ∀ t < rounds, ∀ state root, ∀ test ∈ degreeTestsAt slots root,
      (∀ i, R.Within 3 root i → ∀ checked ∈ degreeTestsAt slots i, passes t checked state) →
      (FiniteProbability.independentTrials (draw t)).mass (fun seed =>
        decide (¬ passes (t+1) test ((rules t).applyRound state seed))) ≤ η := by
    intro t before state root test tested localGood
    obtain ⟨h0, εlt, loss⟩ := admissible t before
    let law := seededCalibratedLaw conflictNeighbors rightNeighbors boundedConflict state nodupConflict
      (h t) (w t) ε h0 ε0 εlt loss
    have one := real_degree_test_failure_le (geometry state) (step t before) law neighbors adjacent graphCap
      bounded (bands t before) (cutoff t before) (mixed_le t before) (exception t before)
      (large t before) root test tested localGood
    have transport := seeded_successor_mass_eq conflictNeighbors rightNeighbors boundedConflict state nodupConflict
      (h t) (w t) ε h0 ε0 εlt loss (fun next => ¬ passes (t+1) test next)
    have realBound := transport.trans_le (one.trans (failure t before))
    let P := FiniteProbability.independentTrials (fun _ : Fin n =>
      (RoundRates.calibrated cap (h t) (w t) ε h0 ε0 εlt loss).law)
    let violates := fun seeds => ¬ passes (t+1) test ((rules t).applyRound state seeds)
    have raw : P.mass (fun seeds => @decide (violates seeds) (Classical.propDecidable _)) ≤ η := by
      exact_mod_cast realBound
    have rationalBound : P.mass (fun seeds => decide (¬ passes (t+1) test ((rules t).applyRound state seeds))) ≤ η :=
      mass_decide_le_of_canonical P violates _ raw
    rw [draw_eq t before]
    exact rationalBound
  have cover : ∀ t < rounds, ∀ state,
      PassesOn (shrinkingTests neighbors (degreeTestsAt slots) [anchor] rounds 3 t) (passes t) state →
      ¬ state.CoversSlot incident target →
      (FiniteProbability.independentTrials (draw t)).mass (fun seed =>
        decide (¬ ((rules t).applyRound state seed).CoversSlot incident target)) ≤ 1-ε/2 := by
    intro t before state good uncovered
    have localGood : ∀ i, R.Within 3 anchor i → ∀ test ∈ degreeTestsAt slots i, passes t test state := by
      intro i near test tested
      have radius : 3 ≤ 3*(rounds-t) := by omega
      have padded := R.within_join near (R.within_self (3*(rounds-t)-3) i)
      rw [show 3+(3*(rounds-t)-3) = 3*(rounds-t) by omega] at padded
      apply good test
      exact (mem_shrinkingTests R neighbors adjacent (degreeTestsAt slots) [anchor] rounds 3 t test).mpr
        ⟨anchor, List.mem_cons_self, i, padded, tested⟩
    have rootPass := localGood anchor (R.within_self 3 anchor) (.slot target)
      (slot_mem_degreeTestsAt slots targetIncidence)
    have degree : (h t : ℝ)*(1-γ t) ≤ ((liveThrough state Finset.univ incident target).card : ℝ) := by
      rcases rootPass with covered | bounds
      · exact (uncovered covered).elim
      · exact bounds.1
    have rowNear : ∀ i ∈ slotRow state incident Finset.univ target, R.Neighbor anchor i := by
      intro i hi
      exact .inl (((geometry state).intersection anchor i).mpr
        ⟨target, ((geometry state).slots_exact anchor target).mp targetIncidence,
          (Finset.mem_filter.mp hi).2.2⟩)
    have degrees := region_bounds_of_degreeTests (geometry state) rowNear localGood
    obtain ⟨h0, εlt, loss⟩ := admissible t before
    have rationalBound := seeded_good_slot_stay_le conflictNeighbors rightNeighbors boundedConflict nodupConflict
      state incident slots (geometry state) (step t before) h0 ε0 εlt loss target degree degrees
    rw [draw_eq t before]
    exact rationalBound
  simpa [rules, draw] using bound oneTest cover

end
end WeakTotalColoring.Talagrand.NibbleConcentration

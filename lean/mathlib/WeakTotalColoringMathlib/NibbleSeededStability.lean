import WeakTotalColoringMathlib.NibbleRoundStability
import WeakTotalColoringMathlib.NibbleCalibratedRates
import WeakTotalColoring.NibbleLocalizedRounds

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability
open Nibble

universe u

variable {n cap : Nat} {Slot : Type u} {R : Relations (Fin n)}

section SeedProjection

variable (conflictNeighbors : Fin n → List (Fin n))
variable (rightNeighbors : ∀ i j, j ∈ conflictNeighbors i ↔ R.conflicts i j)
variable (boundedConflict : ∀ i, (conflictNeighbors i).length ≤ cap)

private theorem fullConflict_eq_conflictRow (state : State R) (i : Fin n) :
    conflictingProposals state Finset.univ (fun _ => True) i = conflictRow state Finset.univ i := by
  ext j
  rw [mem_conflictingProposals]
  change _ ↔ j ∈ Finset.univ.filter (fun z => state.live z ∧ R.conflicts i z)
  rw [Finset.mem_filter]
  simp

include rightNeighbors in
theorem conflict_index_eq_conflictRow (nodup : ∀ i, (conflictNeighbors i).Nodup)
    (state : State R) (i : Fin n) :
    (conflictDegreeIndex conflictNeighbors boundedConflict state i).val =
      (conflictRow state Finset.univ i).card := by
  have sets : (conflictNeighbors i).toFinset.filter state.live =
      conflictRow state Finset.univ i := by
    ext j
    simp only [Finset.mem_filter, List.mem_toFinset, rightNeighbors]
    change R.conflicts i j ∧ state.live j ↔
      j ∈ Finset.univ.filter (fun z => state.live z ∧ R.conflicts i z)
    rw [Finset.mem_filter]
    simp [and_comm]
  have h := (nodup i).card_eq_countP (P := state.live)
  rw [sets, List.countP_eq_length_filter] at h
  exact h.symm

variable (state : State R)

/-- Projecting the seed's proposal and live-degree-selected trial bit
gives precisely the proposal and trial predicates used in the finite
Bernoulli analysis. -/
theorem seededRound_eq_bitRound (seeds : Fin n → RoundSeed cap) :
    (seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict).applyRound
        state seeds =
      let input := (proposalTrialCoordinates n).input
        (bitsFromSeeds (conflictDegreeIndex conflictNeighbors boundedConflict state) seeds)
      state.round input.proposal input.trial := by
  let input := (proposalTrialCoordinates n).input
    (bitsFromSeeds (conflictDegreeIndex conflictNeighbors boundedConflict state) seeds)
  change (seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict).applyRound
    state seeds = state.round input.proposal input.trial
  have hPropose : (fun i => (seeds i).1 = true) = input.proposal := by
    funext i
    simp [input, proposalTrialCoordinates, RoundCoordinates.input, bitsFromSeeds]
  have hTrial : (fun i => (seeds i).2 (conflictDegreeIndex conflictNeighbors boundedConflict state i) = true) =
      input.trial := by
    funext i
    simp only [input, proposalTrialCoordinates, RoundCoordinates.input, bitsFromSeeds, Fin.addCases_right]
  unfold LocalRule.applyRound seededRule
  change state.round (fun i => (seeds i).1 = true)
    (fun i => (seeds i).2 (conflictDegreeIndex conflictNeighbors boundedConflict state i) = true) = _
  rw [hPropose, hTrial]

include rightNeighbors in
/-- The real round law induced by the rational calibrated seed factory. -/
def seededCalibratedLaw (nodup : ∀ i, (conflictNeighbors i).Nodup) (h w ε : ℚ)
    (h0 : 0 < h) (ε0 : 0 ≤ ε) (εlt : ε < h) (loss : ε*w ≤ 1) :
    CalibratedRoundLaw (proposalTrialCoordinates n) state Finset.univ (h : ℝ) (ε : ℝ) (w : ℝ) where
  rate := roundBitProbability (RoundRates.calibrated cap h w ε h0 ε0 εlt loss)
    (conflictDegreeIndex conflictNeighbors boundedConflict state)
  nonnegative := roundBitProbability_nonneg _ _
  atMostOne := roundBitProbability_le_one _ _
  proposal i := by
    simp [roundBitProbability, proposalTrialCoordinates, RoundRates.calibrated]
  calibrated i _live degree := by
    have hcard := conflict_index_eq_conflictRow conflictNeighbors rightNeighbors boundedConflict nodup state i
    have hbound : ((conflictDegreeIndex conflictNeighbors boundedConflict state i).val : ℝ) ≤
        (w : ℝ)*(h : ℝ) := by rw [hcard]; exact degree
    have law := RoundRates.calibrated_keep_mul_pow_cast cap h w ε h0 ε0 εlt loss
      (conflictDegreeIndex conflictNeighbors boundedConflict state i) hbound
    simp only [roundBitProbability, proposalTrialCoordinates, Fin.addCases_right,
      fullConflict_eq_conflictRow]
    rw [← hcard]
    have proposal_eq : ((RoundRates.calibrated cap h w ε h0 ε0 εlt loss).proposal : ℝ) =
        (ε : ℝ)/(h : ℝ) := by simp [RoundRates.calibrated]
    dsimp only at law
    rw [proposal_eq] at law
    exact law

/-- Real probabilities of one seeded state update agree with the
product Bernoulli analysis, for an arbitrary successor test. -/
theorem seeded_successor_mass_eq (nodup : ∀ i, (conflictNeighbors i).Nodup) (h w ε : ℚ)
    (h0 : 0 < h) (ε0 : 0 ≤ ε) (εlt : ε < h) (loss : ε*w ≤ 1) (event : State R → Prop) :
    let law := seededCalibratedLaw conflictNeighbors rightNeighbors boundedConflict state nodup h w ε h0 ε0 εlt loss
    ((FiniteProbability.independentTrials (fun _ : Fin n =>
        (RoundRates.calibrated cap h w ε h0 ε0 εlt loss).law)).mass (fun seeds => decide (event
          ((seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict).applyRound
            state seeds))) : ℝ) =
      law.measure.mass (fun bits => event (state.round
        ((proposalTrialCoordinates n).input bits).proposal ((proposalTrialCoordinates n).input bits).trial)) := by
  dsimp only
  rw [← FiniteProbability.mass_toReal]
  let rates := RoundRates.calibrated cap h w ε h0 ε0 εlt loss
  let degree := conflictDegreeIndex conflictNeighbors boundedConflict state
  let eventOnBits := fun bits => event (state.round
    ((proposalTrialCoordinates n).input bits).proposal ((proposalTrialCoordinates n).input bits).trial)
  have exactEvent : (fun seeds : Fin n → RoundSeed cap => decide (event
      ((seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict).applyRound
        state seeds)) = true) = (fun seeds => eventOnBits (bitsFromSeeds degree seeds)) := by
    funext seeds
    rw [seededRound_eq_bitRound conflictNeighbors rightNeighbors boundedConflict state seeds]
    simp [eventOnBits, degree]
  rw [exactEvent]
  exact round_seed_mass_eq_bernoulli rates degree eventOnBits

end SeedProjection

/-- The two types of regularity test in the matching iteration. -/
inductive DegreeTest (n : Nat) (Slot : Type u) where
  | item : Fin n → DegreeTest n Slot
  | slot : Slot → DegreeTest n Slot

def degreeTestsAt (slots : Fin n → Finset Slot) (i : Fin n) : List (DegreeTest n Slot) :=
  DegreeTest.item i :: (slots i).toList.map DegreeTest.slot

theorem item_mem_degreeTestsAt (slots : Fin n → Finset Slot) (i : Fin n) :
    DegreeTest.item i ∈ degreeTestsAt slots i := List.mem_cons_self

theorem slot_mem_degreeTestsAt (slots : Fin n → Finset Slot) {i : Fin n} {z : Slot}
    (hz : z ∈ slots i) : DegreeTest.slot z ∈ degreeTestsAt slots i :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩)

theorem degreeTestsAt_length (slots : Fin n → Finset Slot) (i : Fin n) :
    (degreeTestsAt slots i).length = (slots i).card + 1 := by
  simp [degreeTestsAt]

/-- Removed roots satisfy the test. Every live item or uncovered slot
is tested against the current degree bounds. -/
def DegreeTest.Passes (incident : Fin n → Slot → Prop) (h γ w : ℝ)
    (test : DegreeTest n Slot) (state : State R) : Prop :=
  match test with
  | .item i => ¬ state.live i ∨ ((conflictRow state Finset.univ i).card : ℝ) ≤ w*h
  | .slot z => state.CoversSlot incident z ∨
    (h*(1-γ) ≤ ((liveThrough state Finset.univ incident z).card : ℝ) ∧
      ((liveThrough state Finset.univ incident z).card : ℝ) ≤ h*(1+γ))

section DegreeGeometry

variable {state : State R} {incident : Fin n → Slot → Prop} {slots : Fin n → Finset Slot}
variable {k ℓ : Nat} (geometry : RoundHostGeometry state Finset.univ incident slots k ℓ)
variable {h γ w : ℝ}

private theorem mem_witnessRegionItems {A : Type u} (relations : Relations A)
    (items row : Finset A) (i : A) :
    i ∈ witnessRegionItems (R := relations) items row ↔
      i ∈ items ∧ ∃ j ∈ row, relations.Within 2 j i := Finset.mem_filter

include geometry in
private theorem coversSlot_not_live {i : Fin n} {z : Slot} (atZ : incident i z)
    (live : state.live i) (covered : state.CoversSlot incident z) : False := by
  obtain ⟨j, selected, atJ⟩ := covered
  exact (state.live_compatible selected live).1 ((geometry.intersection j i).mpr ⟨z, atJ, atZ⟩)

include geometry in
/-- The tests at item distance at most three from an anchor give all
previous-round degree bounds needed by a row adjacent to that anchor. -/
theorem region_bounds_of_degreeTests {row : Finset (Fin n)} {anchor : Fin n}
    (adjacent : ∀ i ∈ row, R.Neighbor anchor i)
    (good : ∀ i, R.Within 3 anchor i → ∀ test ∈ degreeTestsAt slots i,
      test.Passes incident h γ w state) :
    RoundRegionDegreeBounds state Finset.univ row incident slots h γ w := by
  have inRegion (i : Fin n) (hi : i ∈ witnessRegionItems (R := R)
      (Finset.univ.filter state.live) row) : state.live i ∧ R.Within 3 anchor i := by
    obtain ⟨live, j, hj, near⟩ := (mem_witnessRegionItems R _ row i).mp hi
    exact ⟨(Finset.mem_filter.mp live).2, j, adjacent j hj, near⟩
  constructor
  · intro z hz
    obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
    have near := inRegion i hi
    have test := good i near.2 (.slot z) (slot_mem_degreeTestsAt slots hz)
    rcases test with covered | degrees
    · exact (coversSlot_not_live geometry ((geometry.slots_exact i z).mp hz) near.1 covered).elim
    · exact degrees
  · intro i hi
    have near := inRegion i hi
    have test := good i near.2 (.item i) (item_mem_degreeTestsAt slots i)
    exact test.elim (fun hdead => (hdead near.1).elim) id

end DegreeGeometry

/-- A next-round interval may be enlarged outward, allowing a rational
choice of the center in the next calibrated seed law. -/
structure RoundBandTransfer (k : Nat) (h γ w ε nextH nextγ nextW : ℝ) : Prop where
  lower : nextH*(1-nextγ) ≤ nextHeight k h ε w*(1-γ*(1+20*(k : ℝ)*ε))
  upper : nextHeight k h ε w*(1+γ*(1+20*(k : ℝ)*ε)) ≤ nextH*(1+nextγ)
  conflict : (1-ε/2)*w*nextHeight k h ε w ≤ nextW*nextH

private theorem next_slot_degree_eq (state : State R) (incident : Fin n → Slot → Prop)
    (root : Slot) (x : BitOutcome (n+n)) :
    let coordinates := proposalTrialCoordinates n
    let next := state.round (coordinates.input x).proposal (coordinates.input x).trial
    nextDegree state incident Finset.univ coordinates.input root x =
      ((liveThrough next Finset.univ incident root).card : ℝ) := by
  let coordinates := proposalTrialCoordinates n
  let next := state.round (coordinates.input x).proposal (coordinates.input x).trial
  let active := fun i => next.live i ∧ incident i root
  have natEq := (Finset.univ : Finset (Fin n)).nodup_toList.card_eq_countP (P := active)
  rw [Finset.toList_toFinset, List.countP_eq_length_filter] at natEq
  change ((State.count (Finset.univ : Finset (Fin n)).toList active : Nat) : ℝ) =
    (((Finset.univ : Finset (Fin n)).filter active).card : ℝ)
  have hNat : State.count (Finset.univ : Finset (Fin n)).toList active =
      ((Finset.univ : Finset (Fin n)).filter active).card := by
    rw [natEq]
    unfold State.count
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    exact congrArg (fun d : Decidable (active i) => @decide (active i) d) (Subsingleton.elim _ _)
  exact_mod_cast hNat

private theorem next_item_degree_eq (state : State R) (root : Fin n) (x : BitOutcome (n+n)) :
    let coordinates := proposalTrialCoordinates n
    let next := state.round (coordinates.input x).proposal (coordinates.input x).trial
    nextConflictDegree state Finset.univ coordinates.input root x =
      ((conflictRow next Finset.univ root).card : ℝ) := by
  let coordinates := proposalTrialCoordinates n
  let next := state.round (coordinates.input x).proposal (coordinates.input x).trial
  change (((conflictRow state Finset.univ root).filter next.live).card : ℝ) =
    ((conflictRow next Finset.univ root).card : ℝ)
  apply congrArg (fun f : Finset (Fin n) => (f.card : ℝ))
  ext j
  constructor
  · intro h
    obtain ⟨previous, live⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, live, (Finset.mem_filter.mp previous).2.2⟩
  · intro h
    obtain ⟨_, live, conflict⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, live.1, conflict⟩, live⟩

private theorem localExceptionEnvelope_le_of_graph (state : State R) (row : Finset (Fin n))
    (slots : Fin n → Finset Slot) (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j) (graphCap k Q : Nat)
    (bounded : ∀ i, (neighbors i).length ≤ graphCap) (rank : ∀ i, (slots i).card ≤ k)
    {B : ℝ} (rowBound : (row.card : ℝ) ≤ B) :
    localExceptionEnvelope R (Finset.univ.filter state.live) row slots Q ≤
      B*(graphCap : ℝ)^2*((k : ℝ)+1)*Real.exp (-(Q : ℝ)/4) := by
  have count := witnessRegion_test_count_le (R := R) (Finset.univ.filter state.live)
    row slots neighbors graphCap k adjacent bounded rank
  have countR : ((witnessRegionSlots (R := R) (Finset.univ.filter state.live) row slots).card : ℝ) +
      ((witnessRegionItems (R := R) (Finset.univ.filter state.live) row).card : ℝ) ≤
      (row.card : ℝ)*(graphCap : ℝ)^2*((k : ℝ)+1) := by exact_mod_cast count
  unfold localExceptionEnvelope
  refine mul_le_mul_of_nonneg_right (countR.trans ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rowBound (sq_nonneg _)) (by positivity)

section OneTest

variable {state : State R} {incident : Fin n → Slot → Prop} {slots : Fin n → Finset Slot}
variable {k ℓ : Nat} {h γ ε w : ℝ}
variable (geometry : RoundHostGeometry state Finset.univ incident slots k ℓ)
variable (step : SmallRoundParameters (k : ℝ) h γ ε w)
variable (law : CalibratedRoundLaw (proposalTrialCoordinates n) state Finset.univ h ε w)

include step in
private theorem slot_bound_of_band (z : Slot)
    (upper : ((liveThrough state Finset.univ incident z).card : ℝ) ≤ h*(1+γ)) :
    ((slotRow state incident Finset.univ z).card : ℝ) ≤ localCountBound k h w := by
  have k0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  change ((liveThrough state Finset.univ incident z).card : ℝ) ≤ _
  unfold localCountBound
  calc
    _ ≤ h*(1+γ) := upper
    _ ≤ h*(2*((k : ℝ)+w+2)) :=
      mul_le_mul_of_nonneg_left (by linarith [step.conflict_nonneg, step.gamma_le]) step.height_pos.le
    _ = _ := by ring

include step in
private theorem item_bound_of_band (i : Fin n)
    (upper : ((conflictRow state Finset.univ i).card : ℝ) ≤ w*h) :
    ((conflictRow state Finset.univ i).card : ℝ) ≤ localCountBound k h w := by
  have k0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  unfold localCountBound
  exact upper.trans (mul_le_mul_of_nonneg_right (by linarith [step.conflict_nonneg]) step.height_pos.le)

include geometry step law in
/-- Every scheduled degree test has the manuscript's one-round
failure bound once all tests within item radius three hold. -/
theorem real_degree_test_failure_le
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (graphCap : Nat) (bounded : ∀ i, (neighbors i).length ≤ graphCap)
    {H' γ' w' : ℝ} (bands : RoundBandTransfer k h γ w ε H' γ' w')
    {Q : Nat} (cutoff : 4 ≤ Q) (mixed_le : ℓ ≤ Q) {θ : ℝ}
    (exception : localCountBound k h w*(graphCap : ℝ)^2*((k : ℝ)+1)*Real.exp (-(Q : ℝ)/4) ≤ θ)
    (large : 1000 * Real.sqrt ((localWitnessBound k Q : ℝ)*localCountBound k h w) +
      2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k h w <
      oneRoundTolerance k h γ ε w)
    (anchor : Fin n) (test : DegreeTest n Slot) (tested : test ∈ degreeTestsAt slots anchor)
    (good : ∀ i, R.Within 3 anchor i → ∀ test ∈ degreeTestsAt slots i, test.Passes incident h γ w state) :
    law.measure.mass (fun bits => ¬ test.Passes incident H' γ' w' (state.round
      ((proposalTrialCoordinates n).input bits).proposal ((proposalTrialCoordinates n).input bits).trial)) ≤
      localFailureBound k Q h γ ε w θ := by
  let coordinates := proposalTrialCoordinates n
  let P := law.measure
  let successor := fun bits : BitOutcome (n+n) => state.round (coordinates.input bits).proposal
    (coordinates.input bits).trial
  have separated := proposalTrialCoordinates_separated n
  have θ0 : 0 ≤ θ := by
    have w0 := step.conflict_nonneg
    have h0 := step.height_pos
    have positive : 0 ≤ localCountBound k h w*(graphCap : ℝ)^2*((k : ℝ)+1)*Real.exp (-(Q : ℝ)/4) := by
      unfold localCountBound
      positivity
    exact positive.trans exception
  have bound0 : 0 ≤ localFailureBound k Q h γ ε w θ := by unfold localFailureBound; positivity
  have initial := good anchor (R.within_self 3 anchor) test tested
  cases test with
  | item i =>
    have i_eq : i = anchor := by
      rcases List.mem_cons.mp tested with atHead | atTail
      · cases atHead
        rfl
      · obtain ⟨_, _, impossible⟩ := List.mem_map.mp atTail
        cases impossible
    subst i
    by_cases active : state.live anchor
    · have current : ((conflictRow state Finset.univ anchor).card : ℝ) ≤ w*h :=
        initial.elim (fun impossible => (impossible active).elim) id
      let row := conflictRow state Finset.univ anchor
      have rowClose : ∀ i ∈ row, R.Neighbor anchor i := fun _ hi => .inr (Finset.mem_filter.mp hi).2.2
      have region := region_bounds_of_degreeTests geometry rowClose good
      have localTail := localExceptionEnvelope_le_of_graph state row slots neighbors adjacent graphCap k Q
        bounded (fun i => (geometry.uniform i).le) (item_bound_of_band step anchor current)
      have tail := fixed_item_round_stability geometry step law separated anchor active current region
        cutoff mixed_le (localTail.trans exception) large
      apply le_trans (P.mass_mono_of_almostSure ?_) tail
      intro entry _ _ failure
      have above : H'*w' < ((conflictRow (successor entry.1) Finset.univ anchor).card : ℝ) := by
        apply lt_of_not_ge
        intro ok
        exact failure (.inr (by linarith only [ok]))
      rw [next_item_degree_eq]
      exact bands.conflict.trans_lt (by linarith only [above])
    · apply le_trans (P.mass_mono_of_almostSure (b := fun _ => False) ?_) (by simpa using bound0)
      intro entry _ _ failure
      exact failure (.inl (fun live => active live.1))
  | slot z =>
    have hSlot : z ∈ slots anchor := by
      rcases List.mem_cons.mp tested with atHead | atTail
      · cases atHead
      · obtain ⟨s, hs, eq⟩ := List.mem_map.mp atTail
        cases eq
        exact Finset.mem_toList.mp hs
    rcases initial with covered | current
    · apply le_trans (P.mass_mono_of_almostSure (b := fun _ => False) ?_) (by simpa using bound0)
      intro entry _ _ failure
      obtain ⟨i, selected, atSlot⟩ := covered
      exact failure (.inl ⟨i, .inl selected, atSlot⟩)
    · let row := slotRow state incident Finset.univ z
      have rowClose : ∀ i ∈ row, R.Neighbor anchor i := by
        intro i hi
        exact .inl ((geometry.intersection anchor i).mpr
          ⟨z, (geometry.slots_exact anchor z).mp hSlot, (Finset.mem_filter.mp hi).2.2⟩)
      have region := region_bounds_of_degreeTests geometry rowClose good
      have localTail := localExceptionEnvelope_le_of_graph state row slots neighbors adjacent graphCap k Q
        bounded (fun i => (geometry.uniform i).le) (slot_bound_of_band step z current.2)
      have tail := fixed_slot_round_stability geometry step law separated z current region
        cutoff mixed_le (localTail.trans exception) large
      apply le_trans (P.mass_mono_of_almostSure ?_) tail
      intro entry _ _ failure
      have noCover : ¬ (successor entry.1).CoversSlot incident z := fun cover => failure (.inl cover)
      refine ⟨?_, ?_⟩
      · rintro ⟨i, atSlot, accepted⟩
        exact noCover ⟨i, .inr accepted, atSlot⟩
      · rw [next_slot_degree_eq]
        by_cases below : ((liveThrough (successor entry.1) Finset.univ incident z).card : ℝ) <
            nextHeight k h ε w*(1-γ*(1+20*(k : ℝ)*ε))
        · exact .inl below
        · right
          apply lt_of_not_ge
          intro upper
          exact failure (.inr ⟨bands.lower.trans (le_of_not_gt below), upper.trans bands.upper⟩)

end OneTest

end
end WeakTotalColoring.Talagrand.NibbleConcentration

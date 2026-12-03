import WeakTotalColoring.NibbleTimeSeeds
import WeakTotalColoring.NibbleProbability

namespace WeakTotalColoring
namespace Nibble

open FiniteProbability

universe u v w

variable {n : Nat} {Seed : Type u} {Test : Type v} {Slot : Type w}
variable {R : Relations (Fin n)}

/-- A list of local tests checked at a particular stage. -/
def PassesOn {Ω : Type u} (tests : List Test) (passes : Test → Ω → Prop) (state : Ω) : Prop :=
  ∀ test ∈ tests, passes test state

open Classical in
/-- Carry an absorbing flag for any failure of the prescribed tests. -/
noncomputable def roundWithTests (rules : Nat → LocalRule R Seed) (tests : Nat → List Test)
    (passes : Nat → Test → State R → Prop) (t : Nat) (prior : State R × Bool) (seeds : Fin n → Seed) :
    State R × Bool :=
  let next := (rules t).applyRound prior.1 seeds
  (next, prior.2 || decide (¬ PassesOn (tests (t+1)) (passes (t+1)) next))

open Classical in
private noncomputable def pending (rounds : Nat) (incident : Fin n → Slot → Prop) (target : Slot)
    (t : Nat) (state : State R × Bool) : Bool :=
  decide (t ≤ rounds ∧ state.2 = false ∧ ¬ state.1.CoversSlot incident target)

private theorem coversSlot_round (rule : LocalRule R Seed) (state : State R) (seeds : Fin n → Seed)
    (incident : Fin n → Slot → Prop) (target : Slot) (covered : state.CoversSlot incident target) :
    (rule.applyRound state seeds).CoversSlot incident target := by
  obtain ⟨i, selected, atSlot⟩ := covered
  exact ⟨i, .inl selected, atSlot⟩

private theorem pending_of_pending_next
    (rules : Nat → LocalRule R Seed) (tests : Nat → List Test) (passes : Nat → Test → State R → Prop)
    (rounds t : Nat) (incident : Fin n → Slot → Prop) (target : Slot)
    (frame : State R × Bool) (seeds : Fin n → Seed)
    (next : pending rounds incident target (t+1) (roundWithTests rules tests passes t frame seeds) = true) :
    pending rounds incident target t frame = true := by
  classical
  obtain ⟨ht, clean, uncovered⟩ := of_decide_eq_true next
  change (frame.2 || _) = false at clean
  exact decide_eq_true ⟨by omega, (Bool.or_eq_false_iff.mp clean).1,
    fun covered => uncovered (coversSlot_round (rules t) frame.1 seeds incident target covered)⟩

open Classical in
private theorem bad_test_union_le {Ω : Type u} (P : FiniteProbability Ω)
    (tests : List Test) (passes : Test → Ω → Prop) (η : Rat)
    (single : ∀ test ∈ tests, P.mass (fun x => decide (¬ passes test x)) ≤ η) :
    P.mass (fun x => decide (¬ PassesOn tests passes x)) ≤ (tests.length : Rat) * η := by
  classical
  induction tests with
  | nil => simp [PassesOn, mass_const]
  | cons test tests ih =>
    let first := fun x => decide (¬ passes test x)
    let rest := fun x => decide (¬ PassesOn tests passes x)
    have pointwise : ∀ x, decide (¬ PassesOn (test :: tests) passes x) = true → (first x || rest x) = true := by
      intro x h
      have bad := of_decide_eq_true h
      by_cases hp : passes test x
      · apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        intro tail
        apply bad
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hp
        · exact tail j hj
      · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hp))
    have tail := ih (fun j hj => single j (List.mem_cons_of_mem _ hj))
    have h0 := single test List.mem_cons_self
    calc
      _ ≤ P.mass (fun x => first x || rest x) := P.mass_mono pointwise
      _ ≤ P.mass first + P.mass rest := P.mass_or_le _ _
      _ ≤ η + (tests.length : Rat) * η :=
        Rat.le_trans (Rat.add_le_add_right.mpr h0) (Rat.add_le_add_left.mpr tail)
      _ = (((test :: tests).length : Nat) : Rat) * η := by
        rw [List.length_cons, Rat.natCast_add, Rat.add_mul, Rat.add_comm η]
        rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]

private theorem runSeedArray_test_projection
    (rules : Nat → LocalRule R Seed) (tests : Nat → List Test) (passes : Nat → Test → State R → Prop)
    (initial : State R × Bool) (rounds : Nat) (stream : Fin n → Fin rounds → Seed) :
    (runSeedArray (roundWithTests rules tests passes) initial rounds stream).1 =
      runSeedArray (fun t => (rules t).applyRound) initial.1 rounds stream := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    change (rules t).applyRound (runSeedArray _ initial t (fun i j => stream i j.castSucc)).1 _ =
      (rules t).applyRound (runSeedArray _ initial.1 t (fun i j => stream i j.castSucc)) _
    rw [ih]

open Classical in
/-- One-round local failure probabilities accumulate additively along
a scheduled family of tests. Until a failure, an uncovered target
survives each round with probability at most stay. -/
theorem uncovered_mass_le_from_staged_tests
    (rules : Nat → LocalRule R Seed) (draw : Nat → Fin n → FiniteProbability Seed)
    (initial : State R) (rounds : Nat) (fallback : Seed)
    (incident : Fin n → Slot → Prop) (target : Slot)
    (tests : Nat → List Test) (passes : Nat → Test → State R → Prop)
    (starting : PassesOn (tests 0) (passes 0) initial)
    (testCap : Nat) (η stay : Rat) (η0 : 0 ≤ η) (stay0 : 0 ≤ stay)
    (size : ∀ t < rounds, (tests (t+1)).length ≤ testCap)
    (oneTest : ∀ t < rounds, ∀ state,
      PassesOn (tests t) (passes t) state → ∀ test ∈ tests (t+1),
        (independentTrials (draw t)).mass (fun seed =>
          decide (¬ passes (t+1) test ((rules t).applyRound state seed))) ≤ η)
    (coverage : ∀ t < rounds, ∀ state, PassesOn (tests t) (passes t) state →
      ¬ state.CoversSlot incident target →
      (independentTrials (draw t)).mass (fun seed =>
        decide (¬ ((rules t).applyRound state seed).CoversSlot incident target)) ≤ stay) :
    (independentTrials (independentTimeSeeds draw rounds)).mass (fun stream =>
      decide (¬ (LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds).CoversSlot
        incident target)) ≤ stay ^ rounds + (rounds : Rat) * ((testCap : Rat) * η) := by
  classical
  let init : State R × Bool := (initial, false)
  let start := point init
  let update := roundWithTests rules tests passes
  let K := seedTransition draw update
  let pending : Nat → State R × Bool → Bool := pending rounds incident target
  let budget := (testCap : Rat) * η
  have budget0 : 0 ≤ budget := Rat.mul_nonneg Rat.natCast_nonneg η0
  have valid (t : Nat) : (start.evolve K t).AlmostSure (fun frame =>
      frame.2 = false → PassesOn (tests t) (passes t) frame.1) := by
    cases t with
    | zero =>
      intro row membership _ _
      change row ∈ [(init, (1 : Rat))] at membership
      rw [List.mem_singleton] at membership
      simpa [membership, init] using starting
    | succ t =>
      apply almostSure_bind
      intro row _ _
      apply almostSure_map
      intro seeds _ _ healthy
      change (row.1.2 || decide (¬ PassesOn (tests (t+1)) (passes (t+1))
        ((rules t).applyRound row.1.1 seeds.1))) = false at healthy
      exact Classical.not_not.mp (of_decide_eq_false (Bool.or_eq_false_iff.mp healthy).2)
  have violation (t : Nat) (within : t ≤ rounds) :
      (start.evolve K t).mass Prod.snd ≤ (t : Rat)*budget := by
    induction t with
    | zero => simp [start, init]
    | succ t ih =>
      let prior := start.evolve K t
      have before : t < rounds := by omega
      have conditional : prior.AlmostSure (fun frame =>
          (K t frame).mass Prod.snd ≤ (if frame.2 then 1 else 0) + budget) := by
        intro row hr hw
        cases tag : row.1.2
        · have oldGood := valid t row hr hw tag
          have bound := bad_test_union_le (independentTrials (draw t)) (tests (t+1))
            (fun test seeds => passes (t+1) test ((rules t).applyRound row.1.1 seeds)) η
            (oneTest t before row.1.1 oldGood)
          have countLe := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (size t before)) η0
          change (seedTransition draw update t row.1).mass Prod.snd ≤ _
          rw [seedTransition, mass_map]
          simp only [update, roundWithTests, tag, Bool.false_or, Bool.false_eq_true, if_false, Rat.zero_add]
          apply Rat.le_trans _ (Rat.le_trans bound countLe)
          apply mass_mono
          intro seeds good
          exact decide_eq_true (of_decide_eq_true good)
        · exact Rat.le_trans ((K t row.1).mass_le_one _) (by
            simpa only [if_true, Rat.add_zero] using Rat.add_le_add_left.mpr budget0)
      have unfoldNext : (start.evolve K (t+1)).mass Prod.snd =
          prior.expectation (fun frame => (K t frame).mass Prod.snd) :=
        start.expectation_evolve_succ K t (fun frame => if frame.2 then 1 else 0)
      have stage := prior.expectation_mono_of_almostSure conditional
      rw [prior.expectation_add, prior.expectation_const, prior.expectation_indicator] at stage
      rw [unfoldNext]
      apply Rat.le_trans stage
      have step := (Rat.add_le_add_right (c := budget)).mpr (ih (by omega))
      exact Rat.le_trans step (by
        rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
        exact Rat.le_refl)
  have oneRound : ∀ t, (start.evolve K t).AlmostSure (fun frame =>
      (K t frame).mass (pending (t+1)) ≤ if pending t frame then stay else 0) := by
    intro t row hr hw
    let frame := row.1
    change (seedTransition draw update t frame).mass (pending (t+1)) ≤ _
    rw [seedTransition, mass_map]
    let P := independentTrials (draw t)
    by_cases before : t < rounds
    · cases tag : pending t frame
      · have impossible : ∀ seeds, pending (t+1) (update t frame seeds) = true → False := by
          intro seeds h
          have old := pending_of_pending_next rules tests passes rounds t incident target frame seeds h
          change pending t frame = true at old
          rw [tag] at old
          contradiction
        have h := P.mass_mono (a := fun seeds => pending (t+1) (update t frame seeds))
          (b := fun _ => false) (fun seeds yes => (impossible seeds yes).elim)
        simpa only [tag, Bool.false_eq_true, if_false, mass_const] using h
      · have status : t ≤ rounds ∧ frame.2 = false ∧ ¬ frame.1.CoversSlot incident target :=
          of_decide_eq_true tag
        have good := valid t row hr hw status.2.1
        have remain := coverage t before frame.1 good status.2.2
        have h := P.mass_mono (a := fun seeds => pending (t+1) (update t frame seeds))
          (b := fun seeds => decide (¬ ((rules t).applyRound frame.1 seeds).CoversSlot incident target))
          (fun seeds yes => decide_eq_true (of_decide_eq_true yes).2.2)
        simpa only [tag, if_true] using Rat.le_trans h remain
    · have impossible : ∀ seeds, pending (t+1) (update t frame seeds) = true → False := by
        intro seeds yes
        have bound : t+1 ≤ rounds := (of_decide_eq_true yes).1
        omega
      have h := P.mass_mono (a := fun seeds => pending (t+1) (update t frame seeds))
        (b := fun _ => false) (fun seeds yes => (impossible seeds yes).elim)
      rw [mass_const] at h
      exact Rat.le_trans h (by cases pending t frame <;> simp [stay0])
  let uncovered := fun frame : State R × Bool => decide (¬ frame.1.CoversSlot incident target)
  have classified : ∀ frame, uncovered frame = true → (pending rounds frame || frame.2) = true := by
    intro frame remains
    cases tag : frame.2
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true ⟨Nat.le_refl _, tag, of_decide_eq_true remains⟩))
    · exact Bool.or_eq_true_iff.mpr (.inr rfl)
  have bound := uncovered_mass_le start K pending stay stay0 oneRound rounds uncovered Prod.snd
    ((rounds : Rat)*budget) classified (violation rounds (Nat.le_refl _))
  change ((point init).evolve (seedTransition draw update) rounds).mass uncovered ≤ _ at bound
  rw [mass_evolve_eq_timeSeeds] at bound
  have same : (fun stream => uncovered (runSeedArray update init rounds stream)) =
      (fun stream => decide (¬ (LocalRule.runLocal rules (timeSeeds rounds fallback stream)
        initial rounds).CoversSlot incident target)) := by
    funext stream
    unfold uncovered
    rw [runSeedArray_test_projection rules tests passes init, runSeedArray_eq_runLocal]
  rwa [same] at bound

/-- Tests attached to items within the shrinking ball of each target
anchor. The list may retain duplicate tests reached by different walks. -/
def shrinkingTests (neighbors : Fin n → List (Fin n)) (testsAt : Fin n → List Test)
    (roots : List (Fin n)) (rounds jump t : Nat) : List Test :=
  roots.flatMap (fun root =>
    (ballList neighbors (jump*(rounds-t)) root).flatMap testsAt)

theorem mem_shrinkingTests (R : Relations (Fin n)) (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j) (testsAt : Fin n → List Test)
    (roots : List (Fin n)) (rounds jump t : Nat) (test : Test) :
    test ∈ shrinkingTests neighbors testsAt roots rounds jump t ↔
      ∃ root ∈ roots, ∃ anchor, R.Within (jump*(rounds-t)) root anchor ∧ test ∈ testsAt anchor := by
  unfold shrinkingTests
  constructor
  · intro h
    obtain ⟨root, hr, reachTest⟩ := List.mem_flatMap.mp h
    obtain ⟨anchor, ha, hTest⟩ := List.mem_flatMap.mp reachTest
    exact ⟨root, hr, anchor, (mem_ballList_iff R neighbors adjacent _ _ _).mp ha, hTest⟩
  · rintro ⟨root, hr, anchor, reach, hTest⟩
    exact List.mem_flatMap.mpr ⟨root, hr, List.mem_flatMap.mpr
      ⟨anchor, (mem_ballList_iff R neighbors adjacent _ _ _).mpr reach, hTest⟩⟩

/-- All tests within a new anchor's one-round dependency radius were
included in the preceding stage's enlarged ball. -/
theorem mem_previous_shrinkingTests (R : Relations (Fin n)) (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j) (testsAt : Fin n → List Test)
    (roots : List (Fin n)) {rounds jump t : Nat} (before : t < rounds)
    {root anchor observed : Fin n} {test : Test} (start : root ∈ roots)
    (near : R.Within (jump*(rounds-(t+1))) root anchor)
    (further : R.Within jump anchor observed) (tested : test ∈ testsAt observed) :
    test ∈ shrinkingTests neighbors testsAt roots rounds jump t := by
  have total := R.within_join near further
  have steps : jump*(rounds-(t+1))+jump = jump*(rounds-t) := by
    rw [show rounds-t = rounds-(t+1)+1 by omega, Nat.mul_add, Nat.mul_one]
  rw [steps] at total
  exact (mem_shrinkingTests R neighbors adjacent testsAt roots rounds jump t test).mpr
    ⟨root, start, observed, total, tested⟩

theorem shrinkingTests_length_le (neighbors : Fin n → List (Fin n)) (testsAt : Fin n → List Test)
    (roots : List (Fin n)) (rounds jump t cap multiplicity : Nat)
    (degree : ∀ i, (neighbors i).length ≤ cap) (testBound : ∀ i, (testsAt i).length ≤ multiplicity) :
    (shrinkingTests neighbors testsAt roots rounds jump t).length ≤
      roots.length * (cap^(jump*(rounds-t))*multiplicity) := by
  unfold shrinkingTests
  apply flatMap_length_le
  intro i _
  exact Nat.le_trans (flatMap_length_le (ballList neighbors (jump*(rounds-t)) i) testsAt
    multiplicity (fun j _ => testBound j))
    (Nat.mul_le_mul_right multiplicity (ballList_length_le neighbors cap degree _ i))

open Classical in
/-- Shrinking the test radius by one local dependence radius per
round gives the fixed-target uncovered bound on the independent time
seed law. The uniform one-test error is multiplied by the total
number of scheduled test checks. -/
theorem uncovered_mass_le_from_shrinking_tests
    (rules : Nat → LocalRule R Seed) (draw : Nat → Fin n → FiniteProbability Seed)
    (initial : State R) (rounds jump : Nat) (fallback : Seed)
    (incident : Fin n → Slot → Prop) (target : Slot)
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (roots : List (Fin n)) (testsAt : Fin n → List Test) (passes : Nat → Test → State R → Prop)
    (starting : PassesOn (shrinkingTests neighbors testsAt roots rounds jump 0) (passes 0) initial)
    (degreeCap multiplicity : Nat) (capPos : 0 < degreeCap)
    (degree : ∀ i, (neighbors i).length ≤ degreeCap) (testBound : ∀ i, (testsAt i).length ≤ multiplicity)
    (η stay : Rat) (η0 : 0 ≤ η) (stay0 : 0 ≤ stay)
    (oneTest : ∀ t < rounds, ∀ state anchor, ∀ test ∈ testsAt anchor,
      (∀ i, R.Within jump anchor i → ∀ checked ∈ testsAt i, passes t checked state) →
      (independentTrials (draw t)).mass (fun seed =>
        decide (¬ passes (t+1) test ((rules t).applyRound state seed))) ≤ η)
    (coverage : ∀ t < rounds, ∀ state,
      PassesOn (shrinkingTests neighbors testsAt roots rounds jump t) (passes t) state →
      ¬ state.CoversSlot incident target →
      (independentTrials (draw t)).mass (fun seed =>
        decide (¬ ((rules t).applyRound state seed).CoversSlot incident target)) ≤ stay) :
    (independentTrials (independentTimeSeeds draw rounds)).mass (fun stream =>
      decide (¬ (LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds).CoversSlot
        incident target)) ≤ stay^rounds + (rounds : Rat) *
      (((roots.length*(degreeCap^(jump*rounds)*multiplicity) : Nat) : Rat)*η) := by
  let tests := shrinkingTests neighbors testsAt roots rounds jump
  apply uncovered_mass_le_from_staged_tests rules draw initial rounds fallback incident target tests passes
    starting (roots.length*(degreeCap^(jump*rounds)*multiplicity)) η stay η0 stay0 _ _ coverage
  · intro t _
    apply Nat.le_trans (shrinkingTests_length_le neighbors testsAt roots rounds jump _ degreeCap
      multiplicity degree testBound)
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right capPos
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · intro t before state good test scheduled
    obtain ⟨root, hr, anchor, near, present⟩ :=
      (mem_shrinkingTests R neighbors adjacent testsAt roots rounds jump (t+1) test).mp scheduled
    apply oneTest t before state anchor test present
    intro i further checked hChecked
    exact good checked (mem_previous_shrinkingTests R neighbors adjacent testsAt roots before hr near further hChecked)

end Nibble
end WeakTotalColoring

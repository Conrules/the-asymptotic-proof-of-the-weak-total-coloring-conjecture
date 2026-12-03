import WeakTotalColoringMathlib.OptionProposalRound
import WeakTotalColoringMathlib.FiniteResampling
import WeakTotalColoringMathlib.FiniteUniformMass
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- For a nominated option, force that option at its source and forbid
its competitors at each other source. -/
def offerTest (J : Graph (Fin n)) (e : A.Id) (x : Fin n) (offer : Option (Fin (A.row x).length)) : Bool :=
  if same : x = A.source e then
    decide (cast (congrArg (fun z => Option (Fin (A.row z).length)) same) offer = some e.2)
  else match offer with
    | none => true
    | some i => !decide (A.Competes J e ⟨x,i⟩)

theorem raw_acceptance_rectangle (J : Graph (Fin n)) (e : A.Id) :
    (fun outcome => A.proposed e outcome && A.isolated J e outcome) =
      rectangle (A.offerTest J e) := by
  funext outcome
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff, rectangle_eq_true]
  constructor
  · rintro ⟨forced, clear⟩ x
    by_cases same : x = A.source e
    · subst x
      simpa [offerTest, proposed] using forced
    · cases h : outcome x with
      | none => simp [offerTest, same]
      | some i =>
        by_cases competes : A.Competes J e ⟨x,i⟩
        · have no := A.isolated_no_competitor clear competes
          simp [proposed, h] at no
        · simp [offerTest, same, competes]
  · intro tests
    have forced : A.proposed e outcome = true := by
      simpa [offerTest, proposed] using tests (A.source e)
    refine ⟨forced, ?_⟩
    unfold isolated
    cases raw : ((A.competitors J e).toList.any (fun f => A.proposed f outcome))
    · rfl
    · obtain ⟨f, member, proposed⟩ := List.any_eq_true.mp raw
      have blocks : A.Competes J e f := (Finset.mem_filter.mp (Finset.mem_toList.mp member)).2
      have difference : A.source f ≠ A.source e := Ne.symm blocks.1
      have sf : outcome f.1 = some f.2 := of_decide_eq_true proposed
      have passed := tests (A.source f)
      simp [offerTest, difference, sf, blocks] at passed

def rowTrials (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : Fin n) :
    FiniteProbability (Option (Fin (A.row x).length)) :=
  rowProposal (A.row x).length p p0 p1

theorem raw_acceptance_conditional_expectation (J : Graph (Fin n)) {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id)
    (positive : 0 < (A.proposalLaw p p0 p1).mass (fun ω => A.proposed e ω && A.isolated J e ω))
    (f : A.Outcome → ℚ) :
    let trials := A.rowTrials p p0 p1
    let tests := A.offerTest J e
    let rectPositive : 0 < (independentTrials trials).mass (rectangle tests) :=
      A.raw_acceptance_rectangle J e ▸ positive
    ((A.proposalLaw p p0 p1).condition (fun ω => A.proposed e ω && A.isolated J e ω) positive).expectation f =
      (independentTrials (fun i => (trials i).condition (tests i)
        (rectangle_coordinate_pos trials tests rectPositive i))).expectation f := by
  let trials := A.rowTrials p p0 p1
  let tests := A.offerTest J e
  have eq := A.raw_acceptance_rectangle J e
  have rectPositive : 0 < (independentTrials trials).mass (rectangle tests) := eq ▸ positive
  have expected := expectation_condition_rectangle trials tests rectPositive f
  have conditionEq : ((A.proposalLaw p p0 p1).condition (fun ω => A.proposed e ω && A.isolated J e ω)
        positive).expectation f =
      ((independentTrials trials).condition (rectangle tests) rectPositive).expectation f := by
    change ((independentTrials trials).condition
      (fun ω => A.proposed e ω && A.isolated J e ω) positive).expectation f = _
    simp only [expectation_condition, eq, tests]
  exact conditionEq.trans expected

private def blockedRow (J : Graph (Fin n)) (e : A.Id) (x : Fin n) : Finset (Fin (A.row x).length) :=
  Finset.univ.filter (fun i => A.Competes J e ⟨x,i⟩)

private theorem blockedRow_card (J : Graph (Fin n)) (e : A.Id) (x : Fin n) :
    (A.blockedRow J e x).card ≤ 2 := by
  let embed : Fin (A.row x).length ↪ A.Id := ⟨fun i => (⟨x,i⟩ : A.Id), fun _ _ eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩
  have subset : (A.blockedRow J e x).map embed ⊆ (A.sourceOptions x).filter (A.Competes J e) := by
    intro f mem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_filter.mpr ⟨A.mem_sourceOptions.mpr rfl, (Finset.mem_filter.mp hi).2⟩
  have le := (Finset.card_le_card subset).trans (A.competitor_row_card_le_two J e x)
  rw [Finset.card_map] at le
  exact le

/-- At every source other than the forced one, conditional resampling is
required with probability at most twice the proposal probability of
a single option. -/
theorem offerTest_reject_mass_le (J : Graph (Fin n)) {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id) (x : Fin n) (different : x ≠ A.source e) :
    (A.rowTrials p p0 p1 x).mass (fun f => !A.offerTest J e x f) ≤
      2 * p / ((A.row x).length : ℚ) := by
  let P := A.rowTrials p p0 p1 x
  let bad := A.blockedRow J e x
  let sourceMatches := fun i (v : Option (Fin (A.row x).length)) => v = some i
  have layout : (fun v => (!A.offerTest J e x v) = true) =
      (fun v => ∃ i ∈ bad, sourceMatches i v) := by
    funext v
    apply propext
    cases v with
    | none => simp [offerTest, different, sourceMatches]
    | some i => simp [offerTest, different, sourceMatches, bad, blockedRow]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← mass_toReal, layout]
  have union := P.toReal.mass_exists_finset_le bad sourceMatches
  have eq (i : Fin (A.row x).length) :
      P.toReal.mass (sourceMatches i) = (p : ℝ) / ((A.row x).length : ℝ) := by
    rw [real_mass_as_rat]
    have eventEq (v : Option (Fin (A.row x).length)) :
        @decide (sourceMatches i v) (Classical.propDecidable _) = decide (v = some i) := by
      apply Bool.eq_iff_iff.mpr
      simp [sourceMatches]
    rw [show (fun v => @decide (sourceMatches i v) (Classical.propDecidable _)) =
      (fun v => decide (v = some i)) from funext eventEq,
      show P.mass (fun v => decide (v = some i)) = p / ((A.row x).length : ℚ)
        from rowProposal_mass (A.row x).length p0 p1 i, Rat.cast_div, Rat.cast_natCast]
  have pR : (0 : ℝ) ≤ p := by exact_mod_cast p0
  have size : (bad.card : ℝ) ≤ 2 := by exact_mod_cast A.blockedRow_card J e x
  push_cast
  calc
    _ ≤ ∑ i ∈ bad, P.toReal.mass (sourceMatches i) := union
    _ = (bad.card : ℝ) * ((p : ℝ) / ((A.row x).length : ℝ)) := by simp_rw [eq]; simp
    _ ≤ 2 * ((p : ℝ) / ((A.row x).length : ℝ)) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring

theorem offer_resampling_mismatch_le (J : Graph (Fin n)) {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id) (x : Fin n) (different : x ≠ A.source e)
    (positive : 0 < (A.rowTrials p p0 p1 x).mass (A.offerTest J e x)) :
    (resampleIfRejected (A.rowTrials p p0 p1 x) (A.offerTest J e x) positive).mass
      (fun v => decide (v.1 ≠ v.2)) ≤ 2 * p / ((A.row x).length : ℚ) :=
  (resample_mismatch_le _ _ positive).trans (A.offerTest_reject_mass_le J p0 p1 e x different)

end

end WeakTotalColoring.OptionTable


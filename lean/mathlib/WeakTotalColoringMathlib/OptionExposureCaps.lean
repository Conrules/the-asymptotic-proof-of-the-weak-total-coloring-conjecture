import WeakTotalColoringMathlib.OptionNarrowingTests
import WeakTotalColoringMathlib.OptionProposalCaps
import WeakTotalColoringMathlib.OptionRetention

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

private theorem weight_nonnegative (e : A.Id) : 0 ≤ A.weight e := by unfold weight; positivity

private theorem weight_union_le (S T : Finset A.Id) :
    (∑ e ∈ S ∪ T, A.weight e) ≤ (∑ e ∈ S, A.weight e) + (∑ e ∈ T, A.weight e) := by
  have equality := Finset.sum_union_inter (f := A.weight) (s₁ := S) (s₂ := T)
  have overlap : 0 ≤ ∑ e ∈ S ∩ T, A.weight e := Finset.sum_nonneg (fun e _ => A.weight_nonnegative e)
  linarith only [equality, overlap]

theorem weight_biUnion_le {I : Type*} (S : Finset I) (family : I → Finset A.Id) :
    (∑ e ∈ S.biUnion family, A.weight e) ≤ ∑ i ∈ S, ∑ e ∈ family i, A.weight e := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i rest notIn ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert notIn]
    exact (A.weight_union_le (family i) (rest.biUnion family)).trans (add_le_add le_rfl ih)

theorem source_weight_sum_le_one (x : Fin n) :
    (∑ e ∈ A.sourceOptions x, A.weight e) ≤ 1 := by
  cases p : (A.row x).length
  · have clear : A.sourceOptions x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have same := A.mem_sourceOptions.mp he
      obtain ⟨y,i⟩ := e
      change y = x at same
      subst y
      have h := i.isLt
      omega
    rw [clear]
    norm_num
  · exact (A.source_weight_sum x (by omega)).le

variable (J : Graph (Fin n))
variable (headBound : ∀ y, A.headLoad y ≤ 1) (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)

include headBound colorBound in
theorem termAcceptances_weight_le (test : NarrowingTest n q) (e : A.Id) :
    (∑ g ∈ A.termAcceptances J test e, A.weight g) ≤ 2 := by
  unfold headLoad at headBound
  unfold conflictLoad at colorBound
  cases test
  · exact (A.weight_union_le _ _).trans (by
      linarith only [headBound (A.head e), colorBound (A.source e) (A.color e)])
  · exact (A.weight_union_le _ _).trans (by
      linarith only [A.source_weight_sum_le_one (A.source e), colorBound (A.source e) (A.color e)])
  · exact (A.weight_union_le _ _).trans (by
      linarith only [A.source_weight_sum_le_one (A.source e), headBound (A.head e)])

include headBound colorBound in
theorem testedAcceptances_weight_le (test : NarrowingTest n q) :
    (∑ g ∈ A.testedAcceptances J test, A.weight g) ≤ 2*((A.testedOptions J test).card : ℚ) := by
  refine (A.weight_biUnion_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ A.testedOptions J test, (2 : ℚ) :=
      Finset.sum_le_sum (fun e _ => A.termAcceptances_weight_le J headBound colorBound test e)
    _ = _ := by simp [mul_comm]

def touchedCompetitors (T : Finset A.Id) : Finset A.Id :=
  T.biUnion (A.competitors J)

def secondPassOptions (test : NarrowingTest n q) (ω : A.Outcome) : Finset A.Id :=
  A.touchedCompetitors J (A.offersIn (A.testedAcceptances J test) ω)

include headBound colorBound in
theorem competitor_weight_le_two (e : A.Id) :
    (∑ g ∈ A.competitors J e, A.weight g) ≤ 2 := by
  exact (A.sum_competitors_le J e).trans (by linarith only [headBound (A.head e), colorBound (A.source e) (A.color e)])

include headBound colorBound in
theorem secondPass_weight_le (test : NarrowingTest n q) (ω : A.Outcome) :
    (∑ g ∈ A.secondPassOptions J test ω, A.weight g) ≤
      2*((A.offersIn (A.testedAcceptances J test) ω).card : ℚ) := by
  refine (A.weight_biUnion_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ A.offersIn (A.testedAcceptances J test) ω, (2 : ℚ) :=
      Finset.sum_le_sum (fun e _ => A.competitor_weight_le_two J headBound colorBound e)
    _ = _ := by simp [mul_comm]

theorem offersIn_biUnion {I : Type*} (S : Finset I) (family : I → Finset A.Id) (ω : A.Outcome) :
    A.offersIn (S.biUnion family) ω = S.biUnion (fun i => A.offersIn (family i) ω) := by
  ext e
  simp only [offersIn, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i,im,em⟩,prop⟩
    exact ⟨i,im,em,prop⟩
  · rintro ⟨i,im,em,prop⟩
    exact ⟨⟨i,im,em⟩,prop⟩

/-- The caps test the proposal classes used in the first exposure pass
and the reverse competitor classes needed for bounded differences. -/
def NarrowingGood (test : NarrowingTest n q) (cap : Nat) (ω : A.Outcome) : Prop :=
  (∀ e ∈ A.testedOptions J test, (A.offersIn (A.termAcceptances J test e) ω).card ≤ cap) ∧
  (∀ g ∈ A.touchedCompetitors J (A.testedAcceptances J test),
    (A.offersIn (A.testedAcceptances J test ∩ A.competitors J g) ω).card ≤ cap)

theorem firstPass_offer_count_le (test : NarrowingTest n q) {cap : Nat} {ω : A.Outcome}
    (good : A.NarrowingGood J test cap ω) :
    (A.offersIn (A.testedAcceptances J test) ω).card ≤ (A.testedOptions J test).card * cap := by
  rw [testedAcceptances, A.offersIn_biUnion]
  exact Finset.card_biUnion_le_card_mul _ _ _ good.1

theorem all_reverse_competitors_capped (test : NarrowingTest n q) {cap : Nat} {ω : A.Outcome}
    (good : A.NarrowingGood J test cap ω) (g : A.Id) :
    (A.offersIn (A.testedAcceptances J test ∩ A.competitors J g) ω).card ≤ cap := by
  by_cases used : g ∈ A.touchedCompetitors J (A.testedAcceptances J test)
  · exact good.2 g used
  · have no : A.testedAcceptances J test ∩ A.competitors J g = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f h
      obtain ⟨ft,fg⟩ := Finset.mem_inter.mp h
      have back := A.competes_symm J (Finset.mem_filter.mp fg).2
      exact used (Finset.mem_biUnion.mpr ⟨f,ft, Finset.mem_filter.mpr ⟨Finset.mem_univ _,back⟩⟩)
    simp [no, offersIn]

include headBound colorBound in
/-- Both passes query classes of bounded total Bernoulli mass. The
explicit union bound depends only on the size of the local test. -/
theorem narrowing_good_exception_le (test : NarrowingTest n q) {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (rate : ℝ) (rate0 : 0 ≤ rate) (cap : Nat) :
    (A.proposalLaw p p0 p1).toReal.mass (fun ω => ¬ A.NarrowingGood J test cap ω) ≤
      ((A.testedOptions J test).card + (A.touchedCompetitors J (A.testedAcceptances J test)).card : ℝ) *
        Real.exp ((p : ℝ)*2*(Real.exp rate-1) - rate*((cap+1 : Nat) : ℝ)) := by
  let P := (A.proposalLaw p p0 p1).toReal
  let S := A.testedOptions J test
  let T := A.testedAcceptances J test
  let U := A.touchedCompetitors J T
  let first := fun e (ω : A.Outcome) => cap + 1 ≤ (A.offersIn (A.termAcceptances J test e) ω).card
  let second := fun g (ω : A.Outcome) => cap + 1 ≤ (A.offersIn (T ∩ A.competitors J g) ω).card
  let error := Real.exp ((p : ℝ)*2*(Real.exp rate-1) - rate*((cap+1 : Nat) : ℝ))
  have bad : (fun ω => ¬ A.NarrowingGood J test cap ω) =
      fun ω => (∃ e ∈ S, first e ω) ∨ (∃ g ∈ U, second g ω) := by
    funext ω
    apply propext
    simp only [NarrowingGood, not_and_or, not_forall, exists_prop, not_le, first, second, S, T, U,
      Nat.succ_le_iff]
  have fmass (e : A.Id) : P.mass (first e) ≤ error := by
    simpa only [Rat.cast_ofNat] using A.proposal_class_tail (A.termAcceptances J test e) p0 p1
      (A.termAcceptances_weight_le J headBound colorBound test e) rate rate0 (cap+1)
  have smass (g : A.Id) : P.mass (second g) ≤ error := by
    have le : ∑ e ∈ T ∩ A.competitors J g, A.weight e ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun e _ _ => A.weight_nonnegative e)).trans
        (A.competitor_weight_le_two J headBound colorBound g)
    simpa only [Rat.cast_ofNat] using A.proposal_class_tail _ p0 p1 le rate rate0 (cap+1)
  rw [bad]
  calc
    _ ≤ P.mass (fun ω => ∃ e ∈ S, first e ω) + P.mass (fun ω => ∃ g ∈ U, second g ω) :=
      P.mass_or_le _ _
    _ ≤ (∑ e ∈ S, P.mass (first e)) + (∑ g ∈ U, P.mass (second g)) :=
      add_le_add (P.mass_exists_finset_le _ _) (P.mass_exists_finset_le _ _)
    _ ≤ (∑ _e ∈ S, error) + (∑ _g ∈ U, error) :=
      add_le_add (Finset.sum_le_sum (fun e _ => fmass e)) (Finset.sum_le_sum (fun g _ => smass g))
    _ = _ := by simp [S,U,T, error, add_mul]

end

end WeakTotalColoring.OptionTable


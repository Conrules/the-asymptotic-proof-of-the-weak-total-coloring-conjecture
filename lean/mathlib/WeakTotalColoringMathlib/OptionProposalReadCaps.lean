import WeakTotalColoringMathlib.OptionExposureCaps

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n)) (terms : Finset A.Id) (reads : A.Id → Finset A.Id)
variable (headBound : ∀ y, A.headLoad y ≤ 1) (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)

theorem proposalReadWeight_le (termBound : ∀ e ∈ terms, (∑ g ∈ reads e, A.weight g) ≤ 2) :
    (∑ g ∈ terms.biUnion reads, A.weight g) ≤ 2*(terms.card : ℚ) := by
  refine (A.weight_biUnion_le terms reads).trans ?_
  calc
    _ ≤ ∑ _e ∈ terms, (2 : ℚ) := Finset.sum_le_sum termBound
    _ = _ := by simp [mul_comm]

/-- The caps test the proposal classes used in the first exposure pass
and the reverse competitor classes needed for bounded differences. -/
def ProposalReadCaps (cap : Nat) (ω : A.Outcome) : Prop :=
  (∀ e ∈ terms, (A.offersIn (reads e) ω).card ≤ cap) ∧
  (∀ g ∈ A.touchedCompetitors J (terms.biUnion reads),
    (A.offersIn (terms.biUnion reads ∩ A.competitors J g) ω).card ≤ cap)

theorem proposalReadCaps_primary_count {cap : Nat} {ω : A.Outcome}
    (good : A.ProposalReadCaps J terms reads cap ω) :
    (A.offersIn (terms.biUnion reads) ω).card ≤ terms.card * cap := by
  rw [A.offersIn_biUnion]
  exact Finset.card_biUnion_le_card_mul _ _ _ good.1

theorem proposalReadCaps_capped_reverse {cap : Nat} {ω : A.Outcome}
    (good : A.ProposalReadCaps J terms reads cap ω) (g : A.Id) :
    (A.offersIn (terms.biUnion reads ∩ A.competitors J g) ω).card ≤ cap := by
  by_cases used : g ∈ A.touchedCompetitors J (terms.biUnion reads)
  · exact good.2 g used
  · have no : terms.biUnion reads ∩ A.competitors J g = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f h
      obtain ⟨ft,fg⟩ := Finset.mem_inter.mp h
      have back := A.competes_symm J (Finset.mem_filter.mp fg).2
      exact used (Finset.mem_biUnion.mpr ⟨f,ft, Finset.mem_filter.mpr ⟨Finset.mem_univ _,back⟩⟩)
    simp [no, offersIn]

include headBound colorBound in
/-- Both passes query classes of bounded total Bernoulli mass. The
explicit union bound depends only on the size of the local test. -/
theorem proposalReadCaps_exception_le {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (termBound : ∀ e ∈ terms, (∑ g ∈ reads e, A.weight g) ≤ 2)
    (rate : ℝ) (rate0 : 0 ≤ rate) (cap : Nat) :
    (A.proposalLaw p p0 p1).toReal.mass (fun ω => ¬ A.ProposalReadCaps J terms reads cap ω) ≤
      (terms.card + (A.touchedCompetitors J (terms.biUnion reads)).card : ℝ) *
        Real.exp ((p : ℝ)*2*(Real.exp rate-1) - rate*((cap+1 : Nat) : ℝ)) := by
  let P := (A.proposalLaw p p0 p1).toReal
  let S := terms
  let T := terms.biUnion reads
  let U := A.touchedCompetitors J T
  let first := fun e (ω : A.Outcome) => cap + 1 ≤ (A.offersIn (reads e) ω).card
  let second := fun g (ω : A.Outcome) => cap + 1 ≤ (A.offersIn (T ∩ A.competitors J g) ω).card
  let error := Real.exp ((p : ℝ)*2*(Real.exp rate-1) - rate*((cap+1 : Nat) : ℝ))
  have bad : (fun ω => ¬ A.ProposalReadCaps J terms reads cap ω) =
      fun ω => (∃ e ∈ S, first e ω) ∨ (∃ g ∈ U, second g ω) := by
    funext ω
    apply propext
    simp only [ProposalReadCaps, not_and_or, not_forall, exists_prop, not_le, first, second, S, T, U,
      Nat.succ_le_iff]
  have fmass (e : A.Id) (mem : e ∈ terms) : P.mass (first e) ≤ error := by
    simpa only [Rat.cast_ofNat] using A.proposal_class_tail (reads e) p0 p1
      (termBound e mem) rate rate0 (cap+1)
  have smass (g : A.Id) : P.mass (second g) ≤ error := by
    have le : ∑ e ∈ T ∩ A.competitors J g, A.weight e ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun e _ _ => by unfold weight; positivity)).trans
        (A.competitor_weight_le_two J headBound colorBound g)
    simpa only [Rat.cast_ofNat] using A.proposal_class_tail _ p0 p1 le rate rate0 (cap+1)
  rw [bad]
  calc
    _ ≤ P.mass (fun ω => ∃ e ∈ S, first e ω) + P.mass (fun ω => ∃ g ∈ U, second g ω) :=
      P.mass_or_le _ _
    _ ≤ (∑ e ∈ S, P.mass (first e)) + (∑ g ∈ U, P.mass (second g)) :=
      add_le_add (P.mass_exists_finset_le _ _) (P.mass_exists_finset_le _ _)
    _ ≤ (∑ _e ∈ S, error) + (∑ _g ∈ U, error) :=
      add_le_add (Finset.sum_le_sum (fun e mem => fmass e mem)) (Finset.sum_le_sum (fun g _ => smass g))
    _ = _ := by simp [S,U,T, error, add_mul]

end

end WeakTotalColoring.OptionTable




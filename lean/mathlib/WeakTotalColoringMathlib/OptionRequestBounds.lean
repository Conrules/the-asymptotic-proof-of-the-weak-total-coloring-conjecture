import WeakTotalColoringMathlib.OptionProposalCaps
import WeakTotalColoringMathlib.ConditionalRequest

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

/-- The no-proposal atom keeps mass at least one minus the proposal
rate, including at a row with no options. -/
theorem rowProposal_none_mass_ge (size : Nat) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    1 - p ≤ (rowProposal size p p0 p1).mass (fun x => decide (x = none)) := by
  unfold rowProposal
  split
  · rename_i h
    have one : ((bernoulli p p0 p1).bind (fun yes =>
        if yes then (uniformFin size h).map some else point none)).mass (fun x => decide (x = none)) = 1-p := by
      unfold FiniteProbability.mass
      rw [expectation_bind, expectation_bernoulli]
      simp [expectation_point, expectation_map]
    exact le_of_eq one.symm
  · simpa only [mass_point, decide_true, if_true] using (show 1-p ≤ 1 by linarith only [p0])

/-- Prior negative answers do not remove the no-proposal atom. A row
request conditioned on any such history costs at most its original
probability divided by one minus the proposal rate. -/
theorem row_request_mass_le (size : Nat) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (strict : p < 1) (keep request : Option (Fin size) → Bool)
    (noneAllowed : keep none = true)
    (positive : 0 < (rowProposal size p p0 p1).mass keep) :
    ((rowProposal size p p0 p1).condition keep positive).mass request ≤
      (rowProposal size p p0 p1).mass request / (1 - p) := by
  let P := rowProposal size p p0 p1
  have denom : 1-p ≤ P.mass keep := by
    refine (rowProposal_none_mass_ge size p0 p1).trans (P.mass_mono ?_)
    intro x h
    have eq := of_decide_eq_true h
    subst x
    exact noneAllowed
  rw [mass_condition]
  calc
    _ ≤ P.mass request / P.mass keep := by
      apply div_le_div_of_nonneg_right _ positive.le
      exact P.mass_mono (fun _ h => (Bool.and_eq_true_iff.mp h).2)
    _ ≤ _ := div_le_div_of_nonneg_left (P.mass_nonneg request) (by linarith only [strict]) denom

end

end WeakTotalColoring.OptionTable


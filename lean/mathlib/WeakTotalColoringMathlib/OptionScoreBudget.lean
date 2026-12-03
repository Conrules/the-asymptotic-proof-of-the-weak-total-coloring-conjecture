import WeakTotalColoringMathlib.OptionScoreAtoms
import WeakTotalColoringMathlib.AtomicWitnessBudget

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- A finite product bounds the weighted sum of subsets of fixed size,
with any positive rational multiplier. -/
theorem subset_atomWeight_le (bucket : Finset A.Id) (k : ℕ) (t : ℚ) (positive : 0 < t) :
    (∑ s ∈ bucket.powersetCard k, A.atomWeight s) ≤
      (∏ e ∈ bucket, (1 + t * (2 * A.weight e))) / t^k :=
  AtomicWitnessBudget.subset_atomWeight_le A.weight (fun e => (A.terminal_weight_pos e).le) bucket k t positive

/-- Per-source budget for score atoms, with the distinguished source's
chosen option separated out. The product contains the other k choices. -/
theorem bucket_atom_budget_le (bucket : Finset A.Id) (k : ℕ) (x : Fin n) (t : ℚ) (positive : 0 < t) :
    (∑ s ∈ (A.bucketAtoms bucket (k+1)).filter (fun s => x ∈ A.atomRead s), A.atomWeight s) ≤
      (∑ e ∈ bucket.filter (fun e => A.source e = x), 2*A.weight e) *
      ((∏ e ∈ bucket, (1 + t*(2*A.weight e))) / t^k) :=
  AtomicWitnessBudget.bucket_atom_budget_le A.source A.weight (fun e => (A.terminal_weight_pos e).le)
    bucket k x t positive

end
end WeakTotalColoring.OptionTable

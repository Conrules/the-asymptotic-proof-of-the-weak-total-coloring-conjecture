import WeakTotalColoringMathlib.SparseStartupLists
import WeakTotalColoringMathlib.VirtualHeadJointRates

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open FiniteProbability VirtualColoring NarrowCells

universe u v
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
  (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
  (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M) (priorityPositive : 0 < P)
  {E : Fin n → Type v} (extra : (x : Fin n) → FiniteProbability (E x))
  (target : Rat) (nonnegative : 0 ≤ target)

/-- Every event that reads only the virtual proposals has exactly its
original mass in the full sparse startup experiment. -/
theorem startupTrials_mass_raw_event_eq_proposalLaw (event : ((x : Fin n) → RawDraw G bits M x) → Prop) :
    (independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative)).toReal.mass
      (fun ω => event (fun x => (ω x).1.1)) = (proposalLaw bits nonempty timePositive).mass event := by
  rw [proposalLaw_mass_eq_toReal,real_mass_as_rat,real_mass_as_rat]
  apply congrArg (fun q : Rat => (q : ℝ))
  let bad (raw : (x : Fin n) → RawDraw G bits M x) : Bool := @decide (event raw) (Classical.propDecidable _)
  let skinny := narrowTrials bits nonempty timePositive
    (thinningProbability old R missing bits nonempty timePositive priorityPositive target)
    (thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive nonnegative)
    (thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target)
  exact (mass_independentTrials_product_fst skinny
    (fun x => (uniformFin P priorityPositive).product (extra x))
    (fun ω => bad (fun x => (ω x).1))).trans
      (mass_independentTrials_product_fst (rowTrials bits nonempty timePositive) _ bad)

end
end WeakTotalColoring.SparseStartup

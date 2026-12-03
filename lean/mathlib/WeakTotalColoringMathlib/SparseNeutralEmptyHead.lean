import WeakTotalColoringMathlib.VirtualQuietJoint
import WeakTotalColoringMathlib.SparseStartupRawProjection
import WeakTotalColoringMathlib.SparseStartupNeutralFactors

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open FiniteProbability RealFiniteProbability VirtualColoring

universe u v
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
  (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
  (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M) (priorityPositive : 0 < P)
  {E : Fin n → Type v} (extra : (x : Fin n) → FiniteProbability (E x)) (target : Rat) (nonnegative : 0 ≤ target)

local notation "rawLaw" => proposalLaw bits nonempty timePositive
local notation "rawTrials" => FiniteProbability.independentTrials (rowTrials bits nonempty timePositive)
local notation "startup" =>
  FiniteProbability.independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative)

theorem neutralEligibleEvent_eq_failure_quiet {x : Fin n}
    (sparse : x ∈ R.sparse) (nonheavy : R.heavyBlocks x = ∅) (raw : (w : Fin n) → RawDraw G bits M w) :
    neutralEligibleEvent old R missing bits x raw = true ↔
      ¬ retainedAt old bits raw x ∧ neighborColorQuiet old bits x (missing x) raw := by
  simp only [neutralEligibleEvent,decide_eq_true_eq,NeutralEligible,sparse,nonheavy,true_and]
  rfl

/-- The probability of a neutral missing-color assignment and a
given empty head equals the calibrated rate times the head-empty
probability, up to the actual finite coupling error. -/
theorem assignedNeutral_emptyHead_joint_error {x : Fin n} (sparse : x ∈ R.sparse)
    (nonheavy : R.heavyBlocks x = ∅) (y : Fin n)
    (calibrates : target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x)
    (degrees : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ) :
    |(startup).toReal.mass (fun ω => assignedNeutral old R missing bits x ω = true ∧
        ¬ headUsed old bits (fun w => (ω w).1.1) y) -
      (target:ℝ)*(rawLaw).mass (fun raw => ¬ headUsed old bits raw y)| ≤
      2*ρ+(D:ℝ)*ρ*failureQuietCouplingError D ρ := by
  let empty (raw : (w : Fin n) → RawDraw G bits M w) := ¬ headUsed old bits raw y
  let test (raw : (w : Fin n) → RawDraw G bits M w) := decide (empty raw)
  let eligible := neutralEligibleEvent (M := M) old R missing bits x
  let good (raw : (w : Fin n) → RawDraw G bits M w) :=
    ¬ retainedAt old bits raw x ∧ neighborColorQuiet old bits x (missing x) raw
  have hGood : (fun raw => eligible raw = true) = good := by
    funext raw
    exact propext (neutralEligibleEvent_eq_failure_quiet old R missing bits sparse nonheavy raw)
  have hAnd : (fun raw => (eligible raw && test raw) = true) = fun raw => good raw ∧ empty raw := by
    funext raw
    simp only [Bool.and_eq_true,test,decide_eq_true_eq,congrFun hGood raw]
  have hEmpty : (fun ω : (w : Fin n) → StartupDraw G bits M P E w =>
        (assignedNeutral old R missing bits x ω && test (fun w => (ω w).1.1)) = true) =
      fun ω => assignedNeutral old R missing bits x ω = true ∧ empty (fun w => (ω w).1.1) := by
    funext ω
    simp only [Bool.and_eq_true,test,decide_eq_true_eq]
  have error := failureQuiet_emptyHead_joint_error old bits nonempty timePositive degrees ρ0 small marginal x y (missing x)
  change jointError bits nonempty timePositive good empty ≤ _ at error
  have rawBound : |((rawTrials).mass (fun raw => eligible raw && test raw) : ℝ) -
      ((rawTrials).mass eligible : ℝ)*(rawLaw).mass empty| ≤ 2*ρ+(D:ℝ)*ρ*failureQuietCouplingError D ρ := by
    rw [← mass_toReal (rawTrials) (fun raw => eligible raw && test raw),← mass_toReal (rawTrials) eligible,
      hAnd,hGood,← proposalLaw_mass_eq_toReal,← proposalLaw_mass_eq_toReal]
    exact error
  change |(startup).toReal.mass (fun ω => assignedNeutral old R missing bits x ω = true ∧
       empty (fun w => (ω w).1.1)) - (target:ℝ)*(rawLaw).mass empty| ≤ _
  rw [← hEmpty,mass_toReal]
  exact assignedNeutral_and_raw_mass_error old R missing bits nonempty timePositive priorityPositive extra target nonnegative x test
    ((rawLaw).mass empty) _ calibrates rawBound

end
end WeakTotalColoring.SparseStartup

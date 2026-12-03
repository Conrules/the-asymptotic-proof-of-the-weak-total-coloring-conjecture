import WeakTotalColoringMathlib.SparseStartupNumerics
import WeakTotalColoringMathlib.SparseStartupLocality

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open VirtualColoring FiniteProbability RealFiniteProbability

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (Q : RealFiniteProbability (OptionSample G bits D M P))

def sourceFailed (x : Fin n) (ω : OptionSample G bits D M P) : Prop :=
  ¬ retainedAt old bits (rawOf bits ω) x

def colorQuiet (x : Fin n) (c : Fin (D+1)) (ω : OptionSample G bits D M P) : Prop :=
  NoRetainedNeighbor old bits ω x c

def headEmpty (y : Fin n) (ω : OptionSample G bits D M P) : Prop :=
  ¬ headUsed old bits (rawOf bits ω) y

def neutralUsed (x : Fin n) (ω : OptionSample G bits D M P) : Prop :=
  assignedNeutral old R missing bits x ω = true

theorem neutralUsed_imp_sourceFailed (x : Fin n) (ω : OptionSample G bits D M P) :
    neutralUsed old R missing bits x ω → sourceFailed old bits x ω :=
  fun h => ((assignedNeutral_eq_true old R missing bits x ω).mp h).1.2.2.1

private theorem expectation_indicator_nat {Ω : Type*} (law : RealFiniteProbability Ω) (event : Ω → Prop)
    (decider : ∀ ω, Decidable (event ω)) :
    law.expectation (fun ω => ((@ite ℕ (event ω) (decider ω) 1 0) : ℝ)) = law.mass event := by
  unfold RealFiniteProbability.mass
  apply congrArg law.expectation
  funext ω
  by_cases h : event ω <;> simp [h]

private theorem subtract_neutral_mass {Ω : Type*} (law : RealFiniteProbability Ω)
    (fail test neutral : Ω → Prop) (hSub : ∀ ω, neutral ω → fail ω) :
    law.mass (fun ω => fail ω ∧ test ω ∧ ¬ neutral ω) =
      law.mass (fun ω => fail ω ∧ test ω) - law.mass (fun ω => neutral ω ∧ test ω) := by
  have partition : (fun ω => fail ω ∧ test ω) =
      fun ω => ((fail ω ∧ test ω ∧ ¬ neutral ω) ∨ (neutral ω ∧ test ω)) := by
    funext ω
    by_cases keep : neutral ω
    · simp [keep,hSub ω keep]
    · simp [keep]
  rw [partition,real_mass_disjoint_add _ _ _ (fun _ a b => a.2.2 b.1)]
  ring

theorem nonheavy_headCharge_mean_eq (x : Fin n) (c : Fin (D+1)) (nonheavy : R.heavyBlocks x = ∅) :
    Q.expectation (fun ω => (sparseHeadCharge old R missing bits ω x c : ℝ)) =
      Q.mass (fun ω => sourceFailed old bits x ω ∧ colorQuiet old bits x c ω) -
        Q.mass (fun ω => neutralUsed old R missing bits x ω ∧ colorQuiet old bits x c ω) := by
  simp only [sparseHeadCharge,if_pos nonheavy]
  rw [expectation_indicator_nat]
  exact subtract_neutral_mass Q (sourceFailed old bits x) (colorQuiet old bits x c)
    (neutralUsed old R missing bits x) (neutralUsed_imp_sourceFailed old R missing bits x)

theorem nonheavy_colorCharge_mean_eq (x y : Fin n) (c : Fin (D+1)) (nonheavy : R.heavyBlocks x = ∅) :
    Q.expectation (fun ω => (colorCharge old R missing bits ω x c y : ℝ)) =
      Q.mass (fun ω => sourceFailed old bits x ω ∧ headEmpty old bits y ω) -
        Q.mass (fun ω => neutralUsed old R missing bits x ω ∧ headEmpty old bits y ω) := by
  simp only [colorCharge,if_pos nonheavy]
  rw [expectation_indicator_nat]
  exact subtract_neutral_mass Q (sourceFailed old bits x) (headEmpty old bits y)
    (neutralUsed old R missing bits x) (neutralUsed_imp_sourceFailed old R missing bits x)

theorem heavy_headCharge_mean_eq (x : Fin n) (c : Fin (D+1)) (heavy : R.heavyBlocks x ≠ ∅) :
    Q.expectation (fun ω => (sparseHeadCharge old R missing bits ω x c : ℝ)) =
      Q.mass (fun ω => sourceFailed old bits x ω ∧ colorQuiet old bits x c ω) +
        Q.mass (fun ω => DiscardedVirtual old R bits ω x) := by
  simp only [sparseHeadCharge,if_neg heavy,Nat.cast_add,RealFiniteProbability.expectation_add,expectation_indicator_nat,
    sourceFailed,colorQuiet]

theorem heavy_colorCharge_mean_eq (x y : Fin n) (c : Fin (D+1)) (heavy : R.heavyBlocks x ≠ ∅) :
    Q.expectation (fun ω => (colorCharge old R missing bits ω x c y : ℝ)) =
      Q.mass (fun ω => sourceFailed old bits x ω ∧ headEmpty old bits y ω) +
        Q.mass (fun ω => DiscardedVirtual old R bits ω x) +
        Q.mass (fun ω => (ω x).2.2 c = true) := by
  simp only [colorCharge,if_neg heavy,Nat.cast_add,RealFiniteProbability.expectation_add,expectation_indicator_nat,
    sourceFailed,headEmpty]

/-- Exact expected head and color charges are bounded by the paper's
joint-event comparisons, including subtraction of neutral choices. -/
theorem nonheavy_charge_mean_bounds (x y : Fin n) (c : Fin (D+1)) (nonheavy : R.heavyBlocks x = ∅)
    (F p τ headError colorError : ℝ)
    (failedQuiet : Q.mass (fun ω => sourceFailed old bits x ω ∧ colorQuiet old bits x c ω) ≤
      F*p+headError/2)
    (neutralQuiet : τ*p-headError/2 ≤ Q.mass (fun ω => neutralUsed old R missing bits x ω ∧ colorQuiet old bits x c ω))
    (failedEmpty : Q.mass (fun ω => sourceFailed old bits x ω ∧ headEmpty old bits y ω) ≤ F^2+colorError/2)
    (neutralEmpty : τ*F-colorError/2 ≤ Q.mass (fun ω => neutralUsed old R missing bits x ω ∧ headEmpty old bits y ω)) :
    Q.expectation (fun ω => (sparseHeadCharge old R missing bits ω x c : ℝ)) ≤ p*(F-τ)+headError ∧
      Q.expectation (fun ω => (colorCharge old R missing bits ω x c y : ℝ)) ≤ F*(F-τ)+colorError := by
  rw [nonheavy_headCharge_mean_eq old R missing bits Q x c nonheavy,
    nonheavy_colorCharge_mean_eq old R missing bits Q x y c nonheavy]
  constructor
  · nlinarith only [failedQuiet,neutralQuiet]
  · nlinarith only [failedEmpty,neutralEmpty]

theorem heavy_charge_mean_bounds (x y : Fin n) (c : Fin (D+1)) (heavy : R.heavyBlocks x ≠ ∅)
    (F p drop rate headError colorError : ℝ)
    (failedQuiet : Q.mass (fun ω => sourceFailed old bits x ω ∧ colorQuiet old bits x c ω) ≤ F*p+headError)
    (failedEmpty : Q.mass (fun ω => sourceFailed old bits x ω ∧ headEmpty old bits y ω) ≤ F^2+colorError)
    (discarded : Q.mass (fun ω => DiscardedVirtual old R bits ω x) ≤ drop)
    (extraMass : Q.mass (fun ω => (ω x).2.2 c = true) ≤ rate) :
    Q.expectation (fun ω => (sparseHeadCharge old R missing bits ω x c : ℝ)) ≤ F*p+drop+headError ∧
      Q.expectation (fun ω => (colorCharge old R missing bits ω x c y : ℝ)) ≤ F^2+drop+rate+colorError := by
  rw [heavy_headCharge_mean_eq old R missing bits Q x c heavy,heavy_colorCharge_mean_eq old R missing bits Q x y c heavy]
  exact ⟨by linarith only [failedQuiet,discarded],by linarith only [failedEmpty,discarded,extraMass]⟩

end
end WeakTotalColoring.SparseStartup

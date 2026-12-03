import WeakTotalColoring.NibbleTimeSeeds
import WeakTotalColoringMathlib.SparseStartupRowExposure

namespace WeakTotalColoring

noncomputable section
open scoped Classical
open FiniteProbability VirtualColoring NarrowCells

universe u v

namespace FiniteProbability

/-- Expectations of independent dependent pairs may be evaluated by
first revealing the entire first array and then the second array. -/
theorem expectation_independent_dependent_pairs {n : Nat} {A : Fin n → Type u} {E : Fin n → Type v}
    (first : (i : Fin n) → FiniteProbability (A i)) (second : (i : Fin n) → FiniteProbability (E i))
    (f : ((i : Fin n) → A i) → ((i : Fin n) → E i) → Rat) :
    (independentTrials (fun i => (first i).product (second i))).expectation
      (fun pairs => f (fun i => (pairs i).1) (fun i => (pairs i).2)) =
      (independentTrials first).expectation (fun left => (independentTrials second).expectation (f left)) := by
  induction n with
  | zero =>
    simp only [independentTrials,expectation_point]
    congr 1 <;> funext i <;> exact i.elim0
  | succ n ih =>
    simp only [expectation_independentTrials_succ,expectation_product]
    apply congrArg (first 0).expectation
    funext a
    let PT := independentTrials (fun i : Fin n => first i.succ)
    let QT := independentTrials (fun i : Fin n => second i.succ)
    let withHead (b : E 0) (pairs : (i : Fin n) → A i.succ × E i.succ) :
        (i : Fin (n+1)) → A i × E i := Fin.cases (a,b) pairs
    have h (b : E 0) :
        (independentTrials (fun i : Fin n => (first i.succ).product (second i.succ))).expectation
          (fun pairs => f (fun i => (withHead b pairs i).1) (fun i => (withHead b pairs i).2)) =
          PT.expectation (fun left => QT.expectation (fun right => f (Fin.cases a left) (Fin.cases b right))) := by
      have split : (fun pairs : (i : Fin n) → A i.succ × E i.succ =>
          f (fun i => (withHead b pairs i).1) (fun i => (withHead b pairs i).2)) =
          (fun pairs => f (Fin.cases a (fun i => (pairs i).1)) (Fin.cases b (fun i => (pairs i).2))) := by
        funext pairs
        congr 1 <;> funext i <;> cases i using Fin.cases <;> rfl
      rw [split]
      exact ih (fun i => first i.succ) (fun i => second i.succ)
        (fun left right => f (Fin.cases a left) (Fin.cases b right))
    calc
      _ = (second 0).expectation (fun b => PT.expectation (fun left => QT.expectation
          (fun right => f (Fin.cases a left) (Fin.cases b right)))) := congrArg (second 0).expectation (funext h)
      _ = _ := Nibble.expectation_comm (second 0) PT
        (fun b left => QT.expectation (fun right => f (Fin.cases a left) (Fin.cases b right)))

end FiniteProbability

namespace SparseStartup

variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
variable (timePositive : 0 < M) (priorityPositive : 0 < P)
variable (target : Rat) (target0 : 0 ≤ target)

abbrev StartupBeforeExtra (G : Graph (Fin n)) (bits : Fin n → Bool) (M P : Nat) (i : Fin n) :=
  NarrowDraw G bits M i × Fin P

def startupBeforeExtraTrials (i : Fin n) : FiniteProbability (StartupBeforeExtra G bits M P i) :=
  (narrowTrials bits nonempty timePositive
    (thinningProbability old R missing bits nonempty timePositive priorityPositive target)
    (thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive target0)
    (thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target) i).product
    (uniformFin P priorityPositive)

def addExtras {E : Fin n → Type v}
    (base : (i : Fin n) → StartupBeforeExtra G bits M P i) (extra : (i : Fin n) → E i) :
    (i : Fin n) → StartupDraw G bits M P E i :=
  fun i => ((base i).1,(base i).2,extra i)

variable {E : Fin n → Type v} (extra : (i : Fin n) → FiniteProbability (E i))

theorem startup_expectation_split_extra
    (value : ((i : Fin n) → StartupDraw G bits M P E i) → Rat) :
    (independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).expectation value =
      (independentTrials (startupBeforeExtraTrials old R missing bits nonempty timePositive priorityPositive target target0)).expectation
        (fun base => (independentTrials extra).expectation (fun coins => value (addExtras bits base coins))) := by
  let base := startupBeforeExtraTrials old R missing bits nonempty timePositive priorityPositive target target0
  let mapPair (i : Fin n) (pair : StartupBeforeExtra G bits M P i × E i) : StartupDraw G bits M P E i :=
    (pair.1.1,pair.1.2,pair.2)
  have rearranged := expectation_independentTrials_map (fun i => (base i).product (extra i)) mapPair value
  refine ((expectation_independentTrials_congr _ _ (fun i f => ?_) value).trans rearranged.symm).trans ?_
  · simp only [startupTrials,base,startupBeforeExtraTrials,expectation_map,expectation_product,mapPair]
  · exact expectation_independent_dependent_pairs base extra (fun left coins => value (addExtras bits left coins))

theorem startup_mass_extra_conditioned_le
    (event : ((i : Fin n) → StartupDraw G bits M P E i) → Prop) (bound : ℝ)
    (each : ∀ base : (i : Fin n) → StartupBeforeExtra G bits M P i,
      (independentTrials extra).toReal.mass (fun coins => event (addExtras bits base coins)) ≤ bound) :
    (independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).toReal.mass event ≤ bound := by
  let indicator (ω : (i : Fin n) → StartupDraw G bits M P E i) : Rat := if event ω then 1 else 0
  have split := congrArg (fun q : Rat => (q : ℝ))
    (startup_expectation_split_extra old R missing bits nonempty timePositive priorityPositive target target0 extra indicator)
  have conditionalMass (base : (i : Fin n) → StartupBeforeExtra G bits M P i) :
      ((independentTrials extra).expectation (fun coins => indicator (addExtras bits base coins)) : ℝ) =
        (independentTrials extra).toReal.mass (fun coins => event (addExtras bits base coins)) := by
    rw [← expectation_toReal]
    apply congrArg (independentTrials extra).toReal.expectation
    funext coins
    by_cases h : event (addExtras bits base coins) <;> simp [indicator,h]
  have fullMass :
      ((independentTrials
        (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).expectation indicator : ℝ) =
      (independentTrials
        (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).toReal.mass event := by
    rw [← expectation_toReal]
    apply congrArg (independentTrials
      (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).toReal.expectation
    funext ω
    by_cases h : event ω <;> simp [indicator,h]
  rw [← fullMass,split,← expectation_toReal]
  let Q := (independentTrials (startupBeforeExtraTrials old R missing bits nonempty timePositive priorityPositive target target0)).toReal
  have mean := Q.expectation_mono_of_almostSure
    (f := fun base => ((independentTrials extra).expectation (fun coins => indicator (addExtras bits base coins)) : ℝ))
    (g := fun _ => bound) (fun row _ _ => (conditionalMass row.1).le.trans (each row.1))
  simpa only [RealFiniteProbability.expectation_const,Q] using mean

end SparseStartup
end
end WeakTotalColoring

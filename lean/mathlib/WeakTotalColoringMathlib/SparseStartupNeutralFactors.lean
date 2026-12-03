import WeakTotalColoringMathlib.SparseStartupLaw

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

local notation "prob" => thinningProbability old R missing bits nonempty timePositive priorityPositive target
local notation "prob0" => thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive nonnegative
local notation "prob1" => thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target
local notation "trial" => startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative
local notation "rawLaw" => rowTrials bits nonempty timePositive
local notation "priorityLaw" => (fun _ : Fin n => uniformFin P priorityPositive)

/-- Neutral assignment, an arbitrary test of the virtual raw sample, and
an arbitrary test of the independent extra-option randomness factor into
the three tested laws and the thinning probability. -/
theorem assignedNeutral_and_factors (x : Fin n) (rawTest : ((y : Fin n) → RawDraw G bits M y) → Bool)
    (extraTest : ((y : Fin n) → E y) → Bool) :
    (independentTrials trial).mass
      (fun ω => assignedNeutral old R missing bits x ω && rawTest (fun y => (ω y).1.1) && extraTest (fun y => (ω y).2.2)) =
      (independentTrials rawLaw).mass (fun raw => neutralEligibleEvent old R missing bits x raw && rawTest raw) *
        (independentTrials priorityLaw).mass (neutralFirstEvent (G := G) missing x) * prob x *
          (independentTrials extra).mass extraTest := by
  let coinLaw (y : Fin n) := bernoulli (prob y) (prob0 y) (prob1 y)
  let coin (ω : Fin n → Bool) := ω x
  let elig (raw : (y : Fin n) → RawDraw G bits M y) := neutralEligibleEvent old R missing bits x raw && rawTest raw
  let first := neutralFirstEvent (G := G) missing (P := P) x
  let full := (fun y => ((rawLaw y).product (coinLaw y)).product ((priorityLaw y).product (extra y)))
  have tests : (fun ω => assignedNeutral old R missing bits x ω && rawTest (fun y => (ω y).1.1) && extraTest (fun y => (ω y).2.2)) =
      (fun ω : (y : Fin n) → StartupDraw G bits M P E y =>
        (elig (fun y => (ω y).1.1) && coin (fun y => (ω y).1.2)) && (first (fun y => (ω y).2.1) && extraTest (fun y => (ω y).2.2))) := by
    funext ω
    simp [assignedNeutral,elig,coin,first,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  rw [tests]
  change (independentTrials full).mass _ = _
  rw [mass_independentTrials_product_and (fun y => (rawLaw y).product (coinLaw y)) (fun y => (priorityLaw y).product (extra y))
    (fun a => elig (fun y => (a y).1) && coin (fun y => (a y).2))
    (fun a => first (fun y => (a y).1) && extraTest (fun y => (a y).2)),
    mass_independentTrials_product_and rawLaw coinLaw elig coin,
    mass_independentTrials_product_and priorityLaw extra first extraTest]
  have coinMass : (independentTrials coinLaw).mass coin = prob x :=
    (mass_coordinate coinLaw x id).trans (mass_bernoulli_true _ _ _)
  rw [coinMass]
  change (_ * prob x) * (_ * _) = (_ : Rat) * _ * prob x * _
  ring

theorem assignedNeutral_and_extra_mass_eq (x : Fin n) (extraTest : ((y : Fin n) → E y) → Bool)
    (calibrates : target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x) :
    (independentTrials trial).mass (fun ω => assignedNeutral old R missing bits x ω && extraTest (fun y => (ω y).2.2)) =
      target * (independentTrials extra).mass extraTest := by
  have eq := assignedNeutral_and_factors old R missing bits nonempty timePositive priorityPositive extra target nonnegative
    x (fun _ => true) extraTest
  simp only [Bool.and_true] at eq
  rw [eq,← beforeThinningMass]
  have assigned := assignedNeutral_mass_eq old R missing bits nonempty timePositive priorityPositive extra target nonnegative x calibrates
  rw [assignedNeutral_mass_formula] at assigned
  rw [assigned]

theorem assignedNeutral_and_raw_mass_error (x : Fin n) (rawTest : ((y : Fin n) → RawDraw G bits M y) → Bool)
    (limit error : ℝ)
    (calibrates : target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x)
    (rawError : |((independentTrials rawLaw).mass (fun raw => neutralEligibleEvent old R missing bits x raw && rawTest raw) : ℝ) -
        ((independentTrials rawLaw).mass (neutralEligibleEvent old R missing bits x) : ℝ) * limit| ≤ error) :
    |((independentTrials trial).mass (fun ω => assignedNeutral old R missing bits x ω && rawTest (fun y => (ω y).1.1)) : ℝ) -
      (target:ℝ)*limit| ≤ error := by
  have eq := assignedNeutral_and_factors old R missing bits nonempty timePositive priorityPositive extra target nonnegative x rawTest (fun _ => true)
  simp only [Bool.and_true,mass_const,if_true,mul_one] at eq
  have assigned := assignedNeutral_mass_eq old R missing bits nonempty timePositive priorityPositive extra target nonnegative x calibrates
  rw [assignedNeutral_mass_formula] at assigned
  have targetReal := congrArg (fun q : Rat => (q:ℝ)) assigned.symm
  rw [beforeThinningMass,Rat.cast_mul,Rat.cast_mul] at targetReal
  rw [eq,targetReal]
  push_cast
  let a := ((independentTrials rawLaw).mass (fun raw => neutralEligibleEvent old R missing bits x raw && rawTest raw) : ℝ)
  let b := ((independentTrials rawLaw).mass (neutralEligibleEvent old R missing bits x) : ℝ)
  let first := ((independentTrials priorityLaw).mass (neutralFirstEvent (G := G) missing x) : ℝ)
  let p : ℝ := prob x
  change |a*first*p-b*first*p*limit| ≤ error
  have hF0 : 0 ≤ first := by dsimp only [first]; exact_mod_cast mass_nonneg (independentTrials priorityLaw) _
  have hF1 : first ≤ 1 := by dsimp only [first]; exact_mod_cast mass_le_one (independentTrials priorityLaw) _
  have hP0 : 0 ≤ p := by dsimp only [p]; exact_mod_cast prob0 x
  have hP1 : p ≤ 1 := by dsimp only [p]; exact_mod_cast prob1 x
  rw [show a*first*p-b*first*p*limit = (a-b*limit)*(first*p) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg hF0 hP0)]
  calc
    _ ≤ |a-b*limit| * 1 := mul_le_mul_of_nonneg_left
      (by simpa only [mul_one] using mul_le_mul hF1 hP1 hP0 zero_le_one) (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using rawError

end
end WeakTotalColoring.SparseStartup

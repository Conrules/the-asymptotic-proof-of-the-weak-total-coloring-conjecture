import WeakTotalColoringMathlib.SparseStartupRowQuantitative
import WeakTotalColoringMathlib.SparseStartupTests
import Mathlib.Tactic.FinCases

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets PointChoices

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (law : FiniteProbability (OptionSample G bits D M P)) (x : Fin n)

def rowMean (s : RowStatistic) : ℝ :=
  (law.expectation (rowStatistic old R missing bits owner x s) : ℝ)

set_option hygiene false in
local notation "mean" => rowMean old R missing bits owner law x

structure RowChecks (rate : Rat) (z : ℝ) (ω : OptionSample G bits D M P) : Prop where
  raw : ∀ s : RowStatistic, |(rowStatistic old R missing bits owner x s ω : ℝ)-mean s| < 2*z
  extra (heavy : (R.heavyBlocks x).Nonempty) :
    |((extraOptions old R bits owner ω x).card : ℝ) -
      (rate : ℝ)*((extraBeforeCoins old bits owner x ω).card : ℝ)| < z
  extraNeutral :
    |(extraNeutralCharge old R missing bits x ω : ℝ) -
      (rate : ℝ)*((extraNeutralBeforeCoins old R missing bits x ω).card : ℝ)| < z

theorem rowChecks_failure_mass {rate : Rat} {z bad : ℝ}
    (tails : RowDeviation old R missing bits owner x rate law z bad) (bad0 : 0 ≤ bad) :
    law.toReal.mass (fun ω => ¬ RowChecks old R missing bits owner law x rate z ω) ≤ 6*bad := by
  let tests (i : Fin 6) (ω : OptionSample G bits D M P) : Prop :=
    match i.val with
    | 0 => 2*z ≤ |(rowStatistic old R missing bits owner x .ordinary ω : ℝ)-mean .ordinary|
    | 1 => 2*z ≤ |(rowStatistic old R missing bits owner x .extraBeforeCoins ω : ℝ)-mean .extraBeforeCoins|
    | 2 => 2*z ≤ |(rowStatistic old R missing bits owner x .ordinaryNeutralCharge ω : ℝ)-mean .ordinaryNeutralCharge|
    | 3 => 2*z ≤ |(rowStatistic old R missing bits owner x .extraNeutralBeforeCoins ω : ℝ)-mean .extraNeutralBeforeCoins|
    | 4 => (R.heavyBlocks x).Nonempty ∧ z ≤ |((extraOptions old R bits owner ω x).card : ℝ) -
        (rate : ℝ)*((extraBeforeCoins old bits owner x ω).card : ℝ)|
    | _ => z ≤ |(extraNeutralCharge old R missing bits x ω : ℝ) -
        (rate : ℝ)*((extraNeutralBeforeCoins old R missing bits x ω).card : ℝ)|
  have cover (ω : OptionSample G bits D M P) (bad : ¬ RowChecks old R missing bits owner law x rate z ω) :
      ∃ i ∈ (Finset.univ : Finset (Fin 6)), tests i ω := by
    by_contra none
    have good (i : Fin 6) : ¬ tests i ω := fun found => none ⟨i,Finset.mem_univ _,found⟩
    apply bad
    refine ⟨?_,?_,lt_of_not_ge (good 5)⟩
    · intro s
      cases s
      · exact lt_of_not_ge (good 0)
      · exact lt_of_not_ge (good 1)
      · exact lt_of_not_ge (good 2)
      · exact lt_of_not_ge (good 3)
    · intro heavy
      exact lt_of_not_ge (fun fail => good 4 ⟨heavy,fail⟩)
  have each (i : Fin 6) : law.toReal.mass (tests i) ≤ bad := by
    fin_cases i
    · exact tails.raw .ordinary
    · exact tails.raw .extraBeforeCoins
    · exact tails.raw .ordinaryNeutralCharge
    · exact tails.raw .extraNeutralBeforeCoins
    · by_cases heavy : (R.heavyBlocks x).Nonempty
      · refine (law.toReal.mass_mono_of_event_imp
          (second := fun ω => z ≤ |((extraOptions old R bits owner ω x).card : ℝ) -
            (rate : ℝ)*((extraBeforeCoins old bits owner x ω).card : ℝ)|) (fun ω hit => hit.2)).trans
          (tails.extra heavy)
      · have eventEq : tests 4 = fun _ => False := by
          funext ω
          exact propext ⟨fun hit => heavy hit.1,False.elim⟩
        change law.toReal.mass (tests 4) ≤ bad
        simpa [eventEq,RealFiniteProbability.mass] using bad0
    · exact tails.extraNeutral
  calc
    _ ≤ law.toReal.mass (fun ω => ∃ i ∈ (Finset.univ : Finset (Fin 6)), tests i ω) :=
      law.toReal.mass_mono_of_event_imp cover
    _ ≤ ∑ i, law.toReal.mass (tests i) := RealFiniteProbability.mass_exists_finset_le law.toReal _ tests
    _ ≤ ∑ _i : Fin 6, bad := Finset.sum_le_sum fun i _ => each i
    _ = _ := by simp

theorem RowChecks.ordinary_gap {rate : Rat} {z : ℝ} {ω : OptionSample G bits D M P}
    (checks : RowChecks old R missing bits owner law x rate z ω) :
    mean .ordinary-mean .ordinaryNeutralCharge-4*z ≤
      ((ordinaryOptions old R bits owner ω x).card : ℝ) -
        ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ) := by
  have good := (abs_lt.mp (checks.raw .ordinary)).1
  have neutral := (abs_lt.mp (checks.raw .ordinaryNeutralCharge)).2
  simp only [rowStatistic,Rat.cast_natCast] at good neutral
  have cap : ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ) ≤
      ordinaryNeutralCharge old R missing bits x ω := by
    exact_mod_cast ordinaryNeutralBlockers_le_charge old R missing bits owner x ω
  linarith only [good,neutral,cap]

theorem RowChecks.extra_gap {rate : Rat} {z : ℝ} {ω : OptionSample G bits D M P}
    (checks : RowChecks old R missing bits owner law x rate z ω)
    (heavy : (R.heavyBlocks x).Nonempty) (z0 : 0 ≤ z) (rate0 : 0 ≤ rate) (rate1 : rate ≤ 1) :
    (rate : ℝ)*(mean .extraBeforeCoins-mean .extraNeutralBeforeCoins)-6*z ≤
      ((extraOptions old R bits owner ω x).card : ℝ) -
        ((neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card : ℝ) := by
  have p0 : (0 : ℝ) ≤ rate := by exact_mod_cast rate0
  have p1 : (rate : ℝ) ≤ 1 := by exact_mod_cast rate1
  have lists := (abs_lt.mp (checks.raw .extraBeforeCoins)).1
  have neighbors := (abs_lt.mp (checks.raw .extraNeutralBeforeCoins)).2
  simp only [rowStatistic,Rat.cast_natCast] at lists neighbors
  have more := mul_le_mul_of_nonneg_left lists.le p0
  have less := mul_le_mul_of_nonneg_left neighbors.le p0
  have extra := (abs_lt.mp (checks.extra heavy)).1
  have extraNeutral := (abs_lt.mp checks.extraNeutral).2
  have cost : (rate : ℝ)*z ≤ z := (mul_le_mul_of_nonneg_right p1 z0).trans_eq (one_mul _)
  have cap : ((neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card : ℝ) ≤
      extraNeutralCharge old R missing bits x ω := by
    exact_mod_cast extraNeutralBlockers_le_charge old R missing bits owner x ω
  linarith only [more,less,extra,extraNeutral,cost,cap]

theorem initialBad_row_mass_le_of_checks {rate : Rat} {z bad : ℝ}
    (tails : RowDeviation old R missing bits owner x rate law z bad) (bad0 : 0 ≤ bad)
    (absent : ∀ u, old.IsMissing u (missing u))
    (quota margin : Fin n → Nat) (slack : Rat)
    (rowLower : ∀ ω, RowChecks old R missing bits owner law x rate z ω → x ∈ R.sparse →
      ¬ (startupSelection old R missing bits ω absent).Domain x →
      quota x+margin x ≤ ((initialTable old R missing bits owner ω absent).row x).length) :
    (law.mass (initialBad old R missing bits absent owner quota margin slack (x,none)) : ℝ) ≤ 6*bad := by
  rw [← mass_toReal]
  refine (law.toReal.mass_mono_of_event_imp ?_).trans
    (rowChecks_failure_mass old R missing bits owner law x tails bad0)
  intro ω hit good
  have violation : x ∈ R.sparse ∧ ¬ (startupSelection old R missing bits ω absent).Domain x ∧
      ((initialTable old R missing bits owner ω absent).row x).length < quota x+margin x :=
    of_decide_eq_true hit
  exact (not_lt_of_ge (rowLower ω good violation.1 violation.2.1)) violation.2.2

end
end WeakTotalColoring.SparseStartup

import WeakTotalColoringMathlib.OptionAcceptanceChanges

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

abbrev AcceptanceDraw := A.Outcome × (A.Id → Bool)

/-- A test uses a specified collection of acceptance indicators. -/
def DependsOnAcceptance (J : Graph (Fin n)) (tested : Finset A.Id)
    (test : A.AcceptanceDraw → Bool) : Prop :=
  ∀ a b, (∀ g ∈ tested, A.accepted J g a = A.accepted J g b) → test a = test b

def exceptionalTo (e g : A.Id) : Prop :=
  A.source g = A.source e ∨ A.head g = A.head e ∨ A.color g = A.color e

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (e : A.Id) (coins : A.Id → FiniteProbability Bool)
variable (pos : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e))
variable (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
variable (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
variable (heads : ∀ y, A.headLoad y ≤ 1) (colors : ∀ x c, A.conflictLoad J x c ≤ 1)

include small Lpositive sizes heads colors in
/-- A test depending on at most two units of option weight and at
most four exceptional options changes by at most 44/L after the
conditioning. The forced option is excluded from the tested family. -/
theorem acceptance_test_change (tested : Finset A.Id) (test : A.AcceptanceDraw → Bool)
    (depends : A.DependsOnAcceptance J tested test) (notTested : e ∉ tested)
    (totalWeight : ∑ g ∈ tested, A.weight g ≤ 2)
    (exceptions : (tested.filter (A.exceptionalTo e)).card ≤ 4) :
    |((A.acceptanceRound coins p p0 p1).condition (A.accepted J e) pos).mass test -
      (A.acceptanceRound coins p p0 p1).mass test| ≤ 44 / (L : ℚ) := by
  let R := A.acceptanceRound coins p p0 p1
  let C := A.acceptanceCoupling J p0 p1 e coins pos
  let left := fun ω => test (A.originalRound ω)
  let right := fun ω => test (A.conditionedRound e ω)
  let diff := fun g (ω : A.AcceptancePair) =>
    decide (A.accepted J g (A.originalRound ω) ≠ A.accepted J g (A.conditionedRound e ω))
  let E := tested.filter (A.exceptionalTo e)
  let ordinary := tested.filter (fun g => ¬ A.exceptionalTo e g)
  have lEq : C.mass left = R.mass test :=
    A.acceptanceCoupling_first J p0 p1 e coins pos (fun ω => if test ω then 1 else 0)
  have rEq : C.mass right = (R.condition (A.accepted J e) pos).mass test :=
    A.acceptanceCoupling_second J p0 p1 e coins pos (fun ω => if test ω then 1 else 0)
  have detected : C.mass (fun ω => decide (right ω ≠ left ω)) ≤
      C.mass (fun ω => decide (∃ g ∈ tested, diff g ω = true)) := by
    apply C.mass_mono
    intro ω h
    apply decide_eq_true
    by_contra! none
    have agree : ∀ g ∈ tested, A.accepted J g (A.originalRound ω) =
        A.accepted J g (A.conditionedRound e ω) := by
      intro g hg
      by_contra! bad
      exact none g hg (decide_eq_true bad)
    exact (of_decide_eq_true h) (depends _ _ agree).symm
  have precision (g : A.Id) (mem : g ∈ ordinary) : C.mass (diff g) ≤ 16 * A.weight g / (L : ℚ) := by
    have nE := (Finset.mem_filter.mp mem).2
    simp only [exceptionalTo, not_or] at nE
    exact A.acceptance_disagreement_nonexceptional J p0 p1 e coins pos small Lpositive sizes heads colors g
      (Ne.symm nE.1) (Ne.symm nE.2.1) (Ne.symm nE.2.2)
  have coarse (g : A.Id) (mem : g ∈ E) : C.mass (diff g) ≤ 3 / (L : ℚ) := by
    have notForced : g ≠ e := fun h => notTested (h ▸ (Finset.mem_filter.mp mem).1)
    exact A.acceptance_disagreement_exceptional J p0 p1 e coins pos small Lpositive sizes g notForced
  have Lrat : 0 < (L : ℚ) := by exact_mod_cast Lpositive
  have ordinaryWeight : ∑ g ∈ ordinary, A.weight g ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun g _ _ => by
      unfold weight
      positivity)).trans totalWeight
  have precise : ∑ g ∈ ordinary, C.mass (diff g) ≤ 32 / (L : ℚ) := by
    calc
      _ ≤ ∑ g ∈ ordinary, 16 * A.weight g / (L : ℚ) := Finset.sum_le_sum precision
      _ = 16 * (∑ g ∈ ordinary, A.weight g) / (L : ℚ) := by
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [ordinaryWeight]) Lrat.le
  have coarsely : ∑ g ∈ E, C.mass (diff g) ≤ 12 / (L : ℚ) := by
    calc
      _ ≤ ∑ g ∈ E, (3 : ℚ) / (L : ℚ) := Finset.sum_le_sum coarse
      _ = (E.card : ℚ) * (3 / (L : ℚ)) := by simp
      _ ≤ 4 * (3 / (L : ℚ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast exceptions) (by positivity)
      _ = _ := by ring
  have split : (∑ g ∈ E, C.mass (diff g)) + (∑ g ∈ ordinary, C.mass (diff g)) =
      ∑ g ∈ tested, C.mass (diff g) :=
    Finset.sum_filter_add_sum_filter_not tested (A.exceptionalTo e) _
  change |(R.condition (A.accepted J e) pos).mass test - R.mass test| ≤ _
  rw [← rEq, ← lEq]
  refine (C.abs_mass_sub_le_disagreement right left).trans
    (detected.trans ((C.mass_exists_bool_finset_le tested diff).trans ?_))
  rw [← split]
  exact (add_le_add coarsely precise).trans_eq (by ring)

/-- The same comparison expressed for the joint event of acceptance
of the forced option and success of the test. -/
theorem acceptance_test_correlation (test : A.AcceptanceDraw → Bool) {bound : ℚ}
    (difference : |((A.acceptanceRound coins p p0 p1).condition (A.accepted J e) pos).mass test -
      (A.acceptanceRound coins p p0 p1).mass test| ≤ bound) :
    let R := A.acceptanceRound coins p p0 p1
    let w := R.mass (A.accepted J e)
    |R.mass (fun ω => A.accepted J e ω && test ω) - w * R.mass test| ≤ w * bound := by
  let R := A.acceptanceRound coins p p0 p1
  let w := R.mass (A.accepted J e)
  have hw : w ≠ 0 := pos.ne'
  have product : R.mass (fun ω => A.accepted J e ω && test ω) =
      w * (R.condition (A.accepted J e) pos).mass test := by
    rw [mass_condition]
    change R.mass _ = w * (R.mass _ / w)
    field_simp [hw]
  change |R.mass _ - w * R.mass test| ≤ w * bound
  rw [product, ← mul_sub, abs_mul, abs_of_nonneg pos.le]
  exact mul_le_mul_of_nonneg_left difference pos.le

end

end WeakTotalColoring.OptionTable


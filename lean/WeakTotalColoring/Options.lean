import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring
namespace FiniteProbability

universe u

variable {Ω : Type u}

theorem mass_or_le (P : FiniteProbability Ω) (a b : Ω → Bool) :
    P.mass (fun ω => a ω || b ω) ≤ P.mass a + P.mass b := by
  have partition := P.mass_partition (fun ω => a ω || b ω) a
  have left : (fun ω => !a ω && (a ω || b ω)) = (fun ω => !a ω && b ω) := by
    funext ω
    cases a ω <;> rfl
  have right : (fun ω => a ω && (a ω || b ω)) = a := by
    funext ω
    cases a ω <;> rfl
  rw [left, right, Rat.add_comm] at partition
  rw [← partition]
  apply Rat.add_le_add_left.mpr
  apply P.mass_mono
  intro ω h
  exact (Bool.and_eq_true_iff.mp h).2

/-- Union bound for a finite list of events. -/
theorem mass_any_le (P : FiniteProbability Ω) (events : List (Ω → Bool)) :
    P.mass (fun ω => events.any (fun e => e ω)) ≤ (events.map P.mass).sum := by
  induction events with
  | nil => simp [List.any, mass_const]
  | cons e events ih =>
    change P.mass (fun ω => e ω || events.any (fun f => f ω)) ≤ P.mass e + (events.map P.mass).sum
    exact Rat.le_trans (P.mass_or_le e (fun ω => events.any (fun f => f ω)))
      (Rat.add_le_add_left.mpr ih)

theorem mass_not (P : FiniteProbability Ω) (a : Ω → Bool) :
    P.mass (fun ω => !a ω) = 1 - P.mass a := by
  have partition : P.mass (fun ω => !a ω) + P.mass a = 1 := by
    simpa [mass_const] using P.mass_partition (fun _ => true) a
  rw [← partition, Rat.add_sub_cancel]

/-- An independent extra Bernoulli trial lowers the mean of an event to any
prescribed nonnegative value at most its original mean. -/
theorem thinning_parameter (P : FiniteProbability Ω) (event : Ω → Bool) (q : Rat)
    (positive : 0 < P.mass event) (qNonneg : 0 ≤ q) (qLe : q ≤ P.mass event) :
    ∃ r : Rat, 0 ≤ r ∧ r ≤ 1 ∧ P.mass event * r = q := by
  let r := q / P.mass event
  have cancel : r * P.mass event = q := Rat.div_mul_cancel (Rat.ne_of_gt positive)
  refine ⟨r, ?_, ?_, (Rat.mul_comm _ _).trans cancel⟩
  · apply Rat.not_lt.mp
    intro negative
    have h := (Rat.div_lt_iff positive).mp negative
    rw [Rat.zero_mul] at h
    exact Rat.not_lt.mpr qNonneg h
  · apply Rat.not_lt.mp
    intro tooLarge
    have h := (Rat.lt_div_iff positive).mp tooLarge
    rw [Rat.one_mul] at h
    exact Rat.not_lt.mpr qLe h

theorem mass_with_coin (P : FiniteProbability Ω) (event : Ω → Bool) (r : Rat)
    (nonneg : 0 ≤ r) (leOne : r ≤ 1) :
    (P.product (bernoulli r nonneg leOne)).mass (fun x => event x.1 && x.2) = P.mass event * r := by
  rw [P.mass_product]
  change _ = (P.expectation fun ω => if event ω then 1 else 0) * r
  rw [← P.expectation_mul_right]
  apply congrArg P.expectation
  funext ω
  cases h : event ω
  · simp [h, mass_const, Rat.zero_mul]
  · simp only [h, Bool.true_and, if_true, Rat.one_mul]
    change (bernoulli r nonneg leOne).mass id = r
    exact mass_bernoulli_true r nonneg leOne

end FiniteProbability

namespace Options

open FiniteProbability

universe u

variable {Ω : Type u}

/-- The isolation bound in the first step of Lemma 6.1, from a bound on the
combined marginal mass of head and color conflicts. -/
theorem isolation_mass_ge (P : FiniteProbability Ω) (competitors : List (Ω → Bool)) (p : Rat)
    (loadBound : (competitors.map P.mass).sum ≤ 2 * p) :
    1 - 2 * p ≤ P.mass (fun ω => !(competitors.any (fun e => e ω))) := by
  rw [P.mass_not, Rat.le_sub_iff]
  have bound := Rat.le_trans (P.mass_any_le competitors) loadBound
  simpa only [Rat.sub_add_cancel] using (Rat.add_le_add_left (c := 1 - 2 * p)).mpr bound

/-- The extra coin equalizes the unconditional acceptance mass to
`mass(proposal) * (1 - 2p)` when the tested proposal and isolation are independent. -/
theorem exists_equalized_isolation_coin (P : FiniteProbability Ω) (proposed isolated : Ω → Bool)
    (p : Rat) (targetPositive : 0 < 1 - 2 * p)
    (isolation : 1 - 2 * p ≤ P.mass isolated)
    (independent : P.mass (fun ω => proposed ω && isolated ω) = P.mass proposed * P.mass isolated) :
    ∃ coin : FiniteProbability Bool,
      (P.product coin).mass (fun x => (proposed x.1 && isolated x.1) && x.2) =
        P.mass proposed * (1 - 2 * p) := by
  have positive : 0 < P.mass isolated := Rat.not_le.mp fun contradiction =>
    Rat.not_le.mpr targetPositive (Rat.le_trans isolation contradiction)
  obtain ⟨r, nonneg, leOne, cancel⟩ := P.thinning_parameter isolated (1 - 2 * p)
    positive (Rat.le_of_lt targetPositive) isolation
  refine ⟨bernoulli r nonneg leOne, ?_⟩
  rw [P.mass_with_coin (fun ω => proposed ω && isolated ω) r nonneg leOne,
    independent, Rat.mul_assoc, cancel]

end Options
end WeakTotalColoring

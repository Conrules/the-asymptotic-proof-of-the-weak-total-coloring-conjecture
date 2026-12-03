import WeakTotalColoringMathlib.FiniteResampling
import WeakTotalColoringMathlib.FiniteProbabilityProducts

namespace WeakTotalColoring.FiniteProbability

noncomputable section
open scoped Classical

universe u
variable {Ω : Type u} (P : FiniteProbability Ω) (test : Ω → Bool)
  (positive : 0 < P.mass test) (hit : Ω → Prop)

local notation "Q" => resampleIfRejected P test positive

theorem resample_first_real_mass :
    (Q).toReal.mass (fun z => hit z.1) = P.toReal.mass hit := by
  rw [real_mass_as_rat, real_mass_as_rat]
  exact congrArg (fun q : Rat => (q : ℝ))
    (resample_first P test positive (fun x => if @decide (hit x) (Classical.propDecidable _) then 1 else 0))

theorem resample_second_real_mass :
    (Q).toReal.mass (fun z => hit z.2) = (P.condition test positive).toReal.mass hit := by
  rw [real_mass_as_rat, real_mass_as_rat]
  exact congrArg (fun q : Rat => (q : ℝ))
    (resample_second P test positive (fun x => if @decide (hit x) (Classical.propDecidable _) then 1 else 0))

theorem condition_real_mass_le :
    (P.condition test positive).toReal.mass hit ≤ P.toReal.mass hit / (P.mass test : ℝ) := by
  rw [real_mass_as_rat, mass_condition, Rat.cast_div, real_mass_as_rat]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast positive.le)
  have le : P.mass (fun x => test x && @decide (hit x) (Classical.propDecidable _)) ≤
      P.mass (fun x => @decide (hit x) (Classical.propDecidable _)) := by
    apply P.mass_mono
    intro x h
    simp only [Bool.and_eq_true] at h
    exact h.2
  exact_mod_cast le

theorem resample_insertion_real_le :
    (Q).toReal.mass (fun z => ¬ hit z.1 ∧ hit z.2) ≤
      P.toReal.mass (fun z => test z = false) * (P.condition test positive).toReal.mass hit := by
  rw [real_mass_as_rat, real_mass_as_rat, real_mass_as_rat, ← Rat.cast_mul]
  let mark (x : Ω) := @decide (hit x) (Classical.propDecidable _)
  have miss : (fun z => @decide (test z = false) (Classical.propDecidable _)) = fun z => !test z := by
    funext z
    cases test z <;> simp
  have flip : (fun z : Ω × Ω => @decide (¬ hit z.1 ∧ hit z.2) (Classical.propDecidable _)) =
      fun z => !mark z.1 && mark z.2 := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [mark]
  rw [miss,flip]
  exact_mod_cast resample_insertion_le P test mark positive

theorem resample_removal_real_le :
    (Q).toReal.mass (fun z => hit z.1 ∧ ¬ hit z.2) ≤ P.toReal.mass (fun z => hit z ∧ test z = false) := by
  rw [real_mass_as_rat, real_mass_as_rat]
  let mark (x : Ω) := @decide (hit x) (Classical.propDecidable _)
  have miss : (fun z => @decide (hit z ∧ test z = false) (Classical.propDecidable _)) =
      fun z => mark z && !test z := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [mark]
  have flip : (fun z : Ω × Ω => @decide (hit z.1 ∧ ¬ hit z.2) (Classical.propDecidable _)) =
      fun z => mark z.1 && !mark z.2 := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [mark]
  rw [miss,flip]
  exact_mod_cast resample_removal_le P test mark positive

theorem resample_disagreement_real_le :
    (Q).toReal.mass (fun z => ¬ (hit z.1 ↔ hit z.2)) ≤
      P.toReal.mass (fun z => hit z ∧ test z = false) +
        P.toReal.mass (fun z => test z = false) * (P.condition test positive).toReal.mass hit := by
  refine (((Q).toReal.mass_mono_of_event_imp
    (second := fun z => (hit z.1 ∧ ¬ hit z.2) ∨ (¬ hit z.1 ∧ hit z.2)) (fun z h => ?_)).trans
      ((Q).toReal.mass_or_le _ _)).trans (add_le_add
        (resample_removal_real_le P test positive hit) (resample_insertion_real_le P test positive hit))
  tauto

theorem independentTrials_real_mass_coordinate {n : ℕ} {A : Fin n → Type*}
    (trials : (w : Fin n) → FiniteProbability (A w)) (w : Fin n) (event : A w → Prop) :
    (independentTrials trials).toReal.mass (fun ω => event (ω w)) = (trials w).toReal.mass event := by
  rw [real_mass_as_rat,real_mass_as_rat]
  exact congrArg (fun q : Rat => (q : ℝ)) (mass_coordinate trials w (fun a => decide (event a)))

end
end WeakTotalColoring.FiniteProbability

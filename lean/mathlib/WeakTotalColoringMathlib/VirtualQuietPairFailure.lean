import WeakTotalColoringMathlib.VirtualQuietJointRates

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators Classical
open FiniteProbability RealFiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
    (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive
local notation "trial" => rowTrials bits nonempty timePositive
local notation "weight" => nominationWeight bits nonempty timePositive

/-- Averaging over the retained proposal charges the total weight of
the exceptional draws, regardless of how they are specified. -/
theorem jointError_retainedAt_le_of_exceptions (x : Fin n)
    (event : ((w : Fin n) → RawDraw G bits M w) → Prop)
    (bad : RawDraw G bits M x → Prop) {δ η : ℝ} (δ0 : 0 ≤ δ)
    (small : (trial x).toReal.mass bad ≤ η)
    (separated : ∀ a : RawDraw G bits M x, ¬ bad a →
      jointError bits nonempty timePositive event (liveNomination old bits a) ≤ weight a*δ) :
    jointError bits nonempty timePositive event (retainedAt old bits · x) ≤ δ+η := by
  let exceptions := Finset.univ.filter bad
  have hbad : (∑ a ∈ exceptions, weight a) ≤ η := by
    rw [nominationWeight_sum_eq_mass]
    exact ((trial x).toReal.mass_mono_of_event_imp (fun a ha => (Finset.mem_filter.mp ha).2)).trans small
  have split : (law).mass (retainedAt old bits · x) =
      ∑ a : RawDraw G bits M x, (law).mass (liveNomination old bits a) := by
    simpa only [true_and] using retainedAt_mass_split old bits nonempty timePositive x (fun _ => True)
  unfold jointError
  rw [split,retainedAt_mass_split old bits nonempty timePositive x event,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : RawDraw G bits M x, jointError bits nonempty timePositive event (liveNomination old bits a) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : RawDraw G bits M x, (weight a*δ + if bad a then weight a else 0) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hit : bad a
      · rw [if_pos hit]
        exact ((jointError_le_mass bits nonempty timePositive event _).trans
          (liveNomination_mass_le_weight old bits nonempty timePositive a)).trans
            (le_add_of_nonneg_left (mul_nonneg (mass_interval (trial x).toReal _).1 δ0))
      · simpa only [if_neg hit,add_zero] using separated a hit
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_nominationWeight,one_mul,← Finset.sum_filter]
      exact add_le_add le_rfl hbad

/-- The conjunction of two quiet-color events has small covariance with
failure at any fixed source. Both statements are evaluated on the same
virtual proposal experiment. -/
theorem colorQuiet_pair_failure_joint_error (u v x : Fin n) (c d : Fin (D+1))
    (degrees : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ) :
    jointError bits nonempty timePositive
      (fun ω => neighborColorQuiet old bits u c ω ∧ neighborColorQuiet old bits v d ω)
      (fun ω => ¬ retainedAt old bits ω x) ≤ 2*quietCouplingError D ρ+2*ρ := by
  let first := neighborColorQuiet (M := M) old bits u c
  let second := neighborColorQuiet (M := M) old bits v d
  let event := fun ω => first ω ∧ second ω
  let bad := fun (a : RawDraw G bits M x) => drawnColor old bits x a = c ∨ drawnColor old bits x a = d
  have δ0 : 0 ≤ quietCouplingError D ρ := by unfold quietCouplingError; positivity
  have ex : (trial x).toReal.mass bad ≤ 2*ρ := by
    exact (((trial x).toReal.mass_or_le (fun a => drawnColor old bits x a = c)
      (fun a => drawnColor old bits x a = d)).trans
        (add_le_add ((rowTrial_color_mass_le old bits nonempty timePositive x c).trans (marginal x))
          ((rowTrial_color_mass_le old bits nonempty timePositive x d).trans (marginal x)))).trans_eq (by ring)
  rw [jointError_compl_right]
  apply jointError_retainedAt_le_of_exceptions old bits nonempty timePositive x event bad (by positivity) ex
  intro a h
  let positive := nominationTest_positive old bits nonempty timePositive a (by linarith only [small]) marginal
  let Q := (nominationCoupling old bits nonempty timePositive a positive).toReal
  let firstDiff := fun ω : (w : Fin n) → CoupledDraw G bits M w =>
    ¬ (first (fun w => (ω w).2) ↔ first (fun w => (ω w).1))
  let secondDiff := fun ω : (w : Fin n) → CoupledDraw G bits M w =>
    ¬ (second (fun w => (ω w).2) ↔ second (fun w => (ω w).1))
  have firstSmall : Q.mass firstDiff ≤ quietCouplingError D ρ :=
    nominationCoupling_colorQuiet_disagreement_le old bits a c nonempty timePositive positive small marginal u degrees ρ0
      (fun eq => h (Or.inl eq))
  have secondSmall : Q.mass secondDiff ≤ quietCouplingError D ρ :=
    nominationCoupling_colorQuiet_disagreement_le old bits a d nonempty timePositive positive small marginal v degrees ρ0
      (fun eq => h (Or.inr eq))
  have eventSmall : Q.mass (fun ω => ¬ (event (fun w => (ω w).2) ↔ event (fun w => (ω w).1))) ≤
      2*quietCouplingError D ρ := by
    calc
      _ ≤ Q.mass (fun ω => firstDiff ω ∨ secondDiff ω) := by
        apply mass_mono_of_event_imp
        intro ω no
        by_cases firstEq : first (fun w => (ω w).2) ↔ first (fun w => (ω w).1)
        · by_cases secondEq : second (fun w => (ω w).2) ↔ second (fun w => (ω w).1)
          · exact False.elim (no (and_congr firstEq secondEq))
          · exact Or.inr secondEq
        · exact Or.inl firstEq
      _ ≤ Q.mass firstDiff + Q.mass secondDiff := Q.mass_or_le firstDiff secondDiff
      _ ≤ _ := (add_le_add firstSmall secondSmall).trans_eq (by ring)
  exact (liveNomination_joint_error_of_coupling old bits a nonempty timePositive positive event _ eventSmall).trans
    (mul_le_mul_of_nonneg_right (liveNomination_mass_le_weight old bits nonempty timePositive a) (by positivity))

theorem colorQuiet_pair_failureCovariance_bound (regular : G.Regular D) {E : ℝ}
    (balance : CutBalance old bits E) (largeD : 16 ≤ D) (slack : E ≤ (D : ℝ)/4)
    (u v x : Fin n) (c d : Fin (D+1)) :
    jointError bits nonempty timePositive
      (fun ω => neighborColorQuiet old bits u c ω ∧ neighborColorQuiet old bits v d ω)
      (fun ω => ¬ retainedAt old bits ω x) ≤ 2344/(D : ℝ) := by
  have size : (16 : ℝ) ≤ D := by exact_mod_cast largeD
  have positive : 0 < (D : ℝ) := by linarith only [size]
  have small : 2*(4/(D:ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ positive).mpr
    linarith only [size]
  have h := colorQuiet_pair_failure_joint_error old bits nonempty timePositive u v x c d (fun w => (regular w).le)
    (by positivity : 0 ≤ 4/(D:ℝ)) small
    (fun w => (reciprocal_palette_bounds positive slack (balance.crossing w)).2.1)
  rw [quietCouplingError_at_inverse (by omega)] at h
  exact h.trans (by ring_nf; exact le_rfl)

end

end WeakTotalColoring.VirtualColoring

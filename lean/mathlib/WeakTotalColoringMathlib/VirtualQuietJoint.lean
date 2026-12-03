import WeakTotalColoringMathlib.VirtualNominationAveraging
import WeakTotalColoringMathlib.VirtualHeadJointRates

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive

def quietCouplingError (D : ℕ) (ρ : ℝ) : ℝ :=
  4*ρ+4*(D:ℝ)*ρ^2+(D:ℝ)*ρ*(4*ρ+16*(D:ℝ)*ρ^2)

def failureQuietCouplingError (D : ℕ) (ρ : ℝ) : ℝ :=
  (6*ρ+16*(D:ℝ)*ρ^2)+quietCouplingError D ρ

variable (degrees : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
  (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)

include degrees ρ0 small marginal

private theorem liveNomination_quiet_jointError_le (v : Fin n) (c : Fin (D+1)) {w : Fin n}
    (a : RawDraw G bits M w) (color : drawnColor old bits w a ≠ c) :
    jointError bits nonempty timePositive (neighborColorQuiet old bits v c) (liveNomination old bits a) ≤
      nominationWeight bits nonempty timePositive a*quietCouplingError D ρ := by
  let positive := nominationTest_positive old bits nonempty timePositive a (by linarith only [small]) marginal
  exact (liveNomination_joint_error_of_coupling old bits a nonempty timePositive positive
    (neighborColorQuiet old bits v c) (quietCouplingError D ρ)
    (nominationCoupling_colorQuiet_disagreement_le old bits a c nonempty timePositive positive small marginal v degrees ρ0 color)).trans
      (mul_le_mul_of_nonneg_right (liveNomination_mass_le_weight old bits nonempty timePositive a)
        (by unfold quietCouplingError; positivity))

/-- Approximate independence of virtual source failure and the
absence of retained neighbors of a prescribed color. -/
theorem colorQuiet_failure_joint_error (v x : Fin n) (c : Fin (D+1)) :
    jointError bits nonempty timePositive (neighborColorQuiet old bits v c) (fun ω => ¬ retainedAt old bits ω x) ≤
      quietCouplingError D ρ+ρ := by
  rw [jointError_compl_right]
  exact jointError_retainedAt_le old bits nonempty timePositive (neighborColorQuiet old bits v c) c x
    (by unfold quietCouplingError; positivity) (marginal x)
      (fun a color => liveNomination_quiet_jointError_le old bits nonempty timePositive degrees ρ0 small marginal v c a color)

/-- The color event also separates from the event that a prescribed
source family uses a head. This specializes to within-block winners. -/
theorem colorQuiet_headUsedFrom_joint_error (v y : Fin n) (c : Fin (D+1)) (S : Finset (Fin n)) :
    jointError bits nonempty timePositive (neighborColorQuiet old bits v c) (headUsedFrom old bits S y) ≤
      ρ+(S.card:ℝ)*ρ*quietCouplingError D ρ := by
  simpa using jointError_headUsedFrom_le old bits nonempty timePositive (neighborColorQuiet old bits v c) c S ∅ y
    (show 0 ≤ quietCouplingError D ρ by unfold quietCouplingError; positivity) ρ0 marginal
      (fun {_} a _ color => liveNomination_quiet_jointError_le old bits nonempty timePositive degrees ρ0 small marginal v c a color)

theorem colorQuiet_emptyHead_joint_error (v y : Fin n) (c : Fin (D+1)) :
    jointError bits nonempty timePositive (neighborColorQuiet old bits v c) (fun ω => ¬ headUsed old bits ω y) ≤
      ρ+(D:ℝ)*ρ*quietCouplingError D ρ := by
  rw [jointError_compl_right,← headUsedFrom_neighbors old bits y]
  refine (colorQuiet_headUsedFrom_joint_error old bits nonempty timePositive degrees ρ0 small marginal v y c _).trans ?_
  have card : ((neighbors G y).card:ℝ) ≤ D := by exact_mod_cast (neighbors_card G y).trans_le (degrees y)
  have nonneg : 0 ≤ ρ*quietCouplingError D ρ := by unfold quietCouplingError; positivity
  simpa only [mul_assoc] using add_le_add_right (mul_le_mul_of_nonneg_right card nonneg) ρ

/-- Being eligible for a neutral assignment approximately separates
from a head being empty, uniformly in the tested head and source. -/
theorem failureQuiet_emptyHead_joint_error (v y : Fin n) (c : Fin (D+1)) :
    jointError bits nonempty timePositive (fun ω => ¬ retainedAt old bits ω v ∧ neighborColorQuiet old bits v c ω)
      (fun ω => ¬ headUsed old bits ω y) ≤ 2*ρ+(D:ℝ)*ρ*failureQuietCouplingError D ρ := by
  let E (ω : (w : Fin n) → RawDraw G bits M w) :=
    ¬ retainedAt old bits ω v ∧ neighborColorQuiet old bits v c ω
  have δ0 : 0 ≤ failureQuietCouplingError D ρ := by unfold failureQuietCouplingError quietCouplingError; positivity
  have core := jointError_headUsedFrom_le old bits nonempty timePositive E c (neighbors G y) {v} y δ0 ρ0 marginal
    (fun {w} a noV color => by
      let positive := nominationTest_positive old bits nonempty timePositive a (by linarith only [small]) marginal
      have different : v ≠ w := by simpa only [Finset.mem_singleton,ne_comm] using noV
      exact (liveNomination_joint_error_of_coupling old bits a nonempty timePositive positive E
        (failureQuietCouplingError D ρ)
        (nominationCoupling_failureQuiet_disagreement_le old bits nonempty timePositive a positive
          different c color degrees ρ0 small marginal)).trans
            (mul_le_mul_of_nonneg_right (liveNomination_mass_le_weight old bits nonempty timePositive a) δ0))
  rw [jointError_compl_right,← headUsedFrom_neighbors old bits y]
  have card : ((neighbors G y).card:ℝ) ≤ D := by exact_mod_cast (neighbors_card G y).trans_le (degrees y)
  have sum := mul_le_mul_of_nonneg_right card (mul_nonneg ρ0 δ0)
  simp only [Finset.card_singleton,Nat.cast_one] at core
  nlinarith only [core,sum]

end
end WeakTotalColoring.VirtualColoring

import WeakTotalColoringMathlib.SparseStartupDiscard
import WeakTotalColoringMathlib.SparseStartupRowExposure
import WeakTotalColoringMathlib.VirtualExposureBudget

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open FiniteProbability VirtualColoring NarrowCells

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
variable (timePositive : 0 < M) (priorityPositive : 0 < P)
variable (extra : (i : Fin n) → FiniteProbability (Fin (D+1) → Bool))
variable (target : Rat) (target0 : 0 ≤ target)

set_option hygiene false in
local notation "trial" => startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0
set_option hygiene false in
local notation "takeRaw" => rowExposureRaw (G := G) (D := D) (M := M) (P := P) bits

theorem startupTrials_rawHead_mass_le (x y : Fin n) :
    (trial x).toReal.mass (fun draw => drawnHead bits x (takeRaw x draw) = y) ≤
      1/((crossingHeads G bits x).length : ℝ) := by
  let p := thinningProbability old R missing bits nonempty timePositive priorityPositive target
  let p0 := thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive target0
  let p1 := thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target
  let first := narrowTrials bits nonempty timePositive p p0 p1 x
  let second := (uniformFin P priorityPositive).product (extra x)
  have projection : (first.product second).toReal.mass (fun draw => drawnHead bits x draw.1.1 = y) =
      first.toReal.mass (fun draw => drawnHead bits x draw.1 = y) := by
    simpa only [and_true,real_mass_true,mul_one] using
      real_mass_product_and first second (fun draw => drawnHead bits x draw.1 = y) (fun _ => True)
  change (first.product second).toReal.mass _ ≤ _
  rw [projection]
  exact narrowTrials_mass_head_le bits nonempty timePositive p p0 p1 x y

theorem startupTrials_exposure_marginals {ρ : Rat}
    (marginal : ∀ i, 1/((crossingHeads G bits i).length : ℝ) ≤ (ρ : ℝ)) :
    (∀ i y, (trial i).mass (headQuery bits takeRaw y i) ≤ ρ) ∧
      (∀ i c, (trial i).mass (fun a => decide (drawnColor old bits i (takeRaw i a) = c)) ≤ ρ) := by
  constructor
  · intro i y
    apply (Rat.cast_le (K := ℝ)).mp
    rw [← mass_toReal]
    have event : (fun a => headQuery bits takeRaw y i a = true) =
        fun a => drawnHead bits i (takeRaw i a) = y := by
      funext a
      exact decide_eq_true_eq
    rw [event]
    exact (startupTrials_rawHead_mass_le old R missing bits nonempty timePositive priorityPositive
      extra target target0 i y).trans (marginal i)
  · intro i c
    apply (Rat.cast_le (K := ℝ)).mp
    rw [← mass_toReal]
    have event : (fun a => decide (drawnColor old bits i (takeRaw i a) = c) = true) =
        fun a => drawnColor old bits i (takeRaw i a) = c := by
      funext a
      exact decide_eq_true_eq
    rw [event]
    exact (startupTrials_rawColor_mass_le old R missing bits nonempty timePositive priorityPositive
      extra target target0 i c).trans (marginal i)

end
end WeakTotalColoring.SparseStartup

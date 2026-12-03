import WeakTotalColoringMathlib.VirtualProposalMarginals
import WeakTotalColoringMathlib.Section5CutScales

namespace WeakTotalColoring.VirtualColoring

open scoped Classical
noncomputable section

universe u

private theorem mass_complement {Ω : Type u} (P : RealFiniteProbability Ω) (event : Ω → Prop) :
    P.mass (fun ω => ¬ event ω) = 1 - P.mass event := by
  have all : (fun ω => event ω ∨ ¬ event ω) = fun _ => True := by
    funext ω
    exact propext ⟨fun _ => trivial,fun _ => Classical.em (event ω)⟩
  have add := FiniteProbability.real_mass_disjoint_add P event (fun ω => ¬ event ω) (fun _ hit no => no hit)
  rw [all, RealFiniteProbability.mass_const, if_pos trivial] at add
  linarith

/-- The limiting probability that a vertex proposal is rejected or a head is unused. -/
def failureLimit : ℝ := 1 - retentionLimit

variable {n D : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (tag : Fin n → Tag) (bits : Fin n → Bool)

private theorem cutSlack {E : ℝ} (large : 65536 ≤ D) (small : E ^ 4 ≤ 256 * (D : ℝ) ^ 3) :
    E ≤ (D : ℝ) / 4 := by
  have size : (65536 : ℝ) ≤ D := by exact_mod_cast large
  have degree : (0 : ℝ) ≤ D := by positivity
  have largePower : 256 * (D : ℝ) ^ 3 ≤ ((D : ℝ) / 4) ^ 4 := by
    calc
      _ ≤ ((D : ℝ) / 256) * (D : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge (small.trans largePower)) (pow_lt_pow_left₀ h (by positivity) (by decide))

/-- A cut supplied by the initial Section 5 estimates gives a finite
proposal model with uniform, explicit errors for (B_x) and (E_y).
The priorities use a grid of (D^2) times. -/
theorem section5_virtual_failure_marginals {K : Nat} {z : ℚ}
    (positiveZ : 0 < z) (large : 65536 ≤ D)
    (good : ColorCut.Section5CutGood old regular tag K z bits)
    (error : (z + (K : ℚ) / 2) ^ 4 ≤ 256 * (D : ℚ) ^ 3) :
    ∃ (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < D ^ 2),
      let P := proposalLaw bits nonempty timePositive
      let E := (z : ℝ) + (K : ℝ) / 2
      (∀ x, |P.mass (fun outcome => ¬ retainedAt old bits outcome x) - failureLimit| ≤
        20 * E / D + 66 / D + 10 / ((D ^ 2 : Nat) : ℝ)) ∧
      (∀ y, |P.mass (fun outcome => ¬ headUsed old bits outcome y) - failureLimit| ≤
        85 * E / D + 264 / D + 40 / ((D ^ 2 : Nat) : ℝ)) := by
  let E := (z : ℝ) + (K : ℝ) / 2
  have e : 0 ≤ E := by
    have pos := (Rat.cast_lt (K := ℝ)).mpr positiveZ
    simp only [Rat.cast_zero] at pos
    dsimp [E]
    positivity
  have realErr : E ^ 4 ≤ 256 * (D : ℝ) ^ 3 := by
    have cast := (Rat.cast_le (K := ℝ)).mpr error
    push_cast at cast
    exact cast
  have slack := cutSlack large realErr
  have dPos : 0 < D := by omega
  have time : 0 < D ^ 2 := pow_pos dPos 2
  have largeM : 4 ≤ D ^ 2 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ D by omega) 2
    exact h
  have balanced := cutBalance_of_section5CutGood old bits tag regular good
  have nonempty := CutBalance.nonempty old bits balanced dPos slack
  let P := proposalLaw bits nonempty time
  refine ⟨nonempty, time, ?_, ?_⟩
  · intro x
    change |P.mass (fun outcome => ¬ retainedAt old bits outcome x) - failureLimit| ≤ _
    rw [mass_complement, failureLimit, show 1 - P.mass (fun outcome => retainedAt old bits outcome x) -
      (1 - retentionLimit) = -(P.mass (fun outcome => retainedAt old bits outcome x) - retentionLimit) by ring, abs_neg]
    exact retainedAt_marginal_error old bits nonempty time regular balanced (by omega) largeM e slack x
  · intro y
    change |P.mass (fun outcome => ¬ headUsed old bits outcome y) - failureLimit| ≤ _
    rw [mass_complement, failureLimit, show 1 - P.mass (fun outcome => headUsed old bits outcome y) -
      (1 - retentionLimit) = -(P.mass (fun outcome => headUsed old bits outcome y) - retentionLimit) by ring, abs_neg]
    exact headUsed_marginal_error old bits nonempty time regular balanced (by omega) largeM e slack y

end

end WeakTotalColoring.VirtualColoring


import WeakTotalColoringMathlib.OptionTestFamilies

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- Acceptance at one source is a disjoint union, even after adding
an arbitrary common test. -/
theorem source_joint_mass (J : Graph (Fin n)) (P : FiniteProbability A.AcceptanceDraw)
    (x : Fin n) (test : A.AcceptanceDraw → Bool) :
    P.mass (fun ω => A.sourceTaken J x ω && test ω) =
      ∑ g ∈ A.sourceOptions x, P.mass (fun ω => A.accepted J g ω && test ω) := by
  have layout : (fun ω => (A.sourceTaken J x ω && test ω) = true) =
      fun ω => ∃ g ∈ A.sourceOptions x, (A.accepted J g ω && test ω) = true := by
    funext ω
    apply propext
    simp only [sourceTaken, Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨g, gm, hg⟩, t⟩
      exact ⟨g, gm, hg, t⟩
    · rintro ⟨g, gm, hg, t⟩
      exact ⟨⟨g, gm, hg⟩, t⟩
  apply (Rat.cast_injective (α := ℝ))
  rw [← mass_toReal, layout]
  rw [real_mass_union_unique P.toReal (A.sourceOptions x) (fun g ω => (A.accepted J g ω && test ω) = true)
    (fun ω e f em fm ep fp => A.accepted_equal_of_same_source (Bool.and_eq_true_iff.mp ep).1
      (Bool.and_eq_true_iff.mp fp).1 ((A.mem_sourceOptions.mp em).trans (A.mem_sourceOptions.mp fm).symm))]
  simp only [mass_toReal, Rat.cast_sum]

/-- A correlation estimate for all but one option at a source gives a
source-level estimate. Its extra error is the maximum weight of that
exceptional option. -/
theorem source_joint_correlation (J : Graph (Fin n)) (P : FiniteProbability A.AcceptanceDraw)
    {ρ : ℚ} (rho0 : 0 ≤ ρ)
    (marginal : ∀ e, P.mass (A.accepted J e) = ρ * A.weight e)
    {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (x : Fin n) (nonempty : 0 < (A.row x).length) (test : A.AcceptanceDraw → Bool)
    (exception : A.Id → Prop) (one : ((A.sourceOptions x).filter exception).card ≤ 1)
    (individual : ∀ e ∈ A.sourceOptions x, ¬ exception e →
      |P.mass (fun ω => A.accepted J e ω && test ω) - (ρ * A.weight e) * P.mass test| ≤
        (ρ * A.weight e) * (44 / (L : ℚ))) :
    |P.mass (fun ω => A.sourceTaken J x ω && test ω) - ρ * P.mass test| ≤
      ρ * (45 / (L : ℚ)) := by
  let S := A.sourceOptions x
  let D := fun e => P.mass (fun ω => A.accepted J e ω && test ω) - (ρ * A.weight e) * P.mass test
  let loose := fun e => if exception e then ρ * A.weight e else 0
  let fine := fun e => (ρ * A.weight e) * (44 / (L : ℚ))
  have total : ∑ e ∈ S, (ρ * A.weight e) * P.mass test = ρ * P.mass test := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, A.source_weight_sum x nonempty, mul_one, S]
  have layout : P.mass (fun ω => A.sourceTaken J x ω && test ω) - ρ * P.mass test =
      ∑ e ∈ S, D e := by
    unfold D
    rw [Finset.sum_sub_distrib, total]
    rw [A.source_joint_mass J P]
  have upper (e : A.Id) (mem : e ∈ S) : |D e| ≤ loose e + fine e := by
    let w := ρ * A.weight e
    have w0 : 0 ≤ w := mul_nonneg rho0 (by unfold weight; positivity)
    have fine0 : 0 ≤ fine e := mul_nonneg w0 (by positivity)
    let M := P.mass (fun ω => A.accepted J e ω && test ω)
    let a := w * P.mass test
    by_cases bad : exception e
    · have m0 : 0 ≤ M := P.mass_nonneg _
      have m1 : M ≤ w := by
        change M ≤ ρ * A.weight e
        rw [← marginal e]
        exact P.mass_mono (fun ω hw => (Bool.and_eq_true_iff.mp hw).1)
      have a0 : 0 ≤ a := mul_nonneg w0 (P.mass_nonneg _)
      have a1 : a ≤ w := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (P.mass_le_one test) w0
      have close : |D e| ≤ w := by
        change |M - a| ≤ w
        exact abs_le.mpr ⟨by linarith only [m0, a1], by linarith only [m1, a0]⟩
      apply close.trans
      change w ≤ (if exception e then w else 0) + fine e
      simpa only [if_pos bad, add_zero] using add_le_add (le_refl w) fine0
    · simpa only [loose, if_neg bad, zero_add] using individual e mem bad
  have looseSum : ∑ e ∈ S, loose e ≤ ρ * (1 / (L : ℚ)) := by
    have w0 : 0 ≤ ρ * (1 / (L : ℚ)) := mul_nonneg rho0 (by positivity)
    unfold loose
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _e ∈ S.filter exception, ρ * (1 / (L : ℚ)) := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (A.option_weight_le_inverse Lpositive sizes e) rho0
      _ = ((S.filter exception).card : ℚ) * (ρ * (1 / (L : ℚ))) := by simp
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast one : ((S.filter exception).card : ℚ) ≤ 1) w0
  have fineSum : ∑ e ∈ S, fine e = ρ * (44 / (L : ℚ)) := by
    unfold fine
    simp only [← Finset.sum_mul, ← Finset.mul_sum, A.source_weight_sum x nonempty, mul_one, S]
  rw [layout]
  calc
    _ ≤ ∑ e ∈ S, |D e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ S, (loose e + fine e) := Finset.sum_le_sum upper
    _ ≤ ρ * (1 / (L : ℚ)) + ρ * (44 / (L : ℚ)) := by
      rw [Finset.sum_add_distrib, fineSum]
      exact add_le_add looseSum le_rfl
    _ = _ := by ring

end

end WeakTotalColoring.OptionTable


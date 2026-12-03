import WeakTotalColoringMathlib.FiniteAdaptiveExposure

namespace WeakTotalColoring
namespace AdaptiveExposure
namespace QueryPlan

universe u

noncomputable section
open FiniteProbability
open scoped Classical

variable {n : ℕ} {domain : Fin n → Type u} {trials : Trials domain}
  {prior : List (CoordinateAnswer domain)}

private theorem abs_expectation_sub_le {Ω : Type u} (P : RealFiniteProbability Ω)
    (f g : Ω → ℝ) (bad : Ω → Prop) (C : ℝ)
    (h : P.AlmostSure (fun w => |f w - g w| ≤ C * (if bad w then 1 else 0))) :
    |P.expectation f - P.expectation g| ≤ C * P.mass bad := by
  classical
  change |P.expectation f - P.expectation g| ≤ C * P.expectation (fun w => if bad w then 1 else 0)
  apply abs_le.mpr
  have h₁ := P.expectation_mono_of_almostSure (f := g)
    (g := fun w => f w + C * (if bad w then 1 else 0))
    (h.mono fun w hw => by have hl := (abs_le.mp hw).1; linarith only [hl])
  have h₂ := P.expectation_mono_of_almostSure (f := f)
    (g := fun w => g w + C * (if bad w then 1 else 0))
    (h.mono fun w hw => by have hu := (abs_le.mp hw).2; linarith only [hu])
  rw [RealFiniteProbability.expectation_add, RealFiniteProbability.expectation_mul] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

private theorem abs_sub_le_two_mul {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  obtain ⟨h₃, h₄⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The mean conditional probability of a bad completion equals the initial bad probability. -/
theorem expectation_leaf_mass (plan : QueryPlan trials prior) (bad : Outcome domain → Prop) :
    plan.law.toReal.expectation (fun w => (plan.leafLaw w).toReal.mass bad) = plan.law.toReal.mass bad := by
  classical
  let I : Outcome domain → Rat := fun w => if bad w then 1 else 0
  have hI (P : FiniteProbability (Outcome domain)) : (P.expectation I : ℝ) = P.toReal.mass bad := by
    rw [← expectation_toReal]
    unfold RealFiniteProbability.mass
    apply congrArg P.toReal.expectation
    funext w
    by_cases hw : bad w <;> simp [I, hw]
  simpa only [terminalMean_eq_expectation, hI] using expectation_terminalMean plan I

/-- Finite adaptive concentration with an exceptional event.
The bounded Lipschitz extension agrees with the original statistic on good outcomes.
On that event, the terminal transcript determines the statistic among good completions.
The threshold t controls the conditional exceptional mass on the terminal transcript. -/
theorem statistic_abs_tail_of_extension (plan : QueryPlan trials prior)
    (X Y : Outcome domain → Rat) (good : Outcome domain → Prop)
    (M : ℝ) (hM : 0 ≤ M) (K : Rat) (hK : 0 < K) (hOsc : OscillatesBy Y K)
    (hX : plan.law.toReal.AlmostSure (fun w => |(X w : ℝ)| ≤ M))
    (hY : ∀ w, |(Y w : ℝ)| ≤ M)
    (hAgree : ∀ w, good w → Y w = X w)
    (hDetermines : plan.law.toReal.AlmostSure (fun w => good w →
      (plan.leafLaw w).toReal.AlmostSure (fun v => good v → X v = X w)))
    (B z t : ℝ) (hB : 0 < B) (hz : 0 < z) (ht : 0 < t)
    (hBudget : plan.law.toReal.AlmostSure (fun w => good w → (plan.hitBudget w : ℝ) ≤ B)) :
    let badMass := plan.law.toReal.mass (fun w => ¬good w)
    plan.law.toReal.mass (fun w =>
      z + 2 * M * (badMass + t) ≤ |(X w : ℝ) - (plan.law.expectation X : ℝ)|) ≤
      2 * Real.exp (-(z ^ 2) / (2 * ((K : ℝ) ^ 2 * B + (K : ℝ) * z))) + badMass / t + badMass := by
  classical
  let P := plan.law.toReal
  let bad (w : Outcome domain) := ¬good w
  let e := P.mass bad
  let conditionalBad (w : Outcome domain) := (plan.leafLaw w).toReal.mass bad
  let mX := (plan.law.expectation X : ℝ)
  let mY := (plan.law.expectation Y : ℝ)
  let lastY (w : Outcome domain) := (terminalMean Y plan w : ℝ)
  let tail (w : Outcome domain) := z ≤ |lastY w - mY| ∧ (plan.hitBudget w : ℝ) ≤ B
  let over (w : Outcome domain) := t ≤ conditionalBad w
  let dev (w : Outcome domain) := z + 2 * M * (e + t) ≤ |(X w : ℝ) - mX|
  have hMean : |mY - mX| ≤ 2 * M * e := by
    dsimp only [mY, mX]
    rw [← expectation_toReal, ← expectation_toReal]
    apply abs_expectation_sub_le P _ _ bad (2 * M)
    intro row hr hp
    by_cases hg : good row.1
    · simp [bad, hg, hAgree _ hg]
    · simpa [bad, hg] using abs_sub_le_two_mul (hY _) (hX row hr hp)
  have hTerminal : P.AlmostSure (fun w => good w → |lastY w - (X w : ℝ)| ≤ 2 * M * conditionalBad w) := by
    intro row hr hp hg
    dsimp only [lastY]
    rw [terminalMean_eq_expectation, ← expectation_toReal,
      ← RealFiniteProbability.expectation_const (plan.leafLaw row.1).toReal (X row.1 : ℝ)]
    apply abs_expectation_sub_le (plan.leafLaw row.1).toReal _ _ bad (2 * M)
    intro v hv hpos
    by_cases hgood : good v.1
    · simp [bad, hgood, hAgree _ hgood, hDetermines row hr hp hg v hv hpos hgood]
    · simpa [bad, hgood] using abs_sub_le_two_mul (hY v.1) (hX row hr hp)
  have hSubset : P.AlmostSure (fun w => dev w → (tail w ∨ over w) ∨ bad w) := by
    intro row hr hp hDev
    by_cases hg : good row.1
    · by_cases hBig : over row.1
      · exact Or.inl (Or.inr hBig)
      · left
        left
        refine ⟨?_, hBudget row hr hp hg⟩
        have hLast := hTerminal row hr hp hg
        have hTwoM : 0 ≤ (2 : ℝ) * M := mul_nonneg (by norm_num) hM
        have hSmall := mul_le_mul_of_nonneg_left (lt_of_not_ge hBig).le hTwoM
        have hTri : |(X row.1 : ℝ) - mX| ≤
            |lastY row.1 - (X row.1 : ℝ)| + |lastY row.1 - mY| + |mY - mX| := by
          let a := (X row.1 : ℝ) - lastY row.1
          let b := lastY row.1 - mY
          let c := mY - mX
          calc
            _ = |(a + b) + c| := by dsimp only [a, b, c]; congr 1; ring
            _ ≤ |a + b| + |c| := abs_add_le _ _
            _ ≤ |a| + |b| + |c| := add_le_add (abs_add_le a b) le_rfl
            _ = _ := by dsimp only [a, b, c]; rw [abs_sub_comm (X row.1 : ℝ) (lastY row.1)]
        dsimp only [dev] at hDev
        linarith only [hDev, hTri, hSmall, hLast, hMean]
    · exact Or.inr hg
  have hOver : P.mass over ≤ e / t := by
    change P.mass over ≤ P.mass bad / t
    rw [← expectation_leaf_mass plan bad]
    exact P.mass_le_expectation_div over conditionalBad t ht
      (fun _ _ _ => RealFiniteProbability.expectation_nonneg _ _ (fun v _ _ => by
        by_cases h : bad v.1 <;> simp [h])) (fun _ _ _ h => h)
  calc
    _ ≤ P.mass (fun w => (tail w ∨ over w) ∨ bad w) := P.mass_mono_of_almostSure hSubset
    _ ≤ P.mass (fun w => tail w ∨ over w) + e := P.mass_or_le _ _
    _ ≤ (P.mass tail + P.mass over) + e := add_le_add (P.mass_or_le tail over) le_rfl
    _ ≤ _ := add_le_add (add_le_add (terminal_abs_tail plan Y K hK hOsc B z hB hz) hOver) le_rfl

end
end QueryPlan
end AdaptiveExposure
end WeakTotalColoring

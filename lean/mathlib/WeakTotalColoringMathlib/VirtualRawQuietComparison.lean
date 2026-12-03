import WeakTotalColoringMathlib.VirtualRawAuxiliaryLaw

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)
  (c : Fin (D+1)) (root : Fin n)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "P" => FiniteProbability.toReal (FiniteProbability.independentTrials trial)

/-- Conditioning on the exposed neighboring records and averaging
costs only their first and second moments. The resulting comparison
already uses the actual raw proposal law. -/
theorem rawQuiet_auxiliaryApproval_error
    (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (large : 16 ≤ D) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4)
    (mean : (P).expectation (fun raw => ((colorCarriers old bits c root raw).card:ℝ)) ≤ 4)
    (secondMoment : (P).expectation (fun raw => ((colorCarriers old bits c root raw).card:ℝ)^2) ≤ 20) :
    |(proposalLaw bits nonempty timePositive).mass (neighborColorQuiet old bits root c)-
      (P).expectation (auxiliaryGivenRawQuiet old bits c root)| ≤
      80*E/D+2024/(D:ℝ)+32/(M:ℝ) := by
  let rawLaw := FiniteProbability.independentTrials trial
  let observed := neighborColorTime (M := M) old bits c root
  let quiet := neighborColorQuiet (M := M) old bits root c
  let auxiliary := auxiliaryGivenRawQuiet (M := M) old bits c root
  let post (outer : (w : Fin n) → RawDraw G bits M w) :=
    (FiniteProbability.independentTrials (afterColorObservation old bits nonempty timePositive c root outer)).toReal
  let before (outer : (w : Fin n) → RawDraw G bits M w) := (post outer).mass quiet
  let after (outer : (w : Fin n) → RawDraw G bits M w) := (post outer).expectation auxiliary
  let L (outer : (w : Fin n) → RawDraw G bits M w) := ((colorCarriers old bits c root outer).card:ℝ)
  have positive (w : Fin n) (z : RawDraw G bits M w) :
      0 < (trial w).mass (observationFiber (observed w) (observed w z)) := by
    let outer (u : Fin n) : RawDraw G bits M u := if h : u = w then h.symm ▸ z else (⟨0,nonempty u⟩,⟨0,timePositive⟩)
    have eq : outer w = z := by simp [outer]
    simpa only [colorObservation,eq] using colorObservation_positive old bits nonempty timePositive c root outer w
  have quietEq : rawLaw.toReal.expectation before = rawLaw.toReal.mass quiet := by
    exact expectation_toReal_observed_trials trial observed positive
      (fun _ raw => @ite ℝ (quiet raw) (Classical.propDecidable _) 1 0)
  have auxiliaryEq : rawLaw.toReal.expectation after = rawLaw.toReal.expectation auxiliary :=
    expectation_toReal_observed_trials trial observed positive (fun _ raw => auxiliary raw)
  have size : (16:ℝ) ≤ D := by exact_mod_cast large
  have d : 0 < (D:ℝ) := by linarith only [size]
  let ρ := 4/(D:ℝ)
  have ρ0 : 0 ≤ ρ := by unfold ρ; positivity
  have small : 2*ρ ≤ 1/2 := by
    unfold ρ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ d).mpr
    linarith only [size]
  have trialBound (w : Fin n) : 1/((crossingHeads G bits w).length:ℝ) ≤ ρ :=
    (reciprocal_palette_bounds d slack (balance.crossing w)).2.1
  let leftCoeff := 68/(D:ℝ)
  let rightCoeff := 166/(D:ℝ)+20*E/D+8/(M:ℝ)
  let error (a : (w : Fin n) → RawDraw G bits M w) := leftCoeff*(L a)^2+rightCoeff*L a
  have balanced (o : (w : Fin n) → RawDraw G bits M w) : |before o-after o| ≤ error o := by
    have localBound := observedQuiet_approximation old bits nonempty timePositive c root o ρ0 small trialBound regular
      balance (by omega) e0 slack
    rw [posterior_auxiliaryQuiet_eq old bits c root o nonempty timePositive] at localBound
    change |before o-after o| ≤ _ at localBound
    refine localBound.trans_eq ?_
    dsimp only [error,leftCoeff,rightCoeff,L,ρ]
    field_simp [d.ne']
    ring
  have errorBound : rawLaw.toReal.expectation error ≤ 80*E/D+2024/(D:ℝ)+32/(M:ℝ) := by
    unfold error
    rw [RealFiniteProbability.expectation_add,RealFiniteProbability.expectation_mul,RealFiniteProbability.expectation_mul]
    have left0 : 0 ≤ leftCoeff := by unfold leftCoeff; positivity
    have right0 : 0 ≤ rightCoeff := by unfold rightCoeff; positivity
    have first : leftCoeff*rawLaw.toReal.expectation (fun o => (L o)^2) ≤ leftCoeff*20 :=
      mul_le_mul_of_nonneg_left secondMoment left0
    have second : rightCoeff*rawLaw.toReal.expectation L ≤ rightCoeff*4 :=
      mul_le_mul_of_nonneg_left mean right0
    exact (add_le_add first second).trans_eq (by unfold leftCoeff rightCoeff; ring)
  have above : rawLaw.toReal.expectation before ≤ rawLaw.toReal.expectation (fun o => after o+error o) :=
    rawLaw.toReal.expectation_mono_of_almostSure (fun row _ _ => by linarith only [(abs_le.mp (balanced row.1)).2])
  have below : rawLaw.toReal.expectation after ≤ rawLaw.toReal.expectation (fun o => before o+error o) :=
    rawLaw.toReal.expectation_mono_of_almostSure (fun row _ _ => by linarith only [(abs_le.mp (balanced row.1)).1])
  rw [RealFiniteProbability.expectation_add] at above below
  rw [proposalLaw_mass_eq_toReal]
  change |rawLaw.toReal.mass quiet-rawLaw.toReal.expectation auxiliary| ≤ _
  rw [← quietEq,← auxiliaryEq]
  exact (abs_le.mpr ⟨by linarith only [below],by linarith only [above]⟩).trans errorBound

end
end WeakTotalColoring.VirtualColoring

import WeakTotalColoringMathlib.VirtualColorRequests
import WeakTotalColoringMathlib.MarkedRequestComparison

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M) (c : Fin (D+1))

local notation "trial" => rowTrials bits nonempty timePositive

def colorMarkRate (w : Fin n) : ℝ :=
  (if ColorCut.Eligible old bits w c then 1 else 0) / ((crossingHeads G bits w).length : ℝ)

theorem colorTime_some_mass (w : Fin n) (t : Fin M) :
    (trial w).toReal.mass (fun draw => colorTime old bits c w draw = some t) =
      colorMarkRate old bits c w * (1 / (M:ℝ)) := by
  let chosen (i : Fin (crossingHeads G bits w).length) := drawnColor old bits w (i,t) = c
  have split : (fun draw : RawDraw G bits M w => colorTime old bits c w draw = some t) =
      fun draw => chosen draw.1 ∧ draw.2 = t := by
    funext draw
    apply propext
    rw [colorTime_eq_some_iff]
    exact and_congr (by rw [drawnColor_eq_of_index old bits draw (draw.1,t) rfl]) Iff.rfl
  have unique (i j) (hi : chosen i) (hj : chosen j) : i = j :=
    drawnIndex_eq_of_color old bits (i,t) (j,t) (hi.trans hj.symm)
  rw [split,rowTrials,real_mass_product_and (uniformFin _ (nonempty w)) (uniformFin _ timePositive)
    chosen (fun u => u = t),uniformFin_mass_unique _ _ _ unique,
    uniformFin_mass_unique _ _ _ (fun _ _ h k => h.trans k.symm)]
  simp only [chosen,← eligible_iff_exists_draw old bits c w t, exists_eq,if_true,colorMarkRate]

theorem colorTime_mark_mass (w : Fin n) :
    (trial w).toReal.mass (fun draw => (colorTime old bits c w draw).isSome = true) = colorMarkRate old bits c w := by
  let fixed : Fin M := ⟨0,timePositive⟩
  let chosen (i : Fin (crossingHeads G bits w).length) := drawnColor old bits w (i,fixed) = c
  have split : (fun draw : RawDraw G bits M w => (colorTime old bits c w draw).isSome = true) =
      fun draw => chosen draw.1 ∧ True := by
    funext draw
    have color := drawnColor_eq_of_index old bits draw (draw.1,fixed) rfl
    dsimp only [chosen]
    rw [← color]
    by_cases h : drawnColor old bits w draw = c <;> simp [colorTime,h]
  have unique (i j) (hi : chosen i) (hj : chosen j) : i = j :=
    drawnIndex_eq_of_color old bits (i,fixed) (j,fixed) (hi.trans hj.symm)
  rw [split,rowTrials,real_mass_product_and (uniformFin _ (nonempty w)) (uniformFin _ timePositive)
    chosen (fun _ => True),real_mass_true,mul_one,uniformFin_mass_unique _ _ _ unique]
  have present : ColorCut.Eligible old bits w c ↔ ∃ i, chosen i :=
    eligible_iff_exists_draw old bits c w fixed
  by_cases eligible : ColorCut.Eligible old bits w c
  · rw [if_pos (present.mp eligible),colorMarkRate,if_pos eligible]
  · rw [if_neg (fun h => eligible (present.mpr h)),colorMarkRate,if_neg eligible]

theorem colorMarkRate_le (w : Fin n) :
    colorMarkRate old bits c w ≤ 1 / ((crossingHeads G bits w).length : ℝ) := by
  unfold colorMarkRate
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> norm_num

variable (root : Fin n) (outer : (w : Fin n) → RawDraw G bits M w)

local notation "Carrier" => ColorCarrier old bits c root outer

def colorObservation (w : Fin n) : RawDraw G bits M w → Bool :=
  observationFiber (neighborColorTime old bits c root w) (neighborColorTime old bits c root w (outer w))

theorem colorObservation_positive (w : Fin n) : 0 < (trial w).mass (colorObservation old bits c root outer w) := by
  let atom := fun raw : RawDraw G bits M w => raw = outer w
  have mass : (trial w).toReal.mass atom ≤ ((trial w).mass (colorObservation old bits c root outer w) : ℝ) := by
    rw [← mass_toReal]
    apply (trial w).toReal.mass_mono_of_event_imp
    intro raw h
    simp [atom] at h
    simp [h,colorObservation,observationFiber]
  have positiveAtom : 0 < (trial w).toReal.mass atom := by
    rw [rowTrial_pointMass bits nonempty timePositive (outer w)]
    have size : 0 < ((crossingHeads G bits w).length : ℝ) := by exact_mod_cast nonempty w
    have time : 0 < (M:ℝ) := by exact_mod_cast timePositive
    positivity
  exact_mod_cast positiveAtom.trans_le mass

def afterColorObservation (w : Fin n) : FiniteProbability (RawDraw G bits M w) :=
  (trial w).condition (colorObservation old bits c root outer w)
    (colorObservation_positive old bits nonempty timePositive c root outer w)

local notation "posterior" => afterColorObservation old bits nonempty timePositive c root outer

theorem afterColorObservation_almostSure (w : Fin n) :
    (posterior w).AlmostSure (fun draw =>
      neighborColorTime old bits c root w draw = neighborColorTime old bits c root w (outer w)) := by
  intro row hrow _
  change row ∈ (((trial w).support.filter fun r => colorObservation old bits c root outer w r.1).map
    (fun r => (r.1,((trial w).mass (colorObservation old bits c root outer w))⁻¹ * r.2))) at hrow
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hr).2

theorem afterColorObservation_mass_outside {w : Fin n} (outside : ¬ G.Adj root w)
    (event : RawDraw G bits M w → Prop) :
    (posterior w).toReal.mass event = (trial w).toReal.mass event := by
  have test : colorObservation old bits c root outer w = fun _ => true := by
    funext draw
    simp [colorObservation,observationFiber,neighborColorTime,outside]
  unfold afterColorObservation RealFiniteProbability.mass
  rw [expectation_toReal_condition]
  simp only [test,if_true,FiniteProbability.mass_const,Rat.cast_one,div_one]

theorem afterColorObservation_event_of_carrier (a : Carrier) :
    (posterior a.1).AlmostSure (fun draw => draw = outer a.1) := by
  refine (afterColorObservation_almostSure old bits nonempty timePositive c root outer a.1).mono ?_
  intro draw observed
  obtain ⟨edge,color⟩ := (mem_colorCarriers old bits c root outer a.1).mp a.2
  rw [neighborColorTime,neighborColorTime,if_pos edge,if_pos edge,
    (colorTime_eq_some_iff old bits c a.1 (outer a.1) (outer a.1).2).mpr ⟨color,rfl⟩] at observed
  obtain ⟨same,time⟩ := (colorTime_eq_some_iff old bits c a.1 draw (outer a.1).2).mp observed
  exact Prod.ext (drawnIndex_eq_of_color old bits _ _ (same.trans color.symm)) time

theorem colorObservation_eq_avoids {w : Fin n} (near : G.Adj root w)
    (unmarked : w ∉ colorCarriers old bits c root outer) :
    colorObservation old bits c root outer w = fun draw => decide (drawnColor old bits w draw ≠ c) := by
  have notColor : drawnColor old bits w (outer w) ≠ c :=
    fun color => unmarked ((mem_colorCarriers old bits c root outer w).mpr ⟨near,color⟩)
  funext draw
  apply Bool.eq_iff_iff.mpr
  simp [colorObservation,observationFiber,neighborColorTime,near,(colorTime_eq_none_iff old bits c w (outer w)).mpr notColor,
    colorTime_eq_none_iff]

theorem afterColorObservation_unmarked_mass {w : Fin n} (near : G.Adj root w)
    (unmarked : w ∉ colorCarriers old bits c root outer)
    (event : RawDraw G bits M w → Prop) (noncolor : ∀ draw, event draw → drawnColor old bits w draw ≠ c) :
    (posterior w).toReal.mass event = (trial w).toReal.mass event / (1-colorMarkRate old bits c w) := by
  have test := colorObservation_eq_avoids old bits c root outer near unmarked
  have avoid : ((trial w).mass (colorObservation old bits c root outer w) : ℝ) = 1-colorMarkRate old bits c w := by
    rw [← mass_toReal,test]
    have layout : (fun draw : RawDraw G bits M w => decide (drawnColor old bits w draw ≠ c) = true) =
        fun draw => ¬ (colorTime old bits c w draw).isSome = true := by
      funext draw
      by_cases h : drawnColor old bits w draw = c <;> simp [colorTime,h]
    rw [layout,real_mass_compl,colorTime_mark_mass]
  unfold afterColorObservation RealFiniteProbability.mass
  rw [expectation_toReal_condition,avoid]
  congr 1
  apply congrArg (trial w).toReal.expectation
  funext draw
  rw [test]
  by_cases h : event draw <;> simp [h,noncolor draw]

/-- The full row profile retains the marked time and records one
yes/no test for each of the exposed carriers' heads. -/
def colorRequestProfile (w : Fin n) (draw : RawDraw G bits M w) : Option (Fin M) × (Carrier → Bool) :=
  (colorTime old bits c w draw,fun a => decide (carrierHeadRequest old bits c root outer a w draw))

def observedRequestLaw (w : Fin n) : RealFiniteProbability (Option (Fin M) × (Carrier → Bool)) :=
  (posterior w).toReal.map (colorRequestProfile old bits c root outer w)

theorem observedRequestLaw_exclusive (w : Fin n) :
    (observedRequestLaw old bits nonempty timePositive c root outer w).AlmostSure (fun z =>
      (∀ i j, z.2 i = true → z.2 j = true → i = j) ∧
        ∀ i, z.1.isSome = true → z.2 i = false) := by
  apply (posterior w).toReal.almostSure_map
  intro row _ _
  refine ⟨fun a b ha hb => carrierHeadRequest_unique old bits c root outer a b w row.1
    (of_decide_eq_true ha) (of_decide_eq_true hb), fun a h => ?_⟩
  have color : drawnColor old bits w row.1 = c := by
    by_contra absent
    simp [colorRequestProfile,colorTime,absent] at h
  exact decide_eq_false (fun hit => carrierHeadRequest_not_color old bits c root outer a w row.1 hit color)

end
end WeakTotalColoring.VirtualColoring

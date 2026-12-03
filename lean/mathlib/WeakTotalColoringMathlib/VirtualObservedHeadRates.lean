import WeakTotalColoringMathlib.VirtualObservedColorLaw

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)
  (c : Fin (D+1)) (root : Fin n) (outer : (w : Fin n) → RawDraw G bits M w)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "posterior" => afterColorObservation old bits nonempty timePositive c root outer
local notation "Carrier" => ColorCarrier old bits c root outer
local notation "carriers" => colorCarriers old bits c root outer
local notation "profile" => observedRequestLaw old bits nonempty timePositive c root outer

def headRequestSites (a : Carrier) : Finset (Fin n) :=
  (crossingHeads G bits (drawnHead bits a.1 (outer a.1))).toFinset

theorem headRequestSites_card (a : Carrier) :
    (headRequestSites old bits c root outer a).card = (crossingHeads G bits (drawnHead bits a.1 (outer a.1))).length :=
  List.toFinset_card_of_nodup (crossingHeads_nodup bits _)

theorem headRequestSites_card_le (a : Carrier) (degrees : ∀ w, G.degree w ≤ D) :
    (headRequestSites old bits c root outer a).card ≤ D := by
  rw [headRequestSites_card]
  exact List.filter_sublist.length_le.trans (degrees _)

theorem carrierHeadRequest_mem_sites (a : Carrier) (w : Fin n) (draw : RawDraw G bits M w)
    (hit : carrierHeadRequest old bits c root outer a w draw) : w ∈ headRequestSites old bits c root outer a := by
  apply List.mem_toFinset.mpr
  apply mem_crossingHeads_swap bits
  exact hit.2.1 ▸ drawnHead_mem bits w draw

def gridHeadRate (a : Carrier) (w : Fin n) : ℝ :=
  ((if w ∈ headRequestSites old bits c root outer a then 1 else 0)/((crossingHeads G bits w).length:ℝ)) *
    ((earlierCount a.1 w (outer a.1).2 : ℝ)/(M:ℝ))

def unconditionedHeadRate (a : Carrier) (w : Fin n) : ℝ :=
  (trial w).toReal.mass (carrierHeadRequest old bits c root outer a w)

def conditionedHeadRate (a : Carrier) (w : Fin n) : ℝ :=
  (posterior w).toReal.mass (carrierHeadRequest old bits c root outer a w)

theorem unconditionedHeadRate_eq (a : Carrier) (w : Fin n) :
    unconditionedHeadRate old bits nonempty timePositive c root outer a w =
      if w = a.1 then 0 else gridHeadRate old bits c root outer a w := by
  by_cases equal : w = a.1
  · have no : carrierHeadRequest old bits c root outer a w = fun _ => False := by
      funext draw
      exact propext ⟨fun h => h.1 equal,False.elim⟩
    rw [unconditionedHeadRate,no,real_mass_false,if_pos equal]
  · let index (i : Fin (crossingHeads G bits w).length) :=
      (crossingHeads G bits w).get i = drawnHead bits a.1 (outer a.1)
    let time (u : Fin M) := u.val < earlierCount a.1 w (outer a.1).2
    have e : carrierHeadRequest old bits c root outer a w = fun draw => index draw.1 ∧ time draw.2 := by
      funext draw
      apply propext
      simp [carrierHeadRequest,equal,index,drawnHead,time,earlierDraw_iff_time_bound,earlierCount]
    have unique (i j) (hi : index i) (hj : index j) : i = j :=
      (crossingHeads_nodup bits w).get_inj_iff.mp (hi.trans hj.symm)
    have someIndex : (∃ i, index i) ↔ w ∈ headRequestSites old bits c root outer a := by
      rw [headRequestSites,List.mem_toFinset]
      exact ⟨fun h => mem_crossingHeads_swap bits (List.mem_iff_get.mpr h),
        fun h => List.mem_iff_get.mp (mem_crossingHeads_swap bits h)⟩
    rw [unconditionedHeadRate,e,if_neg equal,rowTrials,real_mass_product_and,uniformFin_mass_unique _ _ _ unique,
      uniformFin_mass_initial _ timePositive _ (earlierCount_le (x := a.1) (w := w) (outer a.1).2),gridHeadRate]
    by_cases member : w ∈ headRequestSites old bits c root outer a
    · rw [if_pos (someIndex.mpr member),if_pos member]
    · rw [if_neg (fun h => member (someIndex.mp h)),if_neg member]

theorem gridHeadRate_nonneg (a : Carrier) (w : Fin n) :
    0 ≤ gridHeadRate (M := M) old bits c root outer a w := by
  unfold gridHeadRate
  split <;> positivity

include timePositive in
theorem gridHeadRate_le (a : Carrier) (w : Fin n) :
    gridHeadRate (M := M) old bits c root outer a w ≤ 1/((crossingHeads G bits w).length:ℝ) := by
  have Mpos : 0 < (M:ℝ) := by exact_mod_cast timePositive
  have timeLe : ((earlierCount a.1 w (outer a.1).2 : ℝ)/(M:ℝ)) ≤ 1 :=
    (div_le_one Mpos).mpr (by exact_mod_cast earlierCount_le (x := a.1) (w := w) (outer a.1).2)
  unfold gridHeadRate
  split
  · exact mul_le_of_le_one_right (by positivity) timeLe
  · simp

theorem unconditionedHeadRate_le (a : Carrier) (w : Fin n) :
    unconditionedHeadRate old bits nonempty timePositive c root outer a w ≤
      1/((crossingHeads G bits w).length:ℝ) := by
  rw [unconditionedHeadRate_eq]
  split
  · positivity
  · exact gridHeadRate_le old bits timePositive c root outer a w

theorem conditionedHeadRate_eq_profile (a : Carrier) (w : Fin n) :
    conditionedHeadRate old bits nonempty timePositive c root outer a w = requestProbability (profile w) a := by
  unfold conditionedHeadRate requestProbability observedRequestLaw
  rw [RealFiniteProbability.mass_map]
  exact (posterior w).toReal.mass_congr_event (fun draw => by simp only [colorRequestProfile,decide_eq_true_eq])

theorem conditionedHeadRate_eq_zero_of_carrier (a : Carrier) (w : Fin n) (marked : w ∈ carriers) :
    conditionedHeadRate old bits nonempty timePositive c root outer a w = 0 := by
  let b : Carrier := ⟨w,marked⟩
  unfold conditionedHeadRate
  rw [← real_mass_false (posterior w)]
  apply le_antisymm _ ((posterior w).toReal.mass_mono_of_event_imp (fun _ => False.elim))
  apply RealFiniteProbability.mass_mono_of_almostSure
  rw [almostSure_toReal]
  refine (afterColorObservation_event_of_carrier old bits nonempty timePositive c root outer b).mono ?_
  intro draw fixed hit
  exact carrierHeadRequest_not_color old bits c root outer a w draw hit
    (fixed.symm ▸ ((mem_colorCarriers old bits c root outer w).mp marked).2)

theorem conditionedHeadRate_zero_outside (a : Carrier) (w : Fin n)
    (outside : w ∉ headRequestSites old bits c root outer a) :
    conditionedHeadRate old bits nonempty timePositive c root outer a w = 0 := by
  unfold conditionedHeadRate
  rw [(posterior w).toReal.mass_congr_event (b := fun _ => False)
    (fun draw => ⟨fun hit => outside (carrierHeadRequest_mem_sites old bits c root outer a w draw hit),False.elim⟩)]
  exact real_mass_false _

theorem profile_mark_mass_le (w : Fin n) (unmarked : w ∉ carriers) :
    (profile w).mass (fun z => z.1.isSome = true) ≤ colorMarkRate old bits c w := by
  unfold observedRequestLaw
  rw [RealFiniteProbability.mass_map]
  change (posterior w).toReal.mass (fun z => (colorTime old bits c w z).isSome = true) ≤ _
  rw [← colorTime_mark_mass old bits nonempty timePositive c w]
  by_cases near : G.Adj root w
  · apply le_trans _ ((trial w).toReal.mass_nonneg (fun z => (colorTime old bits c w z).isSome = true))
    rw [← real_mass_false (trial w)]
    have zero : (posterior w).toReal.mass (fun z => (colorTime old bits c w z).isSome = true) ≤
        (posterior w).toReal.mass (fun _ => False) := by
      apply RealFiniteProbability.mass_mono_of_almostSure
      rw [almostSure_toReal]
      refine (afterColorObservation_almostSure old bits nonempty timePositive c root outer w).mono ?_
      intro draw observed hit
      have notColor : drawnColor old bits w (outer w) ≠ c :=
        fun color => unmarked ((mem_colorCarriers old bits c root outer w).mpr ⟨near,color⟩)
      have record : colorTime old bits c w draw = none := by
        simpa only [neighborColorTime,if_pos near,(colorTime_eq_none_iff old bits c w (outer w)).mpr notColor] using observed
      change (colorTime old bits c w draw).isSome = true at hit
      simp [record] at hit
    simpa only [real_mass_false] using zero
  · rw [afterColorObservation_mass_outside old bits nonempty timePositive c root outer near]

variable {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
  (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)

include ρ0 small marginal

theorem conditionedHeadRate_le_two (a : Carrier) (w : Fin n) :
    conditionedHeadRate old bits nonempty timePositive c root outer a w ≤ 2*ρ := by
  by_cases marked : w ∈ carriers
  · rw [conditionedHeadRate_eq_zero_of_carrier old bits nonempty timePositive c root outer a w marked]
    positivity
  · by_cases near : G.Adj root w
    · rw [conditionedHeadRate,afterColorObservation_unmarked_mass old bits nonempty timePositive c root outer near marked _
        (fun draw hit => carrierHeadRequest_not_color old bits c root outer a w draw hit)]
      have den : 1/2 ≤ 1-colorMarkRate old bits c w := by
        linarith only [small,(colorMarkRate_le old bits c w).trans (marginal w)]
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) den)).mpr
      exact ((unconditionedHeadRate_le old bits nonempty timePositive c root outer a w).trans (marginal w)).trans
        (by nlinarith only [mul_nonneg ρ0 (sub_nonneg.mpr den)])
    · rw [conditionedHeadRate,afterColorObservation_mass_outside old bits nonempty timePositive c root outer near]
      exact ((unconditionedHeadRate_le old bits nonempty timePositive c root outer a w).trans (marginal w)).trans
        (by linarith only [ρ0])

end
end WeakTotalColoring.VirtualColoring

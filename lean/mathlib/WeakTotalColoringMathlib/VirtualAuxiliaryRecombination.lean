import WeakTotalColoringMathlib.VirtualProfileComparison

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (c : Fin (D+1)) (root : Fin n)

/-- The virtual color field with fresh independent head approvals, using
the exponential rate associated with the proposal's grid time. -/
def auxiliaryGivenRawQuiet (raw : (w : Fin n) → RawDraw G bits M w) : ℝ :=
  (finiteTrials (fun w => VirtualAuxiliary.approvalLaw (raw w).2)).mass (fun approved =>
    VirtualAuxiliary.noRetainedNeighbor G (fun _ => True)
      (fun w => drawnColor old bits w (raw w) = c) (fun w => approved w = true)
      (fun v w => earlierDraw bits (raw v) (raw w)) root)

variable (outer : (w : Fin n) → RawDraw G bits M w)

local notation "Carrier" => ColorCarrier old bits c root outer
local notation "carriers" => colorCarriers old bits c root outer

theorem auxiliaryGivenRawQuiet_eq_profile (raw : (w : Fin n) → RawDraw G bits M w)
    (observed : ∀ w, neighborColorTime old bits c root w (raw w) = neighborColorTime old bits c root w (outer w)) :
    auxiliaryGivenRawQuiet old bits c root raw =
      (finiteTrials (fun a : Carrier => VirtualAuxiliary.approvalLaw (outer a.1).2)).mass
        (fun approved => profileQuiet old bits c root outer (fun w => colorTime old bits c w (raw w))
          (fun a => approved a = true)) := by
  let coin (w : Fin n) := VirtualAuxiliary.approvalLaw (raw w).2
  let test (approved : Carrier → Bool) :=
    profileQuiet old bits c root outer (fun w => colorTime old bits c w (raw w)) (fun a => approved a = true)
  have asProfile : auxiliaryGivenRawQuiet old bits c root raw =
      (finiteTrials coin).mass (fun approved => test (fun a => approved a.1)) := by
    unfold auxiliaryGivenRawQuiet
    apply mass_congr_event
    intro approved
    constructor
    · intro quiet a passed
      by_contra! none
      obtain ⟨edge,before⟩ := (mem_colorCarriers old bits c root outer a.1).mp a.2
      have fixed := carrier_has_fixed_draw old bits c root outer raw observed a
      apply quiet a.1 edge
      have chosen : drawnColor old bits a.1 (raw a.1) = c := by rwa [fixed]
      refine ⟨trivial,chosen,passed,?_⟩
      intro w near other
      apply none w
      apply (colorRecordBlocks_iff old bits c root outer a w (raw w)).mpr
      have early : earlierDraw bits (raw w) (outer a.1) := by
        rw [← fixed]
        exact other.2.2
      exact ⟨near,other.2.1,early⟩
    · intro quiet w edge kept
      let a : Carrier := ⟨w,carrier_of_observed_draw old bits c root outer raw observed w edge kept.2.1⟩
      have fixed := carrier_has_fixed_draw old bits c root outer raw observed a
      obtain ⟨z,block⟩ := quiet a kept.2.2.1
      obtain ⟨near,same,early⟩ := (colorRecordBlocks_iff old bits c root outer a z (raw z)).mp block
      have earlier : earlierDraw bits (raw z) (raw w) := by
        change earlierDraw bits (raw z) (raw a.1)
        rwa [fixed]
      exact kept.2.2.2 z near ⟨trivial,same,earlier⟩
  rw [asProfile,mass_finiteTrials_restrict (carriers) coin test]
  have h (a : Carrier) : coin a.1 = VirtualAuxiliary.approvalLaw (outer a.1).2 := by
    unfold coin
    rw [carrier_has_fixed_draw old bits c root outer raw observed a]
  simp_rw [h]
  rfl

variable (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)

local notation "posterior" => afterColorObservation old bits nonempty timePositive c root outer
local notation "records" => observedColorRecordLaw old bits nonempty timePositive c root outer

theorem posterior_auxiliaryQuiet_eq :
    (independentPair (finiteTrials records)
      (finiteTrials (fun a : Carrier => VirtualAuxiliary.approvalLaw (outer a.1).2))).mass
        (fun z => profileQuiet old bits c root outer z.1 (fun a => z.2 a = true)) =
      (FiniteProbability.independentTrials posterior).toReal.expectation (auxiliaryGivenRawQuiet old bits c root) := by
  let coins := finiteTrials (fun a : Carrier => VirtualAuxiliary.approvalLaw (outer a.1).2)
  let evaluate (record : Fin n → Option (Fin M)) := coins.mass
    (fun approval => profileQuiet old bits c root outer record (fun a => approval a = true))
  have finiteToProduct : (finiteTrials records).expectation evaluate =
      (RealFiniteProbability.independentTrials records).expectation evaluate := by
    rw [expectation_eq_sum_points,expectation_eq_sum_points]
    exact Finset.sum_congr rfl (fun r _ => congrArg (evaluate r * ·)
      (mass_finiteTrials_eq_independentTrials records (fun rr => rr = r)))
  rw [mass_independentPair_bind]
  change (finiteTrials records).expectation evaluate = _
  rw [finiteToProduct]
  unfold observedColorRecordLaw observedRequestLaw
  rw [RealFiniteProbability.expectation_independentTrials_map
      (fun w => (posterior w).toReal.map (colorRequestProfile old bits c root outer w)) (fun _ => Prod.fst) evaluate,
    RealFiniteProbability.expectation_independentTrials_map (fun w => (posterior w).toReal)
      (colorRequestProfile old bits c root outer),← expectation_toReal_independentTrials]
  apply (FiniteProbability.independentTrials posterior).toReal.expectation_congr_of_almostSure
  have observed : (FiniteProbability.independentTrials posterior).toReal.AlmostSure (fun raw =>
      ∀ w, neighborColorTime old bits c root w (raw w) = neighborColorTime old bits c root w (outer w)) :=
    (almostSure_toReal _ _).mpr (almostSure_independentTrials posterior _
      (afterColorObservation_almostSure old bits nonempty timePositive c root outer))
  exact observed.mono (fun raw seen => (auxiliaryGivenRawQuiet_eq_profile old bits c root outer raw seen).symm)

end
end WeakTotalColoring.VirtualColoring

import WeakTotalColoringMathlib.VirtualProfileApprovalLaw

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)
  (c : Fin (D+1)) (root : Fin n) (outer : (w : Fin n) → RawDraw G bits M w)

local notation "Carrier" => ColorCarrier old bits c root outer
local notation "carriers" => colorCarriers old bits c root outer
local notation "posterior" => afterColorObservation old bits nonempty timePositive c root outer
local notation "profile" => observedRequestLaw old bits nonempty timePositive c root outer
local notation "headRate" => conditionedHeadRate old bits nonempty timePositive c root outer

variable {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
  (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)

include ρ0 small marginal

theorem observedProfiles_independence_error (degrees : ∀ w, G.degree w ≤ D)
    (event : (Fin n → Option (Fin M) × (Carrier → Bool)) → Prop) :
    |(RealFiniteProbability.independentTrials profile).mass event-
      (RealFiniteProbability.independentTrials (fun w => independentMarkedRequests (profile w))).mass event| ≤
      4*(D:ℝ)*((carriers).card:ℝ)*(((carriers).card:ℝ)+1)*ρ^2 := by
  let L := ((carriers).card:ℝ)
  let head (w : Fin n) := ∑ a : Carrier, requestProbability (profile w) a
  let mark (w : Fin n) := (profile w).mass (fun z => z.1.isSome = true)
  let siteErr (w : Fin n) := (2*mark w+head w)*head w
  have comparison := independentTrials_mass_abs_sub_le profile (fun w => independentMarkedRequests (profile w))
    siteErr (fun w e => markedRequest_approximation (profile w)
      (observedRequestLaw_exclusive old bits nonempty timePositive c root outer w) e) event
  have head0 (w : Fin n) : 0 ≤ head w := Finset.sum_nonneg (fun _ _ => (profile w).mass_nonneg _)
  have headUpper (w : Fin n) : head w ≤ (2*ρ)*L := by
    calc
      _ ≤ ∑ _ : Carrier, 2*ρ := Finset.sum_le_sum (fun a _ => by
        rw [← conditionedHeadRate_eq_profile old bits nonempty timePositive c root outer a w]
        exact conditionedHeadRate_le_two old bits nonempty timePositive c root outer ρ0 small marginal a w)
      _ = _ := by dsimp only [L]; simp [mul_comm]
  have singleTotal (a : Carrier) : (∑ w, requestProbability (profile w) a) ≤ (D:ℝ)*(2*ρ) := by
    let sites := headRequestSites old bits c root outer a
    have reduce : (∑ w ∈ sites, requestProbability (profile w) a) = ∑ w, requestProbability (profile w) a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ outside
      rw [← conditionedHeadRate_eq_profile old bits nonempty timePositive c root outer a w,
        conditionedHeadRate_zero_outside old bits nonempty timePositive c root outer a w outside]
    rw [← reduce]
    calc
      _ ≤ ∑ _ ∈ sites, 2*ρ := Finset.sum_le_sum (fun w _ => by
        rw [← conditionedHeadRate_eq_profile old bits nonempty timePositive c root outer a w]
        exact conditionedHeadRate_le_two old bits nonempty timePositive c root outer ρ0 small marginal a w)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast headRequestSites_card_le old bits c root outer a degrees) (by positivity)
  have total : (∑ w, head w) ≤ (D:ℝ)*(2*ρ)*L := by
    unfold head
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Carrier, (D:ℝ)*(2*ρ) := Finset.sum_le_sum (fun a _ => singleTotal a)
      _ = _ := by dsimp only [L]; simp [mul_comm]
  have each (w : Fin n) : siteErr w ≤ (2*ρ+(2*ρ)*L)*head w := by
    by_cases marked : w ∈ carriers
    · have noHead : head w = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        rw [← conditionedHeadRate_eq_profile old bits nonempty timePositive c root outer a w,
          conditionedHeadRate_eq_zero_of_carrier old bits nonempty timePositive c root outer a w marked]
      simp [siteErr,noHead]
    · have hmark : mark w ≤ ρ :=
        (profile_mark_mass_le old bits nonempty timePositive c root outer w marked).trans
          ((colorMarkRate_le old bits c w).trans (marginal w))
      unfold siteErr
      apply mul_le_mul_of_nonneg_right _ (head0 w)
      linarith only [hmark,headUpper w]
  refine comparison.trans ?_
  calc
    _ ≤ ∑ w : Fin n, (2*ρ+(2*ρ)*L)*head w := Finset.sum_le_sum (fun w _ => each w)
    _ ≤ (2*ρ+(2*ρ)*L)*((D:ℝ)*(2*ρ)*L) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left total (by unfold L; positivity)
    _ = _ := by unfold L; ring

omit ρ0 small marginal in
theorem observedQuiet_mass_eq_profile :
    (FiniteProbability.independentTrials posterior).toReal.mass (neighborColorQuiet old bits root c) =
      (RealFiniteProbability.independentTrials profile).mass
        (fun z => profileQuiet old bits c root outer (fun w => (z w).1) (fun a => ∀ w, (z w).2 a = false)) := by
  let rawLaw := FiniteProbability.independentTrials posterior
  let event (z : Fin n → Option (Fin M) × (Carrier → Bool)) :=
    profileQuiet old bits c root outer (fun w => (z w).1) (fun a => ∀ w, (z w).2 a = false)
  have seen : rawLaw.toReal.AlmostSure (fun raw =>
      ∀ w, neighborColorTime old bits c root w (raw w) = neighborColorTime old bits c root w (outer w)) :=
    (almostSure_toReal _ _).mpr (almostSure_independentTrials posterior _
      (afterColorObservation_almostSure old bits nonempty timePositive c root outer))
  let extract := colorRequestProfile old bits c root outer
  have eq : rawLaw.toReal.mass (neighborColorQuiet old bits root c) = rawLaw.toReal.mass (fun raw => event (fun w => extract w (raw w))) := by
    unfold RealFiniteProbability.mass
    apply rawLaw.toReal.expectation_congr_of_almostSure
    refine seen.mono ?_
    intro raw valid
    have h := quiet_iff_color_profile old bits c root outer raw valid
    have identify : (fun a : Carrier => ∀ w, (extract w (raw w)).2 a = false) =
        fun a => ∀ w, ¬ carrierHeadRequest old bits c root outer a w (raw w) := by
      funext a
      simp only [extract,colorRequestProfile,decide_eq_false_iff_not]
    change (if neighborColorQuiet old bits root c raw then (1:ℝ) else 0) =
      if profileQuiet old bits c root outer (fun w => colorTime old bits c w (raw w))
        (fun a => ∀ w, (extract w (raw w)).2 a = false) then 1 else 0
    rw [identify]
    simp only [h]
  rw [eq]
  unfold rawLaw RealFiniteProbability.mass
  rw [expectation_toReal_independentTrials]
  exact (RealFiniteProbability.expectation_independentTrials_map (fun w => (posterior w).toReal) extract
    (fun z => @ite ℝ (event z) (Classical.propDecidable _) 1 0)).symm

/-- Compare the posterior virtual event with the same observed color
records and independent head approvals with exponential means. -/
theorem observedQuiet_approximation (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (large : 8 ≤ D) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4) :
    let L := ((carriers).card:ℝ)
    |(FiniteProbability.independentTrials posterior).toReal.mass (neighborColorQuiet old bits root c) -
      (independentPair (finiteTrials (observedColorRecordLaw old bits nonempty timePositive c root outer))
        (finiteTrials (fun a : Carrier => VirtualAuxiliary.approvalLaw (outer a.1).2))).mass
          (fun z => profileQuiet old bits c root outer z.1 (fun a => z.2 a = true))| ≤
      4*(D:ℝ)*L*(L+1)*ρ^2+L*(L*ρ+2*(D:ℝ)*ρ^2+ρ+(20*E/D+66/(D:ℝ)+8/(M:ℝ))) := by
  let L := ((carriers).card:ℝ)
  let ε := L*ρ+2*(D:ℝ)*ρ^2+ρ+(20*E/D+66/(D:ℝ)+8/(M:ℝ))
  let records := finiteTrials (observedColorRecordLaw old bits nonempty timePositive c root outer)
  let event (record : Fin n → Option (Fin M)) (approval : Carrier → Bool) :=
    profileQuiet old bits c root outer record (fun a => approval a = true)
  let trials := finiteTrials (realizedHeadApproval old bits nonempty timePositive c root outer)
  let expTrials := finiteTrials (fun a : Carrier => VirtualAuxiliary.approvalLaw (outer a.1).2)
  let middle := (independentPair records trials).mass (fun z => event z.1 z.2)
  let virtual := (FiniteProbability.independentTrials posterior).toReal.mass (neighborColorQuiet old bits root c)
  have first : |virtual-middle| ≤ 4*(D:ℝ)*L*(L+1)*ρ^2 := by
    let profileTest (z : Fin n → Option (Fin M) × (Carrier → Bool)) :=
      profileQuiet old bits c root outer (fun w => (z w).1) (fun a => ∀ w, (z w).2 a = false)
    have left := observedQuiet_mass_eq_profile old bits nonempty timePositive c root outer
    have middleEq : (RealFiniteProbability.independentTrials (fun w => independentMarkedRequests (profile w))).mass profileTest = middle := by
      have eq (z : Fin n → Option (Fin M) × (Carrier → Bool)) :
          profileTest z = event (fun w => (z w).1) (fun a => decide (∀ w, (z w).2 a = false)) := by
        unfold profileTest event
        apply congrArg (profileQuiet old bits c root outer (fun w => (z w).1))
        funext a
        exact propext (Iff.of_eq (decide_eq_true_eq).symm)
      exact (congrArg (RealFiniteProbability.independentTrials (fun w => independentMarkedRequests (profile w))).mass
        (funext eq)).trans (independentProfile_mass_as_approvals old bits nonempty timePositive c root outer event)
    dsimp only [virtual]
    rw [left,← middleEq]
    exact observedProfiles_independence_error old bits nonempty timePositive c root outer ρ0 small marginal
      (fun w => (regular w).le) profileTest
  have second : |middle-(independentPair records expTrials).mass (fun z => event z.1 z.2)| ≤ L*ε := by
    unfold middle
    rw [mass_independentPair_bind,mass_independentPair_bind]
    apply expectation_abs_sub_le
    intro row _ _
    have error := finiteTrials_mass_abs_sub_le
      (realizedHeadApproval old bits nonempty timePositive c root outer)
      (fun a : Carrier => VirtualAuxiliary.approvalLaw (outer a.1).2)
      (fun _ => ε) (fun a e => realizedHeadApproval_mass_error old bits nonempty timePositive c root outer a
        regular balance large e0 slack ρ0 small marginal e) (event row.1)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,L] using error
  exact (abs_sub_le virtual middle _).trans (add_le_add first second)

end
end WeakTotalColoring.VirtualColoring

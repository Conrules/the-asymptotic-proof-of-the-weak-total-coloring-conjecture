import WeakTotalColoringMathlib.StarTrialRates
import WeakTotalColoringMathlib.WeightedStarCandidates

namespace WeakTotalColoring.WeightedStars

universe u v

noncomputable section
open scoped Classical
open StarTrialLayout StarCandidateSlots StarRoleTrials MainOperationExperiment FiniteProbability

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
    {n r : ℕ} (family : WeightedStars old missing n)

def targetSlot (x : V) : family.Slots := Sum.inl (.target x)

def sharedSlot (x : V) : family.Slots := Sum.inl (.shared x)

abbrev roleSite (x : V) : Fin (size G.vertices.length) := role G.vertices.length (G.vertexIndex x)

abbrev markSite (x : V) : Fin (size G.vertices.length) := mark G.vertices.length (G.vertexIndex x)

theorem public_incident_iff (s : OperationSlot V) (i : Fin n) :
    i ∈ family.host.incident (Sum.inl s) ↔ s ∈ publicSlots (family.operations i) := by
  rw [MultiHypergraph.incident, List.mem_filter]
  change i ∈ List.finRange n ∧ family.host.contains i (Sum.inl s) = true ↔ _
  rw [WeightedStars.host, host_contains_iff, public_mem_slotSet]
  simp

def targetRole (i : Fin n) (x : V) : Bool :=
  decide (∃ j, (family.operations i).leaf j = x ∧ ((family.operations i).next j).isSome = true)

theorem targetRole_eq_next (i : Fin n) (j : Fin (family.operations i).size) :
    family.targetRole i ((family.operations i).leaf j) = ((family.operations i).next j).isSome := by
  cases h : ((family.operations i).next j).isSome
  · apply of_not_not
    intro he
    have ht : family.targetRole i ((family.operations i).leaf j) = true := by
      cases hc : family.targetRole i ((family.operations i).leaf j)
      · exact (he hc).elim
      · rfl
    obtain ⟨k, hk, hNext⟩ := of_decide_eq_true ht
    have hEq := (family.operations i).leaf_injective hk
    rw [hEq, h] at hNext
    contradiction
  · exact decide_eq_true ⟨j, rfl, h⟩

def targetRow (x : V) (b : Bool) : List (Fin n) :=
  (family.host.incident (family.targetSlot x)).filter (fun i => family.targetRole i x == b)

theorem targetRow_perm (x : V) (b : Bool) :
    (family.host.incident (family.targetSlot x)).Perm (family.targetRow x b ++ family.targetRow x (!b)) := by
  let row := family.host.incident (family.targetSlot x)
  let pred (i : Fin n) := family.targetRole i x == b
  have hNeg : (fun i => !pred i) = (fun i => family.targetRole i x == !b) := by
    funext i
    unfold pred
    cases b <;> cases family.targetRole i x <;> rfl
  have h := (List.filter_append_perm pred row).symm
  rw [hNeg] at h
  exact h

theorem target_permission_role (x : V) {i : Fin n} (hi : i ∈ family.host.incident (family.targetSlot x))
    {bits : Bits G.vertices.length}
    (permitted : PermissionMask.event (mainMask G.vertexIndex (family.operations i)) bits = true) :
    bits (roleSite (G := G) x) = family.targetRole i x := by
  obtain ⟨j, hj, ht⟩ := (target_mem_publicSlots _ _).mp ((family.public_incident_iff _ _).mp hi)
  have hP := ((main_permitted_iff G.vertexIndex (family.operations i) bits).mp permitted).2.2.1 j
  rw [requiredLeafRole, if_pos ht, ← family.targetRole_eq_next, hj] at hP
  exact hP

theorem shared_permission_role_mark (x : V) {i : Fin n} (hi : i ∈ family.host.incident (family.sharedSlot x))
    {bits : Bits G.vertices.length}
    (permitted : PermissionMask.event (mainMask G.vertexIndex (family.operations i)) bits = true) :
    bits (roleSite (G := G) x) = true ∧ bits (markSite (G := G) x) = false := by
  have h := (main_permitted_iff G.vertexIndex (family.operations i) bits).mp permitted
  rcases (shared_mem_publicSlots _ _).mp ((family.public_incident_iff _ _).mp hi) with hCenter | ⟨j, hj, hAux⟩
  · rw [← hCenter.2]
    exact ⟨h.2.1 hCenter.1, h.1⟩
  · have hRole := h.2.2.1 j
    have hMark := h.2.2.2.1 j hAux
    rw [requiredLeafRole, if_neg hAux, hj] at hRole
    rw [hj] at hMark
    exact ⟨hRole, hMark⟩

variable (trials : StarRoleTrials V) (theta : Rat) (hTheta : 0 ≤ theta)
    (hProposal : ∀ i, theta * family.weight i ≤ 1)

private theorem parameterEvent_eq_true {a : ℕ} (parameters : Finset (Fin a)) (fixed : Fin a → Bool)
    (outcome : Outcomes (Fin a → Bool) n) :
    parameterEvent parameters fixed outcome = true ↔ ∀ j ∈ parameters, outcome.1.1 j = fixed j := by
  unfold parameterEvent DyadicLayers.agreesOn
  simp only [decide_eq_true_eq]

theorem target_parameter_iff (x : V) (fixed : Bits G.vertices.length) (outcome : Outcomes (Bits G.vertices.length) n) :
    parameterEvent (family.slotParameters (family.targetSlot x)) fixed outcome = true ↔
      outcome.1.1 (roleSite (G := G) x) = fixed (roleSite (G := G) x) := by
  rw [parameterEvent_eq_true]
  simp [slotParameters, targetSlot]

theorem shared_parameter_iff (x : V) (fixed : Bits G.vertices.length) (outcome : Outcomes (Bits G.vertices.length) n) :
    parameterEvent (family.slotParameters (family.sharedSlot x)) fixed outcome = true ↔
      outcome.1.1 (roleSite (G := G) x) = fixed (roleSite (G := G) x) ∧
      outcome.1.1 (markSite (G := G) x) = fixed (markSite (G := G) x) := by
  rw [parameterEvent_eq_true]
  simp [slotParameters, sharedSlot]

theorem retained_permission {i : Fin n} {outcome : Outcomes (Bits G.vertices.length) n}
    (hr : (family.experiment (trials.ambient G) theta hTheta hProposal).retained i outcome = true) :
    PermissionMask.event (mainMask G.vertexIndex (family.operations i)) outcome.1.1 = true := by
  rw [MainOperationExperiment.retained, Bool.and_eq_true, MainOperationExperiment.attempt, Bool.and_eq_true] at hr
  exact hr.1.1

theorem target_parameter_mass {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < (family.experiment (trials.ambient G) theta hTheta hProposal).denominator i)
    (x : V) (fixed : Bits G.vertices.length) :
    ((family.experiment (trials.ambient G) theta hTheta hProposal).retentionLaw nonneg small).mass
      (parameterEvent (family.slotParameters (family.targetSlot x)) fixed) =
      trials.roleRate x (fixed (roleSite (G := G) x)) := by
  let E := family.experiment (trials.ambient G) theta hTheta hProposal
  let event (bits : Bits G.vertices.length) := PermissionMask.test (some (fixed (roleSite (G := G) x)))
    (bits (roleSite (G := G) x))
  have hEq : parameterEvent (family.slotParameters (family.targetSlot x)) fixed =
      (fun (ω : Outcomes (Bits G.vertices.length) n) => event ω.1.1) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    rw [family.target_parameter_iff]
    simp [event, PermissionMask.test]
  change (E.retentionLaw nonneg small).mass _ = _
  rw [hEq, E.retention_mass_ambient nonneg small event]
  change (independentTrials (trials.ambient G)).mass event = _
  unfold event
  rw [mass_coordinate, trials.ambient_role_mass]

theorem shared_parameter_mass {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < (family.experiment (trials.ambient G) theta hTheta hProposal).denominator i)
    (x : V) (fixed : Bits G.vertices.length) :
    ((family.experiment (trials.ambient G) theta hTheta hProposal).retentionLaw nonneg small).mass
      (parameterEvent (family.slotParameters (family.sharedSlot x)) fixed) =
      trials.roleRate x (fixed (roleSite (G := G) x)) *
        (if fixed (markSite (G := G) x) then markProbability else 1 - markProbability) := by
  let E := family.experiment (trials.ambient G) theta hTheta hProposal
  let event (bits : Bits G.vertices.length) :=
    PermissionMask.test (some (fixed (roleSite (G := G) x))) (bits (roleSite (G := G) x)) &&
      PermissionMask.test (some (fixed (markSite (G := G) x))) (bits (markSite (G := G) x))
  have hEq : parameterEvent (family.slotParameters (family.sharedSlot x)) fixed =
      (fun (ω : Outcomes (Bits G.vertices.length) n) => event ω.1.1) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    rw [family.shared_parameter_iff]
    simp [event, PermissionMask.test]
  change (E.retentionLaw nonneg small).mass _ = _
  rw [hEq, E.retention_mass_ambient nonneg small event]
  change (independentTrials (trials.ambient G)).mass event = _
  unfold event
  rw [mass_two_coordinates (trials.ambient G) (role_ne_mark _ _), trials.ambient_role_mass, trials.ambient_mark_mass]

theorem target_mean_eq (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    {scale D : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < (family.experiment (trials.ambient G) theta hTheta hProposal).denominator i)
    (hD : 0 < D) (x : V)
    (hWeights : ∀ b, ((family.targetRow x b).map family.weight).sum = trials.roleRate x b * D)
    (fixed : SamplingBits (size G.vertices.length) n) :
    (family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent).conditionalCountMean
      (trials.ambient G) nonneg small (D : ℝ) (Sum.inl (family.targetSlot x)) fixed = (scale : ℝ) := by
  let E := family.experiment (trials.ambient G) theta hTheta hProposal
  let data := family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent
  let bits := (decodeBits fixed).1.1
  let b := bits (roleSite (G := G) x)
  let active := family.targetRow x b
  let inactive := family.targetRow x (!b)
  have hMass := family.target_parameter_mass trials theta hTheta hProposal nonneg small x bits
  have hPositive : 0 < (E.retentionLaw nonneg small).mass
      (parameterEvent (data.slotParameters (family.targetSlot x)) bits) := by
    change 0 < (E.retentionLaw nonneg small).mass (parameterEvent (family.slotParameters (family.targetSlot x)) bits)
    rw [hMass]
    exact (by norm_num : (0 : Rat) < 8 / 1000).trans_le (trials.roleRate_lower x b)
  have hPartition := family.targetRow_perm x b
  refine data.revealed_target_mean (trials.ambient G) rfl nonneg small hD (family.targetSlot x) fixed active inactive
    hPartition hPositive ?_ ?_ ?_
  · intro i hi ω hr
    obtain ⟨hI, hRole⟩ := List.mem_filter.mp hi
    change (family.targetRole i x == b) = true at hRole
    exact (family.target_parameter_iff x bits ω).mpr
      ((family.target_permission_role x hI (family.retained_permission trials theta hTheta hProposal hr)).trans
        (beq_iff_eq.mp hRole))
  · intro i hi ω hm
    obtain ⟨hI, hRole⟩ := List.mem_filter.mp hi
    change (family.targetRole i x == !b) = true at hRole
    by_contra hRet
    have hr : E.retained i ω = true := by
      cases he : E.retained i ω
      · exact (hRet he).elim
      · rfl
    have hExpected := (family.target_parameter_iff x bits ω).mp hm
    have hActual := family.target_permission_role x hI (family.retained_permission trials theta hTheta hProposal hr)
    have hFalse : b = !b := hExpected.symm.trans (hActual.trans (beq_iff_eq.mp hRole))
    have hImpossible (v : Bool) : v ≠ !v := by cases v <;> decide
    exact (hImpossible b hFalse).elim
  · change ((family.targetRow x b).map family.weight).sum =
      (E.retentionLaw nonneg small).mass (parameterEvent (family.slotParameters (family.targetSlot x)) bits) * D
    rw [hMass]
    exact hWeights b

/-- The shared row's exact mean for every role and mark realization.
Its degree vanishes when the shared slot is absent. -/
theorem shared_mean_eq (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < (family.experiment (trials.ambient G) theta hTheta hProposal).denominator i)
    (D : ℝ) (x : V) (fixed : SamplingBits (size G.vertices.length) n) :
    let bits := (decodeBits fixed).1.1
    (family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent).conditionalCountMean
      (trials.ambient G) nonneg small D (Sum.inl (family.sharedSlot x)) fixed =
      if bits (roleSite (G := G) x) = true ∧ bits (markSite (G := G) x) = false then
        (scale : ℝ) * (((family.host.incident (family.sharedSlot x)).map family.weight).sum : ℝ) /
          (((trials.roleProbability x * (1 - markProbability) : Rat)) : ℝ) / D
      else 0 := by
  let E := family.experiment (trials.ambient G) theta hTheta hProposal
  let data := family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent
  let bits := (decodeBits fixed).1.1
  let present := bits (roleSite (G := G) x) = true ∧ bits (markSite (G := G) x) = false
  have hMass := family.shared_parameter_mass trials theta hTheta hProposal nonneg small x bits
  have hPositive : 0 < (E.retentionLaw nonneg small).mass
      (parameterEvent (data.slotParameters (family.sharedSlot x)) bits) := by
    change 0 < (E.retentionLaw nonneg small).mass (parameterEvent (family.slotParameters (family.sharedSlot x)) bits)
    rw [hMass]
    apply mul_pos ((by norm_num : (0 : Rat) < 8 / 1000).trans_le (trials.roleRate_lower _ _))
    split <;> norm_num [markProbability]
  dsimp only
  by_cases hp : present
  · rw [if_pos hp]
    have h := data.revealed_shared_mean_when_present (trials.ambient G) rfl nonneg small D
      (family.sharedSlot x) fixed hPositive
    have hRequired (i : Fin n) (hi : i ∈ family.host.incident (family.sharedSlot x))
        (ω : Outcomes (Bits G.vertices.length) n) (hr : E.retained i ω = true) :
        parameterEvent (family.slotParameters (family.sharedSlot x)) bits ω = true := by
      have hBits := family.shared_permission_role_mark x hi (family.retained_permission trials theta hTheta hProposal hr)
      exact (family.shared_parameter_iff x bits ω).mpr ⟨hBits.1.trans hp.1.symm, hBits.2.trans hp.2.symm⟩
    have hEq := h hRequired
    change data.conditionalCountMean _ nonneg small D _ fixed = _ at hEq
    change data.conditionalCountMean _ nonneg small D _ fixed = _
    rw [hEq]
    have hMassPresent : (E.retentionLaw nonneg small).mass
        (parameterEvent (family.slotParameters (family.sharedSlot x)) bits) =
          trials.roleProbability x * (1 - markProbability) := by
      rw [hMass, hp.1, hp.2]
      rfl
    have hMassData : (E.retentionLaw nonneg small).mass
        (parameterEvent (data.slotParameters (family.sharedSlot x)) (decodeBits fixed).1.1) =
          trials.roleProbability x * (1 - markProbability) := hMassPresent
    rw [hMassData]
    rfl
  · rw [if_neg hp]
    apply data.revealed_shared_mean_when_absent (trials.ambient G) rfl nonneg small D
      (family.sharedSlot x) fixed hPositive
    intro i hi ω hm
    by_contra hRet
    have hr : E.retained i ω = true := by
      cases he : E.retained i ω
      · exact (hRet he).elim
      · rfl
    have hBits := family.shared_permission_role_mark x hi (family.retained_permission trials theta hTheta hProposal hr)
    obtain ⟨hRole, hMark⟩ := (family.shared_parameter_iff x bits ω).mp hm
    exact hp ⟨hRole.symm.trans hBits.1, hMark.symm.trans hBits.2⟩

theorem shared_mean_le (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    {scale D : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < (family.experiment (trials.ambient G) theta hTheta hProposal).denominator i)
    (hD : 0 < D) (x : V)
    (hOccupation : ((family.host.incident (family.sharedSlot x)).map family.weight).sum ≤
      (trials.roleProbability x - (8 : Rat) / 1000) * D)
    (fixed : SamplingBits (size G.vertices.length) n) :
    (family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent).conditionalCountMean
      (trials.ambient G) nonneg small (D : ℝ) (Sum.inl (family.sharedSlot x)) fixed ≤
      ((1 : ℝ) - (8 / 1000) / 2) * (scale : ℝ) := by
  rw [family.shared_mean_eq trials theta hTheta hProposal reserves absent nonneg small]
  have hs : 0 ≤ (scale : ℝ) := Rat.cast_nonneg.mpr nonneg
  have hDReal : 0 < (D : ℝ) := Rat.cast_pos.mpr hD
  have hRate : 0 < trials.roleProbability x * (1 - markProbability) := by
    apply mul_pos ((by norm_num : (0 : Rat) < 8 / 1000).trans_le (trials.role_lower x))
    norm_num [markProbability]
  have hRateReal : 0 < ((trials.roleProbability x * (1 - markProbability) : Rat) : ℝ) := Rat.cast_pos.mpr hRate
  split
  · apply (div_le_iff₀ hDReal).mpr
    apply (div_le_iff₀ hRateReal).mpr
    have hu : trials.roleProbability x - (8 : Rat) / 1000 ≤
        (1 - (8 / 1000) / 2) * (trials.roleProbability x * (1 - markProbability)) := by
      unfold markProbability
      linarith only [trials.role_upper x]
    have h₁ := hOccupation.trans (mul_le_mul_of_nonneg_right hu hD.le)
    have h₂ := mul_le_mul_of_nonneg_left h₁ nonneg
    have hReal : (↑(scale * ((family.host.incident (family.sharedSlot x)).map family.weight).sum) : ℝ) ≤
        ↑(scale * (((1 - (8 / 1000) / 2) * (trials.roleProbability x * (1 - markProbability))) * D)) :=
      Rat.cast_le.mpr h₂
    push_cast at hReal ⊢
    linarith only [hReal]
  · exact mul_nonneg (by norm_num) hs

theorem reserveRow_card (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) (t : Fin r) :
    ((family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent).reserveRow t).card =
      reserves.count t := by
  let data := family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent
  let embed : Fin (reserves.count t) ↪ reserves.options.Choice :=
    ⟨fun i => ⟨t, i⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hEq : data.reserveRow t = Finset.univ.map embed := by
    ext o
    obtain ⟨x, i⟩ := o
    simp only [CandidateHostData.reserveRow, Finset.mem_filter]
    change (⟨x, i⟩ : reserves.options.Choice) ∈ Finset.univ ∧ x = t ↔ _
    constructor
    · rintro ⟨_, rfl⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro ho
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ho
      exact ⟨Finset.mem_univ _, (congrArg Sigma.fst hj).symm⟩
  change (data.reserveRow t).card = _
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem reserve_mean_ge (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < (family.experiment (trials.ambient G) theta hTheta hProposal).denominator i)
    (D : ℝ) (hD : 0 < D) (t : Fin r) (hCount : D / 20000 ≤ (reserves.count t : ℝ))
    (fixed : SamplingBits (size G.vertices.length) n) :
    (8 : ℝ) / 10000000000000000 ≤
      (family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent).conditionalCountMean
        (trials.ambient G) nonneg small D (Sum.inr t) fixed := by
  let data := family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent
  apply data.paper_reserve_mean_ge (trials.ambient G) rfl nonneg small t D hD fixed
  · rw [family.reserveRow_card trials theta hTheta hProposal reserves absent]
    exact hCount
  · intro o _
    have h := trials.reserve_legality_mass_ge reserves absent o
    norm_num at h ⊢
    exact h

end
end WeakTotalColoring.WeightedStars

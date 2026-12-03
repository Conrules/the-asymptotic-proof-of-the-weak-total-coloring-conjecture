import WeakTotalColoringMathlib.StarCandidateCalibration
import WeakTotalColoringMathlib.StarReserveOccurrences

namespace WeakTotalColoring.WeightedStars

universe u v

noncomputable section
open scoped Classical
open StarTrialLayout StarCandidateSlots CandidateGeometry StarRoleTrials MainOperationExperiment

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
    {n r : ℕ} (family : WeightedStars old missing n)

def paperData (trials : StarRoleTrials V) (hWeight : ∀ i, family.weight i ≤ 2)
    (reserves : ReserveGeometry old missing r) (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) :
    CandidateHostData (family.paperExperiment trials hWeight) family.Slots (Fin r) reserves.options.Choice :=
  family.candidateData (trials.ambient G) paperTheta paperTheta_nonneg (family.paper_proposal_le_one hWeight) reserves absent

theorem mem_targetSlots (s : family.Slots) : s ∈ family.targetSlots ↔ ∃ x, s = family.targetSlot x := by
  simp [targetSlots, targetSlot, Finset.mem_image, List.mem_toFinset, G.mem_vertices, eq_comm]

theorem mem_sharedSlots (s : family.Slots) : s ∈ family.sharedSlots ↔ ∃ x, s = family.sharedSlot x := by
  simp [sharedSlots, sharedSlot, Finset.mem_image, List.mem_toFinset, G.mem_vertices, eq_comm]

variable (trials : StarRoleTrials V) (hWeight : ∀ i, family.weight i ≤ 2)
    (reserves : ReserveGeometry old missing r) (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)

theorem paperParameterCount_le (row : family.Slots ⊕ Fin r) :
    ((family.paperData trials hWeight reserves absent).tests.parameters row).card ≤ 2 := by
  cases row with
  | inr t =>
    change (∅ : Finset (Fin (size G.vertices.length + (n + n)))).card ≤ 2
    simp
  | inl s =>
    change ((family.slotParameters s).image (ambientIndex (size G.vertices.length) n)).card ≤ 2
    apply Finset.card_image_le.trans
    cases s with
    | inr p => simp [slotParameters]
    | inl p =>
      cases p with
      | target x => simp [slotParameters]
      | shared x =>
        exact (Finset.card_insert_le _ _).trans (by simp)

/-- All matrix bounds of Lemma 11.1 for the actual §11 candidate host.
The missing-color eligibility condition is the one imposed on reserve centers. -/
def occurrenceCaps (D D₂ : ℕ) (mu : ℝ) (hD : 1 ≤ D) (hMu : 0 ≤ mu) (hRatio : (D₂ : ℝ) ≤ mu * D)
    (hDegree : ∀ x, G.degree x ≤ D) (hCodegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (target_inj : Function.Injective reserves.target)
    (smallMissing : ∀ o : reserves.options.Choice,
      (ReserveTargetTests.missingRow (G := G) missing (reserves.center o.1 o.2)
        (missing (reserves.target o.1))).length ≤ 80000) :
    CandidateOccurrenceCaps (family.paperData trials hWeight reserves absent).tests D rowColumnCap 2 (entryCap mu D) := by
  let data := family.paperData trials hWeight reserves absent
  let m := G.vertices.length
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  change CandidateOccurrenceCaps data.tests D rowColumnCap 2 (entryCap mu D)
  refine data.paperOccurrenceCaps (D : ℝ) mu D₂ hDR hMu hRatio family.hostUniform
    (fun i => family.mainRead_le i) ?_ (fun o _ => (reserves.legalityMask_testsUsed G.vertexIndex o absent).le)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact family.competitors_le (trials.ambient G) paperTheta paperTheta_nonneg (family.paper_proposal_le_one hWeight)
  · intro s hs
    change s ∈ family.targetSlots ∪ family.sharedSlots at hs
    rcases Finset.mem_union.mp hs with ht | hw
    · obtain ⟨x, rfl⟩ := (family.mem_targetSlots s).mp ht
      exact_mod_cast family.public_row_le D hDegree (.target x)
    · obtain ⟨x, rfl⟩ := (family.mem_sharedSlots s).mp hw
      exact_mod_cast family.public_row_le D hDegree (.shared x)
  · intro t _
    have hCard := family.reserveRow_card trials paperTheta paperTheta_nonneg (family.paper_proposal_le_one hWeight) reserves absent t
    change (data.reserveRow t).card = reserves.count t at hCard
    rw [hCard]
    exact_mod_cast (reserves.count_le_degree t).trans (hDegree _)
  · intro j
    exact_mod_cast family.permissionItems_le D hD hDegree j
  · intro j
    have h := reserves.optionsReading_card_le G.vertexIndex absent 80000 smallMissing target_inj D hD hDegree j
    change ((reserves.optionsReading G.vertexIndex absent j).card : ℝ) ≤ _
    exact_mod_cast h
  · intro s hs j hj
    change s ∈ family.targetSlots ∪ family.sharedSlots at hs
    rcases Finset.mem_union.mp hs with ht | hw
    · obtain ⟨x, rfl⟩ := (family.mem_targetSlots s).mp ht
      exact_mod_cast family.public_permission_overlap_le D₂ hCodegree (.target x) j hj
    · obtain ⟨x, rfl⟩ := (family.mem_sharedSlots s).mp hw
      exact_mod_cast family.public_permission_overlap_le D₂ hCodegree (.shared x) j hj
  · intro t _ j
    have hEq : (data.reserveRow t).filter (fun o => j ∈ PermissionMask.reads (data.legality o)) =
        (reserves.optionsReading G.vertexIndex absent j).filter (fun o => o.1 = t) := by
      ext o
      simp only [CandidateHostData.reserveRow, ReserveGeometry.optionsReading, Finset.mem_filter]
      change (_ ∧ o.1 = t) ∧ _ ↔ (_ ∧ _) ∧ o.1 = t
      exact and_right_comm
    rw [hEq]
    exact_mod_cast reserves.row_reading_le G.vertexIndex absent t j
  · intro j
    exact_mod_cast family.parameterRow_count_le trials paperTheta paperTheta_nonneg
      (family.paper_proposal_le_one hWeight) reserves absent j

/-- A realization of the concrete §11 candidate input, with the actual
retained stars, labeled public slots and legal reserve rows. -/
structure CandidateOutcome (D D₂ : ℕ) (error : ℝ) where
  bits : SamplingBits (size G.vertices.length) n
  uniform : (family.host.restrictItems (fun i => (family.paperExperiment trials hWeight).retainedOnBits i bits)).IsUniform 2001
  targetDegree : ∀ x,
    let H := family.host.restrictItems (fun i => (family.paperExperiment trials hWeight).retainedOnBits i bits)
    ((paperLambda : ℝ) - error) * D ≤ (H.degree (family.targetSlot x) : ℝ) ∧
      (H.degree (family.targetSlot x) : ℝ) ≤ ((paperLambda : ℝ) + error) * D
  otherDegree : ∀ s, s ∉ family.targetSlots →
    ((family.host.restrictItems (fun i => (family.paperExperiment trials hWeight).retainedOnBits i bits)).degree s : ℝ) ≤
      (paperLambda : ℝ) * D
  reserveCount : ∀ t, (4 : ℝ) / 10000000000000000 * D ≤
    ((family.paperData trials hWeight reserves absent).legalReserveCount t bits : ℝ)
  codegree : ∀ s t, s ≠ t →
    (family.host.restrictItems (fun i => (family.paperExperiment trials hWeight).retainedOnBits i bits)).codegree s t ≤
      max 1 (positionCap * (D₂ + 2))
  labelsUnique : ∀ i j, (family.paperExperiment trials hWeight).retainedOnBits i bits = true →
    (family.paperExperiment trials hWeight).retainedOnBits j bits = true →
    ∀ b, b ∈ (family.operations i).targetLabels → b ∈ (family.operations j).targetLabels → i = j

/-- §11 with an explicit error certificate. The weighted occupancy
identities refer to the stars entering the random selection. -/
theorem exists_candidate_outcome (D D₂ : ℕ) (mu error : ℝ) (hD : 1 ≤ D) (hMu : 0 ≤ mu)
    (hRatio : (D₂ : ℝ) ≤ mu * D) (hDegree : ∀ x, G.degree x ≤ D)
    (hCodegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (target_inj : Function.Injective reserves.target)
    (smallMissing : ∀ o : reserves.options.Choice,
      (ReserveTargetTests.missingRow (G := G) missing (reserves.center o.1 o.2)
        (missing (reserves.target o.1))).length ≤ 80000)
    (reserveCount : ∀ t, (D : ℝ) / 20000 ≤ (reserves.count t : ℝ))
    (labelWeight : ∀ b, (family.paperExperiment trials hWeight).labelWeight b ≤ 2)
    (targetWeight : ∀ x b, ((family.targetRow x b).map family.weight).sum = trials.roleRate x b * (D : Rat))
    (sharedWeight : ∀ x, ((family.host.incident (family.sharedSlot x)).map family.weight).sum ≤
      (trials.roleProbability x - (8 : Rat) / 1000) * (D : Rat))
    (hPrivate : 1 ≤ (paperLambda : ℝ) * D)
    (hSharedError : error ≤ ((8 : ℝ) / 1000 / 2) * (paperLambda : ℝ))
    (hReserveError : error ≤ (4 : ℝ) / 10000000000000000)
    (hBeta : 0 < entryCap mu D) (hBetaSmall : entryCap mu D ≤ 1 / 4)
    (hError : ∀ p : ℝ, 0 ≤ p → p ≤ 2 →
      let beta := entryCap mu D
      2 * Real.sqrt (rowColumnCap * beta *
        (200 * ((DyadicLayers.bandIndex beta : ℝ) + 1) + 1 + 5 * rowColumnCap * beta ^ 2 / beta +
          5 * p * beta ^ 2)) ≤ error) :
    Nonempty (family.CandidateOutcome trials hWeight reserves absent D D₂ error) := by
  let E := family.paperExperiment trials hWeight
  let data := family.paperData trials hWeight reserves absent
  let beta := entryCap mu D
  let hThetaProp := family.paper_proposal_le_one hWeight
  have hDReal : 0 < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  have hDRat : 0 < (D : Rat) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  have hSmall := family.paper_calibration trials hWeight labelWeight
  have hCaps := family.occurrenceCaps trials hWeight reserves absent D D₂ mu hD hMu hRatio hDegree hCodegree
    target_inj smallMissing
  have hTargetListed : family.targetSlots ⊆ data.testedSlots := Finset.subset_union_left
  have hSharedListed : family.sharedSlots ⊆ data.testedSlots := Finset.subset_union_right
  have hTargetMeans (s : family.Slots) (hs : s ∈ family.targetSlots) (bits : SamplingBits (size G.vertices.length) n) :
      data.conditionalCountMean (trials.ambient G) paperLambda_pos.le hSmall (D : ℝ) (.inl s) bits = (paperLambda : ℝ) := by
    obtain ⟨x, rfl⟩ := (family.mem_targetSlots s).mp hs
    change (family.candidateData (trials.ambient G) paperTheta paperTheta_nonneg hThetaProp reserves absent).conditionalCountMean
      (trials.ambient G) paperLambda_pos.le hSmall (D : ℝ) (.inl (family.targetSlot x)) bits = (paperLambda : ℝ)
    simpa only [Rat.cast_natCast] using family.target_mean_eq trials paperTheta paperTheta_nonneg hThetaProp
      reserves absent (D := (D : Rat)) paperLambda_pos.le hSmall hDRat x (targetWeight x) bits
  have hSharedMeans (s : family.Slots) (hs : s ∈ family.sharedSlots) (bits : SamplingBits (size G.vertices.length) n) :
      data.conditionalCountMean (trials.ambient G) paperLambda_pos.le hSmall (D : ℝ) (.inl s) bits ≤
        (paperLambda : ℝ) - error := by
    obtain ⟨x, rfl⟩ := (family.mem_sharedSlots s).mp hs
    have h := family.shared_mean_le trials paperTheta paperTheta_nonneg hThetaProp reserves absent
      (D := (D : Rat)) paperLambda_pos.le hSmall hDRat x (sharedWeight x) bits
    simp only [Rat.cast_natCast] at h
    apply h.trans
    linarith only [hSharedError]
  have hReserveMeans (t : Fin r) (_ : t ∈ data.reserveTargets) (bits : SamplingBits (size G.vertices.length) n) :
      (4 : ℝ) / 10000000000000000 + error ≤
        data.conditionalCountMean (trials.ambient G) paperLambda_pos.le hSmall (D : ℝ) (.inr t) bits := by
    have hm := family.reserve_mean_ge trials paperTheta paperTheta_nonneg hThetaProp reserves absent
      paperLambda_pos.le hSmall (D : ℝ) hDReal t (reserveCount t) bits
    refine le_trans ?_ hm
    linarith only [hReserveError]
  obtain ⟨bits, hUniform, hTarget, hOther, hReserve, hCodeg, hLabels⟩ :=
    data.exists_candidate_input_of_means (trials.ambient G) paperLambda_pos.le hSmall (D : ℝ)
      rowColumnCap 2 200 beta 1 error ((4 : ℝ) / 10000000000000000) hDReal
      (by norm_num [rowColumnCap]) (by norm_num) (by norm_num) hBeta hBetaSmall (by norm_num)
      paper_offset_certificate
      (by simpa only [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using paper_rate_certificate hBeta hBetaSmall) hCaps
      (fun row _ => hError _ (Nat.cast_nonneg _) (by exact_mod_cast family.paperParameterCount_le trials hWeight reserves absent row))
      family.targetSlots family.sharedSlots hTargetListed hSharedListed hTargetMeans hSharedMeans hReserveMeans
      family.different_from_public_is_private hPrivate 2001 (max 1 (positionCap * (D₂ + 2))) family.hostUniform
      (family.hostCodegree D₂ hCodegree)
  exact ⟨⟨bits, hUniform, fun x => hTarget (family.targetSlot x) ((family.mem_targetSlots _).mpr ⟨x, rfl⟩), hOther,
    fun t => hReserve t (Finset.mem_univ _), hCodeg, hLabels⟩⟩

/-- The explicit constants of Lemma 11.1. -/
theorem exists_paper_candidate_outcome (D D₂ : ℕ) (hD : 1 ≤ D) (large : paperMu⁻¹ ≤ (D : ℝ))
    (hRatio : (D₂ : ℝ) ≤ paperMu * D) (hDegree : ∀ x, G.degree x ≤ D)
    (hCodegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (target_inj : Function.Injective reserves.target)
    (smallMissing : ∀ o : reserves.options.Choice,
      (ReserveTargetTests.missingRow (G := G) missing (reserves.center o.1 o.2)
        (missing (reserves.target o.1))).length ≤ 80000)
    (reserveCount : ∀ t, (D : ℝ) / 20000 ≤ (reserves.count t : ℝ))
    (positionWeight : ∀ v x, family.positionWeight v x ≤ 2)
    (targetWeight : ∀ x b, ((family.targetRow x b).map family.weight).sum = trials.roleRate x b * (D : Rat))
    (sharedWeight : ∀ x, ((family.host.incident (family.sharedSlot x)).map family.weight).sum ≤
      (trials.roleProbability x - (8 : Rat) / 1000) * (D : Rat)) :
    Nonempty (family.CandidateOutcome trials hWeight reserves absent D D₂ paperError) := by
  have hDReal : 0 < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  have hMu : 0 < paperMu := decimalSmall_pos _
  have hMuLambda : paperMu ≤ (paperLambda : ℝ) := by
    rw [paperLambda_cast]
    apply decimalSmall_antitone
    calc
      (7000 : ℕ) ≤ (10 : ℕ) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by decide)
  have hPrivate : 1 ≤ (paperLambda : ℝ) * D := by
    have h := mul_le_mul_of_nonneg_left large hMu.le
    rw [mul_inv_cancel₀ hMu.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_right hMuLambda hDReal.le)
  refine family.exists_candidate_outcome trials hWeight reserves absent D D₂ paperMu paperError hD hMu.le
    hRatio hDegree hCodegree target_inj smallMissing reserveCount ?_ targetWeight sharedWeight
    hPrivate paperError_le_shared_margin paperError_le_reserve_margin (paperEntry_positive hDReal)
    (paperEntry_le_quarter hDReal large) ?_
  · exact family.labelWeight_le_of_positionWeight_le (trials.ambient G) paperTheta paperTheta_nonneg
      (family.paper_proposal_le_one hWeight) 2 (by norm_num) positionWeight
  · intro p hp hp₂
    exact dyadic_error_le_paperError hDReal large (by norm_num) le_rfl le_rfl hp hp₂

/-- The degree cutoff and codegree fraction for an arbitrary positive
candidate-degree tolerance. The private degree cap holds beyond this cutoff. -/
theorem exists_candidate_thresholds (error muMax : ℝ) (hError : 0 < error) (hMuMax : 0 < muMax) :
    ∃ (mu : ℝ) (D₀ : ℕ), 0 < mu ∧ mu ≤ muMax ∧ 1 ≤ D₀ ∧
      ∀ D : ℕ, D₀ ≤ D → 1 ≤ (paperLambda : ℝ) * D ∧
        let beta := entryCap mu D
        0 < beta ∧ beta ≤ 1 / 4 ∧
        ∀ p : ℝ, 0 ≤ p → p ≤ 2 →
          2 * Real.sqrt (rowColumnCap * beta *
            (200 * ((DyadicLayers.bandIndex beta : ℝ) + 1) + 1 + 5 * rowColumnCap * beta ^ 2 / beta +
              5 * p * beta ^ 2)) ≤ error := by
  obtain ⟨mu, N, hMu, hMuLe, hN, hBound⟩ := exists_concentration_scales error muMax hError hMuMax
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (max N ((paperLambda : ℝ)⁻¹))
  have hND : N ≤ (D₀ : ℝ) := (le_max_left _ _).trans hD₀
  refine ⟨mu, D₀, hMu, hMuLe, ?_, ?_⟩
  · have h : (1 : ℝ) ≤ (D₀ : ℝ) := hN.trans hND
    exact_mod_cast h
  · intro D hD
    have hDR : (D₀ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hLambda : 0 < (paperLambda : ℝ) := Rat.cast_pos.mpr paperLambda_pos
    have hInv : (paperLambda : ℝ)⁻¹ ≤ (D : ℝ) := ((le_max_right _ _).trans hD₀).trans hDR
    have hPrivate := mul_le_mul_of_nonneg_left hInv hLambda.le
    rw [mul_inv_cancel₀ hLambda.ne'] at hPrivate
    exact ⟨hPrivate, hBound D (hND.trans hDR)⟩

end
end WeakTotalColoring.WeightedStars

import WeakTotalColoringMathlib.ReservePool
import WeakTotalColoringMathlib.Section11Completion

namespace WeakTotalColoring.WeightedStars

universe u

noncomputable section
open scoped Classical BigOperators
open StarRoleTrials StarCandidateSlots CandidateGeometry MainOperationExperiment

private theorem palette_fraction_lower (D : ℕ) : (D : ℝ) / 10000 ≤ ((D / 10000 : ℕ) : ℝ) + 1 := by
  have h := Nat.mod_add_div D 10000
  have hm := Nat.mod_lt D (by decide : 0 < 10000)
  have hNat : D ≤ (D / 10000 + 1) * 10000 := by omega
  apply (div_le_iff₀ (by norm_num : 0 < (10000 : ℝ))).mpr
  exact_mod_cast hNat

/-- The main-operation, matching and reserve stages, fed by the
fractional star occupancies and the local missing-color counts.
The degree threshold is uniform over the finite regular graphs. -/
theorem eventually_totalColorable_of_weightedStars (muMax : ℝ) (hMuMax : 0 < muMax) :
    ∃ (mu : ℝ) (D₀ : ℕ), 0 < mu ∧ mu ≤ muMax ∧ 10 ^ 40 ≤ D₀ ∧
      ∀ (D : ℕ), D₀ ≤ D →
        ∀ {V : Type u} (G : Graph V) (regular : G.Regular D) (old : EdgeColoring G (Fin (D + 1)))
          (palette : Finset (Fin (D + 1))) (n : ℕ)
          (family : WeightedStars old (old.missingColor regular) n) (trials : StarRoleTrials V),
          (∀ x y, x ≠ y → (G.codegree x y : ℝ) ≤ mu * (D : ℝ)) →
          palette.card = D / 10000 →
          (∀ x,
            ((ReserveTargetTests.missingRow (G := G) (old.missingColor regular) x
              (old.missingColor regular x)).length : ℝ) + 2 ≤ (D : ℝ) / 40000) →
          (∀ x,
            (∑ v ∈ neighbors G x,
              (((ReserveTargetTests.missingRow (G := G) (old.missingColor regular) v
                (old.missingColor regular x)).length - 1 : ℕ) : ℝ)) ≤ (1001 / 1000) * (D : ℝ)) →
          (∀ v x, family.positionWeight v x ≤ 2) →
          (∀ x b, ((family.targetRow x b).map family.weight).sum = trials.roleRate x b * (D : Rat)) →
          (∀ x, ((family.host.incident (family.sharedSlot x)).map family.weight).sum ≤
            (trials.roleProbability x - (8 : Rat) / 1000) * (D : Rat)) →
          (∀ i (j : Fin (family.operations i).size),
            ¬ ((family.operations i).labelAt j).2 ∈ palette ↔ (family.operations i).isTarget j) →
          TotalColorable G (D + 2) := by
  obtain ⟨gamma, matchingMu, matchingD, gammaPos, _, matchingMuPos, matchingDLarge, hMatching⟩ :=
    exists_matching_scales_for_candidates.{u}
  let reserveMargin : ℝ := 4 / 10000000000000000
  let sharedMargin : ℝ := (8 / 1000 / 2) * (paperLambda : ℝ)
  let degreeMargin : ℝ := (gamma / 100) * (paperLambda : ℝ)
  let error := min degreeMargin (min sharedMargin reserveMargin)
  have hLambda : 0 < (paperLambda : ℝ) := Rat.cast_pos.mpr paperLambda_pos
  have he : 0 < error := lt_min (by dsimp [degreeMargin]; positivity)
    (lt_min (by dsimp [sharedMargin]; positivity) (by norm_num [reserveMargin]))
  obtain ⟨mu, concentrationD, hMu, hMuLe, concentrationDPos, hConcentration⟩ :=
    exists_candidate_thresholds error (min muMax matchingMu) he (lt_min hMuMax matchingMuPos)
  let D₀ := max matchingD concentrationD
  refine ⟨mu, D₀, hMu, hMuLe.trans (min_le_left _ _),
    matchingDLarge.trans (le_max_left _ _), ?_⟩
  intro D large V G regular old palette n family trials graphCodegree paletteSize sameMissing missingLoad
    positionWeight targetWeight sharedWeight paletteKind
  let missing := old.missingColor regular
  let D₂ := ⌊mu * (D : ℝ)⌋₊
  have hD : 1 ≤ D := concentrationDPos.trans ((le_max_right _ _).trans large)
  have hRatio : (D₂ : ℝ) ≤ mu * (D : ℝ) := Nat.floor_le (by positivity)
  have hCodegree (x y : V) (hxy : x ≠ y) : G.codegree x y ≤ D₂ :=
    Nat.le_floor (graphCodegree x y hxy)
  have hDegree (x : V) : G.degree x ≤ D := (regular x).le
  have hPresent (v : V) (c : Fin (D + 1)) (different : c ≠ missing v) : ¬old.IsMissing v c :=
    fun no => different (old.eq_missingColor_of_isMissing regular no)
  let hAbsent (x y : V) (a : G.Adj x y) := old.missingColor_isMissing regular x y a
  let reserves := old.reservePool missing palette 80000 hPresent
  let targetBijection := old.reservePool_target_bijective missing palette 80000 hPresent
  have hCount (t : Fin G.vertices.length) : (D : ℝ) / 20000 ≤ (reserves.count t : ℝ) := by
    have hp : (D : ℝ) / 10000 ≤ (palette.card : ℝ) + 1 := by rw [paletteSize]; exact palette_fraction_lower D
    exact old.reserveCenters_card_ge missing palette hPresent D hp (reserves.target t) (sameMissing _) (missingLoad _)
  have hSmall (o : reserves.options.Choice) :
      (ReserveTargetTests.missingRow (G := G) missing (reserves.center o.1 o.2)
        (missing (reserves.target o.1))).length ≤ 80000 :=
    old.reservePool_smallMissing missing palette 80000 hPresent o
  have hWeight := family.weight_le_of_positionWeight_le 2 positionWeight
  have hLabelWeight : ∀ b, (family.paperExperiment trials hWeight).labelWeight b ≤ 2 :=
    family.labelWeight_le_of_positionWeight_le (trials.ambient G) paperTheta paperTheta_nonneg
      (family.paper_proposal_le_one hWeight) 2 (by norm_num) positionWeight
  have hErrShared : error ≤ sharedMargin := (min_le_right _ _).trans (min_le_left _ _)
  have hErrReserve : error ≤ reserveMargin := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hPrivate, hBeta, hBetaSmall, hError⟩ := hConcentration D ((le_max_right _ _).trans large)
  obtain ⟨outcome⟩ := family.exists_candidate_outcome trials hWeight reserves hAbsent D D₂ mu error hD hMu.le
    hRatio hDegree hCodegree targetBijection.injective hSmall hCount hLabelWeight targetWeight sharedWeight hPrivate
    hErrShared hErrReserve hBeta hBetaSmall hError
  have hMatchingRatio : (D₂ : ℝ) ≤ matchingMu * (D : ℝ) :=
    hRatio.trans (mul_le_mul_of_nonneg_right (hMuLe.trans (min_le_right _ _)) (Nat.cast_nonneg _))
  have hMatchingD : matchingD ≤ D := (le_max_left _ _).trans large
  obtain ⟨chosen, isMatching, compatible, misses⟩ := hMatching outcome hMatchingD hDegree hCodegree hMatchingRatio
    (min_le_left _ _)
  exact outcome.totalColorable_of_matching chosen isMatching compatible (fun c => c ∉ palette) paletteKind
    (fun t i => not_not_intro (old.reservePool_color_in_palette missing palette 80000 hPresent t i))
    targetBijection.injective targetBijection.surjective hSmall hDegree (matchingDLarge.trans hMatchingD) misses

end
end WeakTotalColoring.WeightedStars

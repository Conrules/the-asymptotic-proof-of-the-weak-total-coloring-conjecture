import WeakTotalColoringMathlib.CandidateIndicators
import WeakTotalColoringMathlib.DyadicConditionalMean

namespace WeakTotalColoring

universe u v w z

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

namespace MainOperationExperiment

variable {a n : ℕ} {Label : Type u} (d : MainOperationExperiment n Label (Fin a → Bool))

private theorem agreesOn_eq_true {A : Type u} (parameters : Finset (Fin a))
    (fixed sampled : Fin a → A) :
    DyadicLayers.agreesOn parameters fixed sampled = true ↔ ∀ i ∈ parameters, sampled i = fixed i := by
  unfold DyadicLayers.agreesOn
  exact @decide_eq_true_iff (∀ i ∈ parameters, sampled i = fixed i) _

/-- Agreement on a slot's ambient parameters, stated on the original experiment. -/
def parameterEvent (parameters : Finset (Fin a)) (reference : Fin a → Bool) :
    Outcomes (Fin a → Bool) n → Bool := fun ω => DyadicLayers.agreesOn parameters reference ω.1.1

theorem retention_mass_ambient {scale : Rat} (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i)
    (event : (Fin a → Bool) → Bool) :
    (d.retentionLaw nonneg small).mass (fun ω => event ω.1.1) = d.ambient.mass event := by
  unfold retentionLaw attemptLaw
  rw [FiniteProbability.mass_product]
  simp only [FiniteProbability.mass_const, FiniteProbability.expectation_indicator]
  rw [FiniteProbability.mass_product]
  simp only [FiniteProbability.mass_const, FiniteProbability.expectation_indicator]

theorem parameterEvent_positive (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i)
    (parameters : Finset (Fin a)) (reference : Fin a → Bool) (floor : Rat) (hFloor : 0 < floor)
    (hOutcome : ∀ j ∈ parameters, ∀ b : Bool, floor ≤ (ambient j).mass (PermissionMask.test (some b))) :
    0 < (d.retentionLaw nonneg small).mass (parameterEvent (n := n) parameters reference) := by
  let mask : PermissionMask.Mask a := fun j => if j ∈ parameters then some (reference j) else none
  have hEq : DyadicLayers.agreesOn parameters reference = PermissionMask.event mask := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [PermissionMask.event_eq_true, agreesOn_eq_true]
    constructor
    · intro h j b hb
      by_cases hj : j ∈ parameters
      · simp only [mask, if_pos hj, Option.some.injEq] at hb
        exact (h j hj).trans hb
      · simp [mask, hj] at hb
    · intro h j hj
      exact h j (reference j) (by simp [mask, hj])
  have hLower (j : Fin a) (b : Bool) (hb : mask j = some b) :
      floor ≤ (ambient j).mass (PermissionMask.test (some b)) := by
    by_cases hj : j ∈ parameters
    · exact hOutcome j hj b
    · simp [mask, hj] at hb
  change 0 < (d.retentionLaw nonneg small).mass (fun ω => DyadicLayers.agreesOn parameters reference ω.1.1)
  rw [d.retention_mass_ambient nonneg small, hAmbient, hEq]
  exact (pow_pos hFloor _).trans_le (PermissionMask.mass_ge ambient mask floor hFloor.le hLower)

theorem agreesOn_ambientIndex (parameters : Finset (Fin a)) (fixed bits : SamplingBits a n) :
    DyadicLayers.agreesOn (parameters.image (ambientIndex a n)) fixed bits =
      parameterEvent parameters (decodeBits fixed).1.1 (decodeBits bits) := by
  apply decide_eq_decide.mpr
  constructor
  · intro h j hj
    exact h _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  · intro h k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact h j hj

/-- The conditional mean used by dyadic exposure agrees with the original calibrated law,
including positive-probability events fixing one or more ambient parameters. -/
theorem revealedMean_flatTrials (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i)
    (parameters : Finset (Fin a)) (fixed : SamplingBits a n)
    (hPositive : 0 < (d.retentionLaw nonneg small).mass (parameterEvent parameters (decodeBits fixed).1.1))
    (g : Outcomes (Fin a → Bool) n → ℝ) :
    DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) (parameters.image (ambientIndex a n))
      (g ∘ decodeBits) fixed =
      ((d.retentionLaw nonneg small).condition (parameterEvent parameters (decodeBits fixed).1.1) hPositive).toReal.expectation
        g := by
  let trials := d.flatTrials ambient nonneg small
  let P := independentTrials trials
  let Q := d.retentionLaw nonneg small
  let e : Outcomes (Fin a → Bool) n → Bool := parameterEvent parameters (decodeBits fixed).1.1
  have hEvent : DyadicLayers.agreesOn (parameters.image (ambientIndex a n)) fixed = e ∘ decodeBits :=
    funext (agreesOn_ambientIndex parameters fixed)
  have hMass : (P.mass (e ∘ decodeBits) : ℝ) = (Q.mass e : ℝ) := by
    rw [← expectation_toReal_indicator, ← expectation_toReal_indicator]
    exact d.expectation_flatTrials ambient hAmbient nonneg small (fun x => if e x then 1 else 0)
  have hMassRat : P.mass (e ∘ decodeBits) = Q.mass e := by exact_mod_cast hMass
  have hP : 0 < P.mass (DyadicLayers.agreesOn (parameters.image (ambientIndex a n)) fixed) := by
    rwa [hEvent, hMassRat]
  have hFun : (fun x : SamplingBits a n => if (e ∘ decodeBits) x then (g ∘ decodeBits) x else 0) =
      (fun x => if e x then g x else 0) ∘ decodeBits := rfl
  change DyadicLayers.revealedMean trials _ (g ∘ decodeBits) fixed = (Q.condition e hPositive).toReal.expectation g
  rw [← DyadicLayers.revealedMean_eq_condition trials _ fixed _ hP]
  rw [expectation_toReal_condition, expectation_toReal_condition]
  rw [hEvent, hMass, hFun, d.expectation_flatTrials ambient hAmbient nonneg small]

end MainOperationExperiment

namespace CandidateHostData

open MainOperationExperiment

variable {a n : ℕ} {Label : Type u} {d : MainOperationExperiment n Label (Fin a → Bool)}
    {S : Type v} {T : Type w} {O : Type z} (data : CandidateHostData d S T O)

theorem slot_statistic_eq (s : S) (D : ℝ) :
    data.tests.normalizedCount D (Sum.inl s) =
      (fun ω => ((d.retainedCount (data.host.incident s) ω : Rat) : ℝ) / D) ∘ decodeBits := by
  funext bits
  unfold CandidateTests.normalizedCount
  rw [data.count_slot, MultiHypergraph.restrict_degree]
  unfold retainedCount
  simp only [Function.comp_apply, Rat.cast_natCast, MultiHypergraph.incident, List.filter_filter,
    retainedOnBits, Bool.and_comm]

theorem revealed_slotMean_eq_conditional (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (s : S) (D : ℝ) (fixed : SamplingBits a n)
    (hPositive : 0 < (d.retentionLaw nonneg small).mass (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1)) :
    DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) (data.tests.parameters (Sum.inl s))
      (data.tests.normalizedCount D (Sum.inl s)) fixed =
      ((((d.retentionLaw nonneg small).condition (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1)
        hPositive).expectation (d.retainedCount (data.host.incident s))) : ℝ) / D := by
  rw [data.slot_statistic_eq]
  change DyadicLayers.revealedMean (d.flatTrials ambient nonneg small)
    ((data.slotParameters s).image (ambientIndex a n)) _ fixed = _
  rw [d.revealedMean_flatTrials ambient hAmbient nonneg small (data.slotParameters s) fixed hPositive]
  simp only [div_eq_inv_mul, RealFiniteProbability.expectation_mul, expectation_toReal]

private theorem condition_event_ae {Ω : Type u} (P : FiniteProbability Ω) (event : Ω → Bool)
    (h : 0 < P.mass event) : (P.condition event h).AlmostSure (fun x => event x = true) := by
  intro row hm _
  obtain ⟨original, hOriginal, rfl⟩ := List.mem_map.mp hm
  exact (List.mem_filter.mp hOriginal).2

/-- On the selected role, the other part of the target row contributes no retained
operation. Its conditional mean is computed using the exact calibrated marginals. -/
theorem revealed_target_mean (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale D : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (hD : 0 < D)
    (s : S) (fixed : SamplingBits a n) (active inactive : List (Fin n))
    (hSplit : (data.host.incident s).Perm (active ++ inactive))
    (hPositive : 0 < (d.retentionLaw nonneg small).mass (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1))
    (hRequired : ∀ i ∈ active, ∀ ω, d.retained i ω = true →
      parameterEvent (data.slotParameters s) (decodeBits fixed).1.1 ω = true)
    (hForbidden : ∀ i ∈ inactive, ∀ ω, parameterEvent (data.slotParameters s) (decodeBits fixed).1.1 ω = true →
      d.retained i ω = false)
    (hWeights : (active.map d.weight).sum =
      (d.retentionLaw nonneg small).mass (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1) * D) :
    DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) (data.tests.parameters (Sum.inl s))
      (data.tests.normalizedCount (D : ℝ) (Sum.inl s)) fixed = (scale : ℝ) := by
  let e : Outcomes (Fin a → Bool) n → Bool := parameterEvent (data.slotParameters s) (decodeBits fixed).1.1
  let Q := (d.retentionLaw nonneg small).condition e hPositive
  have hCounts : Q.AlmostSure (fun ω => d.retainedCount (data.host.incident s) ω = d.retainedCount active ω) := by
    refine (condition_event_ae _ e hPositive).mono fun ω hω => ?_
    unfold retainedCount
    have hNil : inactive.filter (fun i => d.retained i ω) = [] := List.filter_eq_nil_iff.mpr
      (fun i hi => by simp [hForbidden i hi ω hω])
    have hL := (hSplit.filter (fun i => d.retained i ω)).length_eq
    rw [List.filter_append, hNil, List.append_nil] at hL
    rw [hL]
  have hm : Q.expectation (d.retainedCount active) = scale * D :=
    d.conditional_target_mean nonneg small active e hPositive hRequired hWeights
  rw [data.revealed_slotMean_eq_conditional ambient hAmbient nonneg small s (D : ℝ) fixed hPositive]
  change (Q.expectation (d.retainedCount (data.host.incident s)) : ℝ) / (D : ℝ) = _
  rw [Q.expectation_congr_of_almostSure hCounts, hm, Rat.cast_mul]
  exact mul_div_cancel_right₀ _ (show (D : ℝ) ≠ 0 by exact_mod_cast hD.ne')

/-- The shared row mean is its weighted mass divided by the probability of being present
and by the degree normalization. -/
theorem revealed_shared_mean_when_present (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (D : ℝ)
    (s : S) (fixed : SamplingBits a n)
    (hPositive : 0 < (d.retentionLaw nonneg small).mass (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1))
    (hRequired : ∀ i ∈ data.host.incident s, ∀ ω, d.retained i ω = true →
      parameterEvent (data.slotParameters s) (decodeBits fixed).1.1 ω = true) :
    DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) (data.tests.parameters (Sum.inl s))
      (data.tests.normalizedCount D (Sum.inl s)) fixed =
      (scale : ℝ) * (((data.host.incident s).map d.weight).sum : ℝ) /
        ((d.retentionLaw nonneg small).mass (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1) : ℝ) / D := by
  rw [data.revealed_slotMean_eq_conditional ambient hAmbient nonneg small s D fixed hPositive,
    d.conditional_retainedCount nonneg small _ _ hPositive hRequired, Rat.cast_div, Rat.cast_mul]

theorem revealed_shared_mean_when_absent (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (D : ℝ)
    (s : S) (fixed : SamplingBits a n)
    (hPositive : 0 < (d.retentionLaw nonneg small).mass (parameterEvent (data.slotParameters s) (decodeBits fixed).1.1))
    (hForbidden : ∀ i ∈ data.host.incident s, ∀ ω,
      parameterEvent (data.slotParameters s) (decodeBits fixed).1.1 ω = true → d.retained i ω = false) :
    DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) (data.tests.parameters (Sum.inl s))
      (data.tests.normalizedCount D (Sum.inl s)) fixed = 0 := by
  let e : Outcomes (Fin a → Bool) n → Bool := parameterEvent (data.slotParameters s) (decodeBits fixed).1.1
  let Q := (d.retentionLaw nonneg small).condition e hPositive
  have hZero : Q.AlmostSure (fun ω => d.retainedCount (data.host.incident s) ω = 0) := by
    refine (condition_event_ae _ e hPositive).mono fun ω hω => ?_
    have hNil : (data.host.incident s).filter (fun i => d.retained i ω) = [] :=
      List.filter_eq_nil_iff.mpr (fun i hi => by simp [hForbidden i hi ω hω])
    simp [retainedCount, hNil]
  rw [data.revealed_slotMean_eq_conditional ambient hAmbient nonneg small s D fixed hPositive]
  change (Q.expectation (d.retainedCount (data.host.incident s)) : ℝ) / D = 0
  rw [Q.expectation_congr_of_almostSure hZero, FiniteProbability.expectation_const, Rat.cast_zero, zero_div]

end CandidateHostData

end
end WeakTotalColoring

import WeakTotalColoringMathlib.CleanupScales
import WeakTotalColoringMathlib.CleanupLowSlots

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open RealFiniteProbability Talagrand
open scoped Classical

universe u

/-- All three analytic margins in the high-mark test follow from one
large-degree cutoff, independently of the size of the sampled host. -/
theorem eventually_marking_scales {F C U R δ : ℝ}
    (C0 : 0 ≤ C) (U0 : 0 ≤ U) (R0 : 0 ≤ R) (δpos : 0 < δ) (k : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ (D : Nat), D₀ ≤ D →
      let L : ℝ := (Nat.log2 D : ℝ) + 1
      let M : ℝ := δ * (D : ℝ)
      let θ : ℝ := F * C ^ 3 / (D : ℝ) ^ (k + 3)
      C * U * (Real.exp 1 - 1) + ((k + 8 : Nat) : ℝ) * L ≤ L ^ 2 ∧
      384 ^ 2 * (R * L ^ 4) ≤ M ∧
      40 * (R * L ^ 4) * (k : ℝ) * L ≤ M ∧
      32 * θ * (F * (D : ℝ) ^ 2) ≤ M := by
  let A := C * U * (Real.exp 1 - 1)
  have A0 : 0 ≤ A := by
    have e0 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact mul_nonneg (mul_nonneg C0 U0) e0
  let required := (384 ^ 2 * R + 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 + 1) / δ
  have req0 : 0 ≤ required := by dsimp [required]; positivity
  obtain ⟨bound, boundPos, degreeScale⟩ := eventually_log2_succ_pow_le_degree required req0 5
  obtain ⟨m, hm⟩ := exists_nat_gt (A + (k : ℝ) + 8)
  refine ⟨max bound (2 ^ m), Nat.lt_of_lt_of_le boundPos (Nat.le_max_left _ _), ?_⟩
  intro D hD
  have D0 : 0 < D := Nat.lt_of_lt_of_le boundPos ((Nat.le_max_left _ _).trans hD)
  have Dpos : 0 < (D : ℝ) := by exact_mod_cast D0
  have D1 : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt D0
  have logLower : m ≤ Nat.log2 D := Nat.le_of_not_gt (fun h =>
    Nat.not_lt_of_ge ((Nat.le_max_right _ _).trans hD)
      ((Nat.log2_lt (Nat.ne_of_gt D0)).mp h))
  let L : ℝ := (Nat.log2 D : ℝ) + 1
  let M : ℝ := δ * (D : ℝ)
  let θ : ℝ := F * C ^ 3 / (D : ℝ) ^ (k + 3)
  have L1 : 1 ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log2 D)]
  have logScale : A + (k : ℝ) + 8 ≤ L := by
    have lifted : (m : ℝ) ≤ (Nat.log2 D : ℝ) := by exact_mod_cast logLower
    dsimp [L]
    linarith
  have rateScale := degreeScale D ((Nat.le_max_left _ _).trans hD)
  have mulScale := mul_le_mul_of_nonneg_left rateScale δpos.le
  have budget : (384 ^ 2 * R + 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 + 1) * L ^ 5 ≤ M := by
    change δ * (required * L ^ 5) ≤ M at mulScale
    rwa [← mul_assoc, mul_comm δ required, show required * δ =
      384 ^ 2 * R + 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 + 1 by
        dsimp [required]; exact div_mul_cancel₀ _ δpos.ne'] at mulScale
  have L4 : L ^ 4 ≤ L ^ 5 := by
    rw [show L ^ 5 = L ^ 4 * L from pow_succ L 4]
    nlinarith [mul_nonneg (show 0 ≤ L ^ 4 by positivity) (sub_nonneg.mpr L1)]
  have L5 : 1 ≤ L ^ 5 := one_le_pow₀ L1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have aScale : A ≤ A * L := by nlinarith [mul_nonneg A0 (sub_nonneg.mpr L1)]
    have logMul := mul_le_mul_of_nonneg_right logScale (zero_le_one.trans L1)
    change A + ((k + 8 : Nat) : ℝ) * L ≤ L ^ 2
    push_cast
    nlinarith
  · have fact : 384 ^ 2 * R ≤ 384 ^ 2 * R + 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 + 1 := by
      have h : 0 ≤ 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 := by positivity
      linarith
    have first := mul_le_mul_of_nonneg_left L4 (show 0 ≤ 384 ^ 2 * R by positivity)
    have second := mul_le_mul_of_nonneg_right fact (show 0 ≤ L ^ 5 by positivity)
    calc
      _ = (384 ^ 2 * R) * L ^ 4 := by ring
      _ ≤ _ := first.trans (second.trans budget)
  · have fact : 40 * R * (k : ℝ) ≤ 384 ^ 2 * R + 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 + 1 := by
      have h : 0 ≤ 384 ^ 2 * R + 32 * F ^ 2 * C ^ 3 := by positivity
      linarith
    calc
      _ = (40 * R * (k : ℝ)) * L ^ 5 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right fact (by positivity)).trans budget
  · have fact : 32 * F ^ 2 * C ^ 3 ≤ 384 ^ 2 * R + 40 * R * (k : ℝ) + 32 * F ^ 2 * C ^ 3 + 1 := by
      have h : 0 ≤ 384 ^ 2 * R + 40 * R * (k : ℝ) := by positivity
      linarith
    have q (v : ℝ) (v0 : 0 ≤ v) : v / (D : ℝ) ^ (k + 1) ≤ v :=
      div_le_self v0 (one_le_pow₀ D1)
    calc
      _ = (32 * F ^ 2 * C ^ 3) / (D : ℝ) ^ (k + 1) := by
        rw [show (k + 3 : Nat) = (k + 1) + 2 by omega, pow_add]
        field_simp
      _ ≤ 32 * F ^ 2 * C ^ 3 := q _ (by positivity)
      _ ≤ (32 * F ^ 2 * C ^ 3) * L ^ 5 := le_mul_of_one_le_right (by positivity) L5
      _ ≤ _ := (mul_le_mul_of_nonneg_right fact (by positivity)).trans budget

/-- Once the expected high-mark count is at most δD, every fixed
inverse power is a bound on the probability of exceeding 2δD, up to
the displayed coefficient. The cutoff is uniform over finite hosts. -/
theorem eventually_markedCount_high_tail {F C U R δ : ℝ}
    (F0 : 0 ≤ F) (C0 : 0 ≤ C) (U0 : 0 ≤ U) (R0 : 0 ≤ R) (δpos : 0 < δ) (k : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ (D : Nat), D₀ ≤ D →
      ∀ {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}
      (d : ConflictCleanup H) (roots : Finset (Fin n)) (hostCap : Nat)
      (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1),
      (roots.card : ℝ) ≤ F * (D : ℝ) ^ 2 →
      (hostCap : ℝ) ≤ C * (D : ℝ) →
      (∀ i, (d.staticNeighbors i).card ≤ hostCap) →
      (p : ℝ) ≤ U / (D : ℝ) →
      (d.markingCertificateSize : ℝ) ≤ R →
      (realLaw n p p0 p1).expectation (d.markedCount roots) ≤ δ * (D : ℝ) →
      (realLaw n p p0 p1).mass (fun bits => 2 * δ * (D : ℝ) < d.markedCount roots bits) ≤
        4 / (D : ℝ) ^ k + 4 * (F * C ^ 3 / (D : ℝ) ^ (k + 3)) := by
  obtain ⟨D₀, cutoff0, scale⟩ := eventually_marking_scales C0 U0 R0 δpos k
  refine ⟨D₀, cutoff0, ?_⟩
  intro D large S n H d roots hostCap p p0 p1 rows degree hostDegree sample certificate meanLe
  have dNat0 : 0 < D := Nat.lt_of_lt_of_le cutoff0 large
  have d0 : 0 < (D : ℝ) := by exact_mod_cast dNat0
  let L : ℝ := (Nat.log2 D : ℝ) + 1
  let cap : Nat := (Nat.log2 D + 1) ^ 2
  let M := δ * (D : ℝ)
  let θ := F * C ^ 3 / (D : ℝ) ^ (k + 3)
  let b : ℝ := (d.markingCertificateSize : ℝ) * ((cap ^ 2 : Nat) : ℝ)
  obtain ⟨forException, forVariance, forRate, forCorrection⟩ := scale D large
  have cap0 : 0 < cap := by dsimp [cap]; positivity
  have r0 : 0 < (d.markingCertificateSize : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 4)
      (Nat.le_max_left 4 _ : 4 ≤ d.markingCertificateSize))
  have b0 : 0 < b := mul_pos r0 (by exact_mod_cast Nat.pow_pos cap0)
  have M0 : 0 < M := mul_pos δpos d0
  have capEq : (cap : ℝ) = L ^ 2 := by simp [cap, L]
  have bBound : b ≤ R * L ^ 4 := by
    change (d.markingCertificateSize : ℝ) * ((cap ^ 2 : Nat) : ℝ) ≤ _
    push_cast
    rw [capEq, ← pow_mul]
    exact mul_le_mul_of_nonneg_right certificate (by positivity)
  have pR0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p0
  have pR1 : (p : ℝ) ≤ 1 := by exact_mod_cast p1
  have eventLarge : C * U * (Real.exp 1 - 1) +
      ((k + 3 + 5 : Nat) : ℝ) * L ≤ (cap : ℝ) := by
    rw [capEq, show (k + 3 + 5 : Nat) = k + 8 by omega]
    exact forException
  have exc := (d.localSampledDegree_exception_mass_le roots cap hostCap hostDegree
    pR0 pR1 (by norm_num : (0 : ℝ) ≤ 1)).trans
      (markingExceptionBound_le_inverse_power dNat0 C0 pR0 rows degree sample (k+3) eventLarge)
  have variance : 384 ^ 2 * b ≤ M := (mul_le_mul_of_nonneg_left bBound (by norm_num)).trans forVariance
  have big : 96 * Real.sqrt (b * M) + 128 * b + 8 * θ * (roots.card : ℝ) < M := by
    apply linear_talagrand_cutoff_of_scales M0
    · have scaled := mul_le_mul_of_nonneg_right variance M0.le
      simpa only [mul_assoc, pow_two M] using scaled
    · exact (mul_le_mul_of_nonneg_right (show (512 : ℝ) ≤ 384 ^ 2 by norm_num) b0.le).trans variance
    · have θ0 : 0 ≤ θ := by dsimp [θ]; positivity
      exact (mul_le_mul_of_nonneg_left rows (by positivity : 0 ≤ 32 * θ)).trans forCorrection
  have e := finite_linear_talagrand_upper (fun _ : Fin n => bernoulli (p : ℝ) pR0 pR1)
    (d.markedCount roots) (d.LocalSampledDegreeBound roots cap) (d.markedCount_observable roots cap)
    r0 (by exact_mod_cast Nat.pow_pos cap0)
    (fun bits => by unfold ConflictCleanup.markedCount countingStatistic; positivity)
    (fun bits => by
      change ((roots.filter (d.Marks bits)).card : ℝ) ≤ _
      exact_mod_cast Finset.card_filter_le roots (d.Marks bits))
    exc meanLe big
  have normalized : 40 * b * (k : ℝ) * L ≤ M := by
    calc
      _ = (40 * (k : ℝ) * L) * b := by ring
      _ ≤ (40 * (k : ℝ) * L) * (R * L ^ 4) :=
        mul_le_mul_of_nonneg_left bBound (by dsimp [L]; positivity)
      _ = 40 * (R * L ^ 4) * (k : ℝ) * L := by ring
      _ ≤ _ := forRate
  have exponent := marked_rate_ge_log2 dNat0 b0 δpos k normalized
  have decay := exp_neg_le_inverse_power_of_degree dNat0 k exponent
  have half : 2 * δ * (D : ℝ) = M + M := by dsimp [M]; ring
  rw [half]
  have scaled := mul_le_mul_of_nonneg_left decay (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_div_assoc, mul_one] at scaled
  exact e.trans (add_le_add scaled le_rfl)

/-- At the same threshold the low-slot count has an exponential tail in
the degree, since only a quadratic row of trials can change the count. -/
theorem lowSlotCount_high_tail_degree {S : Type u} {n : Nat}
    (H : MultiHypergraph S (Fin n)) (row : List S) (nodup : row.Nodup)
    (threshold : Nat) {k D : Nat} (uniform : H.IsUniform k)
    (k0 : 0 < k) (D0 : 0 < D)
    {F U δ : ℝ} (F0 : 0 ≤ F) (U0 : 0 ≤ U) (δpos : 0 < δ)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (sample : (p : ℝ) ≤ U / (D : ℝ))
    (rowSize : ((ConflictCleanup.rowItems H row).length : ℝ) ≤ F * (D : ℝ) ^ 2)
    (meanLe : (realLaw n p p0 p1).expectation
      (fun bits => (ConflictCleanup.lowSlotCount H row threshold bits : ℝ)) ≤ δ * (D : ℝ)) :
    (realLaw n p p0 p1).mass
      (fun bits => 2 * δ * (D : ℝ) ≤ (ConflictCleanup.lowSlotCount H row threshold bits : ℝ)) ≤
      Real.exp (-(δ ^ 2 / (2 * (U * (k : ℝ) ^ 2 * F + 1 + (k : ℝ) * δ)) * (D : ℝ))) := by
  let V₁ := U * (k : ℝ) ^ 2 * F + 1
  let M := δ * (D : ℝ)
  have d0 : 0 < (D : ℝ) := by exact_mod_cast D0
  have M0 : 0 < M := mul_pos δpos d0
  have V₁0 : 0 < V₁ := by dsimp [V₁]; positivity
  have scale : (p : ℝ) * (k : ℝ) ^ 2 * ((ConflictCleanup.rowItems H row).length : ℝ) ≤
      V₁ * (D : ℝ) := by
    have proba0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p0
    calc
      _ ≤ (p : ℝ) * (k : ℝ) ^ 2 * (F * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left rowSize (by positivity)
      _ ≤ (U / (D : ℝ)) * (k : ℝ) ^ 2 * (F * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sample (by positivity))
          (by positivity)
      _ = (V₁ - 1) * (D : ℝ) := by
        dsimp [V₁]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) d0.le
  have raw := lowSlotCount_high_tail H row nodup threshold k uniform k0 p0 p1
    M (V₁ * (D : ℝ)) M (mul_pos V₁0 d0) M0 meanLe scale
  have expEq : M ^ 2 / (2 * (V₁ * (D : ℝ) + (k : ℝ) * M)) =
      δ ^ 2 / (2 * (V₁ + (k : ℝ) * δ)) * (D : ℝ) := by
    have z : V₁ + (k : ℝ) * δ ≠ 0 := by positivity
    dsimp [M]
    rw [show V₁ * (D : ℝ) + (k : ℝ) * (δ * (D : ℝ)) =
      (V₁ + (k : ℝ) * δ) * (D : ℝ) by ring]
    field_simp [z, d0.ne']
  have thresholdEq : 2 * δ * (D : ℝ) = M + M := by dsimp [M]; ring
  rw [thresholdEq, ← expEq]
  simpa only [neg_div] using raw

end
end WeakTotalColoring.CleanupSampling

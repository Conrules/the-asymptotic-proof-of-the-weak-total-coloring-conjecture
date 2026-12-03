import WeakTotalColoringMathlib.CandidateInput

namespace WeakTotalColoring

universe u v w z

noncomputable section
open scoped Classical BigOperators
open FiniteProbability MainOperationExperiment

namespace PermissionMask

/-- A reserve option tests two roles, two marks and two edge orientations. Pairwise
distinct trial coordinates give the product bound for its legality probability. -/
theorem six_trial_mass_ge {a : ℕ} (trials : Fin a → FiniteProbability Bool) (mask : Mask a)
    (sites : Fin 6 ↪ Fin a) (accepted : Fin 6 → Bool) (eta mark : ℝ)
    (hEta : 0 ≤ eta) (hMark : 0 ≤ mark)
    (hChosen : ∀ j, mask (sites j) = some (accepted j))
    (hOutside : ∀ i ∉ (Finset.univ : Finset (Fin 6)).map sites, mask i = none)
    (hRate : ∀ j, (if (j.val : ℕ) < 2 then eta else if (j.val : ℕ) < 4 then mark else 1 / 2) ≤
      ((trials (sites j)).mass (test (some (accepted j))) : ℝ)) :
    eta ^ 2 * mark ^ 2 / 4 ≤ ((independentTrials trials).mass (event mask) : ℝ) := by
  let f (i : Fin a) := ((trials i).mass (test (mask i)) : ℝ)
  let rates (j : Fin 6) := if (j.val : ℕ) < 2 then eta else if (j.val : ℕ) < 4 then mark else 1 / 2
  have hProd : (∏ i, f i) = ∏ j : Fin 6, f (sites j) := by
    calc
      _ = ∏ i ∈ (Finset.univ : Finset (Fin 6)).map sites, f i := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        unfold f
        rw [hOutside i hi]
        change ((trials i).mass (fun _ => true) : ℝ) = 1
        simp
      _ = _ := Finset.prod_map Finset.univ sites f
  have hLower : (∏ j, rates j) ≤ ∏ j, f (sites j) := by
    apply Finset.prod_le_prod
    · intro j _
      dsimp only [rates]
      split
      · exact hEta
      · split
        · exact hMark
        · norm_num
    · intro j _
      simpa only [f, rates, hChosen] using hRate j
  have hExact : (∏ j, rates j) = eta ^ 2 * mark ^ 2 / 4 := by
    norm_num [rates, Fin.prod_univ_succ]
    ring
  rw [permissionMask_mass_toReal_eq_product]
  change eta ^ 2 * mark ^ 2 / 4 ≤ ∏ i, f i
  rw [hProd, ← hExact]
  exact hLower

end PermissionMask

namespace CandidateHostData

variable {a n : ℕ} {Label : Type u} {d : MainOperationExperiment n Label (Fin a → Bool)}
    {S : Type v} {T : Type w} {O : Type z} (data : CandidateHostData d S T O)

private theorem expectation_sum {Ω : Type u} (P : RealFiniteProbability Ω)
    (s : Finset O) (f : O → Ω → ℝ) :
    P.expectation (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expectation (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert o s notMem ih => simp only [Finset.sum_insert notMem, RealFiniteProbability.expectation_add, ih]

/-- The reserve row has no conditioning coordinates. Its normalized mean is the
sum of its options' legality probabilities divided by D. -/
theorem reserve_mean_eq_sum (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (t : T) (D : ℝ) (fixed : SamplingBits a n) :
    data.conditionalCountMean ambient nonneg small D (Sum.inr t) fixed =
      (∑ o ∈ data.reserveRow t, (d.ambient.mass (PermissionMask.event (data.legality o)) : ℝ)) / D := by
  let read (o : O) (bits : Fin a → Bool) := PermissionMask.event (data.legality o) bits
  let count (bits : Fin a → Bool) := (((data.reserveRow t).filter (fun o => read o bits = true)).card : ℝ)
  let g (ω : Outcomes (Fin a → Bool) n) := count ω.1.1 / D
  have hCount : data.tests.normalizedCount D (Sum.inr t) = g ∘ decodeBits := by
    funext bits
    unfold CandidateTests.normalizedCount
    rw [data.count_reserves]
    rfl
  have hSplice (bits : SamplingBits a n) :
      DyadicLayers.splice (∅ : Finset (Fin (a + (n + n)))) fixed bits = bits := by
    funext i
    simp [DyadicLayers.splice]
  have hRead : count = fun bits => ∑ o ∈ data.reserveRow t, if read o bits then 1 else 0 := by
    funext bits
    unfold count
    rw [← Finset.sum_filter (fun o => read o bits = true) (fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSum : d.ambient.toReal.expectation count =
      ∑ o ∈ data.reserveRow t, (d.ambient.mass (read o) : ℝ) := by
    rw [hRead, expectation_sum]
    exact Finset.sum_congr rfl (fun o _ => expectation_toReal_indicator d.ambient (read o))
  change DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) ∅
    (data.tests.normalizedCount D (Sum.inr t)) fixed = _
  unfold DyadicLayers.revealedMean
  simp only [hSplice]
  rw [hCount, d.expectation_flatTrials ambient hAmbient nonneg small]
  unfold retentionLaw attemptLaw
  rw [expectation_toReal_product, expectation_toReal_product]
  simp only [g, RealFiniteProbability.expectation_const, div_eq_inv_mul, RealFiniteProbability.expectation_mul, hSum, read]

/-- Lower-bounding each reserve option's probability and the number of options gives
the normalized reserve mean used by the main candidate-input theorem. -/
theorem reserve_mean_ge (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (t : T) (D margin rate : ℝ)
    (hD : 0 < D) (fixed : SamplingBits a n)
    (hOption : ∀ o ∈ data.reserveRow t, rate ≤ (d.ambient.mass (PermissionMask.event (data.legality o)) : ℝ))
    (hCount : margin * D ≤ ((data.reserveRow t).card : ℝ) * rate) :
    margin ≤ data.conditionalCountMean ambient nonneg small D (Sum.inr t) fixed := by
  rw [data.reserve_mean_eq_sum ambient hAmbient nonneg small t D fixed]
  apply (le_div_iff₀ hD).mpr
  refine hCount.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum hOption

/-- The paper's reserve probability and option-count lower bounds give its
normalized reserve mean of at least eight times ten to the minus sixteen. -/
theorem paper_reserve_mean_ge (ambient : Fin a → FiniteProbability Bool)
    (hAmbient : d.ambient = independentTrials ambient) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (t : T) (D : ℝ)
    (hD : 0 < D) (fixed : SamplingBits a n)
    (hOptions : D / 20000 ≤ ((data.reserveRow t).card : ℝ))
    (hProbability : ∀ o ∈ data.reserveRow t, (8 / 1000 : ℝ) ^ 2 * (1 / 1000 : ℝ) ^ 2 / 4 ≤
      (d.ambient.mass (PermissionMask.event (data.legality o)) : ℝ)) :
    (8 : ℝ) / 10000000000000000 ≤ data.conditionalCountMean ambient nonneg small D (Sum.inr t) fixed := by
  apply data.reserve_mean_ge ambient hAmbient nonneg small t D _ _ hD fixed hProbability
  have h := mul_le_mul_of_nonneg_right hOptions
    (show 0 ≤ (8 / 1000 : ℝ) ^ 2 * (1 / 1000 : ℝ) ^ 2 / 4 by norm_num)
  norm_num at h ⊢
  linarith only [h]

end CandidateHostData

end
end WeakTotalColoring

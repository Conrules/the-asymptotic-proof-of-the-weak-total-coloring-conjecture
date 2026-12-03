import WeakTotalColoringMathlib.CleanupMeanRates
import WeakTotalColoringMathlib.CleanupLowSlots

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open RealFiniteProbability

universe u

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

/-- A row with at most FD² incident items has mean marking count at most
δD when the per-item conditional marking risk is at most δ/(FU). -/
theorem markedCount_expectation_le_of_scaled_risk (d : ConflictCleanup H) (roots : Finset (Fin n))
    {D F U δ risk : ℝ} (D0 : 0 < D) (F0 : 0 ≤ F) (risk0 : 0 ≤ risk)
    {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (sample : (p : ℝ) ≤ U / D)
    (rowSize : (roots.card : ℝ) ≤ F * D ^ 2)
    (conditional : ∀ i ∈ roots, (rootPosterior p p0 p1 i).mass (fun bits => d.Marks bits i) ≤ risk)
    (budget : F * U * risk ≤ δ) :
    (realLaw n p p0.le p1).expectation (d.markedCount roots) ≤ δ * D := by
  have pR : 0 ≤ (p : ℝ) := by exact_mod_cast p0.le
  calc
    _ ≤ (p : ℝ) * (roots.card : ℝ) * risk :=
      markedCount_expectation_le_uniform d roots p0 p1 conditional
    _ ≤ (p : ℝ) * (F * D ^ 2) * risk := by gcongr
    _ ≤ (U / D) * (F * D ^ 2) * risk := by gcongr
    _ = (F * U * risk) * D := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right budget D0.le

/-- The low-slot test has mean at most δD from the initial tight slot
degrees and the binomial lower tail. -/
theorem lowSlotCount_expectation_le_of_initial_slack (H : MultiHypergraph S (Fin n))
    (row : List S) (threshold : Nat)
    {D A γ sampledDegree δ : ℝ} (D0 : 0 ≤ D)
    (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (d0 : 0 ≤ sampledDegree)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (rowSize : (row.length : ℝ) ≤ A * D)
    (initial : ∀ s ∈ row, (1 - γ / 100) * sampledDegree ≤ (H.degree s : ℝ) * (p : ℝ))
    (cutoff : (threshold : ℝ) ≤ (1 - γ / 3) * sampledDegree)
    (budget : A * Real.exp (-(γ ^ 2 * sampledDegree / 100)) ≤ δ) :
    (realLaw n p p0 p1).expectation
      (fun bits => (ConflictCleanup.lowSlotCount H row threshold bits : ℝ)) ≤ δ * D := by
  have pR : 0 ≤ (p : ℝ) := by exact_mod_cast p0
  let risk := Real.exp (-(γ ^ 2 * sampledDegree / 100))
  have rare (s : S) (listed : s ∈ row) :
      (realLaw n p p0 p1).mass (fun bits => ConflictCleanup.slotDegree (H := H) bits s < threshold) ≤ risk := by
    refine (slotDegree_low_mass_le H s threshold p0 p1 (-(γ / 8)) (by linarith)).trans ?_
    apply Real.exp_le_exp.mpr
    have lower := sampled_degree_lower_exponent γ0 γ1 d0 (by positivity) (initial s listed) cutoff
    simpa only [neg_mul, sub_neg_eq_add] using lower
  calc
    _ ≤ (row.length : ℝ) * risk := lowSlotCount_expectation_le H row threshold _ risk rare
    _ ≤ (A * D) * risk := mul_le_mul_of_nonneg_right rowSize (Real.exp_pos _).le
    _ = (A * risk) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right budget D0

end
end WeakTotalColoring.CleanupSampling

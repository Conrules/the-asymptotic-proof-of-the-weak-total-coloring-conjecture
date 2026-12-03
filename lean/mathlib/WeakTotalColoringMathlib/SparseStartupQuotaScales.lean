import WeakTotalColoringMathlib.SparseStartupNumerics
import WeakTotalColoringMathlib.SparseStartupPriority

namespace WeakTotalColoring.SparseStartup

open PointChoices GraphFinsets VirtualColoring FiniteProbability
open scoped Classical BigOperators
noncomputable section

private theorem row_tenth_of_normalized_fifth {D L : Nat} (D0 : 0 < D)
    (ratio : (1/5 : ℝ) ≤ 2*(L : ℝ)/(D : ℝ)) : D ≤ 10*L := by
  have d0 : (0 : ℝ) < D := by exact_mod_cast D0
  have raw := (le_div_iff₀ d0).mp ratio
  have b : (D : ℝ) ≤ 10*(L : ℝ) := by linarith only [raw]
  exact_mod_cast b

theorem nonheavyQuota_ge_degree_tenth {D : Nat} (D0 : 0 < D)
    {F p τ loss error : ℝ} (FLo : 1/2 ≤ F) (FHi : F ≤ 1) (pLo : F ≤ p)
    (τ0 : 0 ≤ τ) (room : τ+2*loss+error+2/(D : ℝ) ≤ 1/20) :
    D ≤ 10*nonheavyQuota F p τ loss error D := by
  apply row_tenth_of_normalized_fifth D0
  have F0 : 0 ≤ F := by linarith only [FLo]
  have product : (1/4 : ℝ) ≤ F*p := by
    have easy := mul_le_mul FLo (FLo.trans pLo) (by norm_num : (0 : ℝ) ≤ 1/2) F0
    linarith only [easy]
  have removed := mul_le_mul_of_nonneg_right FHi τ0
  exact (show (1/5 : ℝ) ≤ F*(p-τ)-2*loss-error-2/(D : ℝ) by
    nlinarith only [product,removed,room]).trans (nonheavyQuota_normalized_lb F p τ loss error D0)

theorem heavyQuota_ge_degree_tenth {D : Nat} (D0 : 0 < D)
    {F p τ drop : ℝ} (FLo : 1/2 ≤ F) (pLo : F ≤ p) (τ0 : 0 ≤ τ) (drop0 : 0 ≤ drop) :
    D ≤ 10*heavyQuota F p τ drop D := by
  apply row_tenth_of_normalized_fifth D0
  have F0 : 0 ≤ F := by linarith only [FLo]
  have product := mul_le_mul FLo (FLo.trans pLo) (by norm_num : (0 : ℝ) ≤ 1/2) F0
  exact (show (1/5 : ℝ) ≤ F*p+F*τ+2*drop by linarith only [product,mul_nonneg F0 τ0,drop0]).trans
    (heavyQuota_normalized_lb F p τ drop D0)

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M) (priorityPositive : 0 < P)

theorem thinningProbability_zero_of_not_sparse_nonheavy (target : ℚ) (x : Fin n)
    (excluded : ¬(x ∈ R.sparse ∧ R.heavyBlocks x = ∅)) :
    thinningProbability old R missing bits nonempty timePositive priorityPositive target x = 0 := by
  have empty : neutralEligibleEvent old R missing bits (M := M) x = fun _ => false := by
    funext raw
    unfold neutralEligibleEvent
    apply decide_eq_false
    intro h
    exact excluded ⟨h.1,h.2.1⟩
  unfold thinningProbability beforeThinningMass
  rw [empty]
  simp [FiniteProbability.mass]

/-- A fixed lower bound for legal virtual eligibility makes all of the
actual calibrated thinning probabilities small, including discarded sites. -/
theorem thinningProbability_le_inverse_root_power {r K : Nat} (r1 : 1 ≤ r) (KLe : K ≤ r)
    (grid : 4*(K+1) ≤ P) (target : ℚ) (target0 : 0 ≤ target)
    (small : (target : ℝ) ≤ 1/(r : ℝ)^60) (lower : ℝ) (lower0 : 0 < lower)
    (room : 16/lower ≤ (r : ℝ)^4)
    (localMissing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ K)
    (eligible : ∀ x ∈ R.sparse, R.heavyBlocks x = ∅ →
      lower ≤ ((independentTrials (rowTrials bits nonempty timePositive)).mass
        (neutralEligibleEvent old R missing bits x) : ℝ))
    (x : Fin n) :
    (thinningProbability old R missing bits nonempty timePositive priorityPositive target x : ℝ) ≤
      1/(r : ℝ)^55 := by
  by_cases active : x ∈ R.sparse ∧ R.heavyBlocks x = ∅
  · have h := thinningProbability_le_of_eligible missing priorityPositive old R bits nonempty timePositive
      x K lower lower0 (localMissing x (missing x)) grid (eligible x active.1 active.2) target target0
    have rR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have r0 : (0 : ℝ) < r := zero_lt_one.trans_le rR
    have cap : (K : ℝ) ≤ r := by exact_mod_cast KLe
    have rate : 8*((K : ℝ)+1)/lower ≤ (r : ℝ)^5 := by
      calc
        _ ≤ (16*(r : ℝ))/lower := div_le_div_of_nonneg_right (by linarith only [cap,rR]) lower0.le
        _ = (16/lower)*(r : ℝ) := by ring
        _ ≤ (r : ℝ)^4*(r : ℝ) := mul_le_mul_of_nonneg_right room r0.le
        _ = _ := by rw [← pow_succ]
    calc
      _ ≤ (target : ℝ)*(8*((K : ℝ)+1)/lower) := h.trans_eq (by rw [mul_div_assoc])
      _ ≤ (1/(r : ℝ)^60)*((r : ℝ)^5) := mul_le_mul small rate (by positivity) (by positivity)
      _ = _ := by
        rw [show (60 : Nat) = 5+55 by decide,pow_add]
        field_simp [r0.ne']
  · rw [thinningProbability_zero_of_not_sparse_nonheavy old R missing bits nonempty timePositive priorityPositive
      target x active]
    simpa only [Rat.cast_zero] using (show (0 : ℝ) ≤ 1/(r : ℝ)^55 by positivity)

end

end WeakTotalColoring.SparseStartup

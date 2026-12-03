import WeakTotalColoringMathlib.NibbleScheduleParameters
import WeakTotalColoringMathlib.NibbleSeededStability

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

private theorem exists_rational_height (k : Nat) (k0 : 0 < k)
    {h γ ε w : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (ε0 : 0 < ε) :
    ∃ next : ℚ, nextHeight k h ε w < next ∧
      (next : ℝ) < (1 + γ * (k : ℝ) * ε / 2) * nextHeight k h ε w := by
  have h'0 : 0 < nextHeight k h ε w := mul_pos h0 (Real.exp_pos _)
  have rank0 : (0 : ℝ) < k := by exact_mod_cast k0
  have v0 : 0 < γ * (k : ℝ) * ε / 2 := by positivity
  exact exists_rat_btwn (lt_mul_of_one_lt_left h'0 (by linarith))

theorem roundBandTransfer_of_rational_height (k : Nat) (k0 : 0 < k)
    {h γ ε w next : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (ε0 : 0 < ε) (εle : ε ≤ 1/2)
    (w0 : 0 ≤ w)
    (lower : nextHeight k h ε w ≤ next)
    (upper : next ≤ (1 + γ * (k : ℝ) * ε / 2) * nextHeight k h ε w) :
    RoundBandTransfer k h γ w ε next (γ * (1 + 21 * (k : ℝ) * ε)) (w * (1 - ε / 3)) := by
  have rank : (0 : ℝ) < k := by exact_mod_cast k0
  have h'0 : 0 < nextHeight k h ε w := mul_pos h0 (Real.exp_pos _)
  let h' := nextHeight k h ε w
  let v := γ * (k : ℝ) * ε
  have v0 : 0 < v := by dsimp [v]; positivity
  have correction : γ * (1 + 21 * (k : ℝ) * ε) = γ + 21 * v := by dsimp [v]; ring
  have prev : γ * (1 + 20 * (k : ℝ) * ε) = γ + 20 * v := by dsimp [v]; ring
  constructor
  · rw [correction, prev]
    change next * (1 - (γ + 21*v)) ≤ h' * (1 - (γ + 20*v))
    have Δ : 0 ≤ next - h' := sub_nonneg.mpr lower
    have upper' : next - h' ≤ v*h'/2 := by dsimp [v, h']; nlinarith only [upper]
    have shrink := mul_nonneg Δ (show 0 ≤ γ + 21*v by positivity)
    have room := mul_nonneg v0.le h'0.le
    nlinarith only [shrink, upper', room]
  · rw [correction, prev]
    change h'*(1+(γ+20*v)) ≤ next*(1+(γ+21*v))
    exact (mul_le_mul_of_nonneg_left (by linarith) h'0.le).trans
      (mul_le_mul_of_nonneg_right lower (by positivity))
  · have rate : 0 ≤ w*(1-ε/3) := mul_nonneg w0 (by linarith)
    have rates : (1-ε/2)*w ≤ w*(1-ε/3) := by
      nlinarith only [mul_nonneg ε0.le w0]
    exact (mul_le_mul_of_nonneg_right rates h'0.le).trans (mul_le_mul_of_nonneg_left lower rate)

/-- A rational sequence of nominal degrees whose bands contain each
one-round real exponential band. The degree scales linearly with its
initial value, up to constants independent of the starting degree. -/
theorem exists_rational_heights (k : Nat) (k0 : 0 < k) (d γ ε w : ℚ)
    (d0 : 0 < d) (γ0 : 0 < γ) (ε0 : 0 < ε) (εle : ε ≤ 1/2) (w0 : 0 < w)
    (rounds : Nat) (gammas : ∀ i ≤ rounds, gammaAt k γ ε i ≤ 1) :
    ∃ height : Nat → ℚ, height 0 = d ∧
      (∀ i, 0 < height i) ∧
      (∀ i < rounds, RoundBandTransfer k (height i : ℝ) (gammaAt k γ ε i : ℝ)
        (conflictAt w ε i : ℝ) (ε : ℝ) (height (i+1) : ℝ)
        (gammaAt k γ ε (i+1) : ℝ) (conflictAt w ε (i+1) : ℝ)) ∧
      ∀ i ≤ rounds,
        (d : ℝ) * (Real.exp (-(ε : ℝ) * ((k : ℝ) - 1 + (w : ℝ)))) ^ i ≤ (height i : ℝ) ∧
        (height i : ℝ) ≤ (d : ℝ) * (1 + (k : ℝ) * (ε : ℝ) / 2) ^ i := by
  have γR : 0 < (γ : ℝ) := by exact_mod_cast γ0
  have εR : 0 < (ε : ℝ) := by exact_mod_cast ε0
  have εRle : (ε : ℝ) ≤ 1/2 := by
    have scaled : (2 : ℝ) * (ε : ℝ) ≤ 1 := by
      exact_mod_cast (show (2 : ℚ) * ε ≤ 1 by linarith)
    linarith only [scaled]
  have wR : 0 < (w : ℝ) := by exact_mod_cast w0
  have rank : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt k0
  have γpos (i : Nat) : 0 < (gammaAt k γ ε i : ℝ) := by
    push_cast [gammaAt]
    positivity
  have wBase : 0 < (1 - (ε : ℝ) / 3) := by linarith
  have wPos (i : Nat) : 0 < (conflictAt w ε i : ℝ) := by
    push_cast [conflictAt]
    exact mul_pos wR (pow_pos wBase _)
  have wLe (i : Nat) : (conflictAt w ε i : ℝ) ≤ w := by
    push_cast [conflictAt]
    exact mul_le_of_le_one_right wR.le (pow_le_one₀ wBase.le (by linarith))
  let next (i : Nat) (x : {x : ℚ // 0 < x}) : {y : ℚ // 0 < y} :=
    let hex := exists_rational_height k k0 (show 0 < (x.val : ℝ) by exact_mod_cast x.property)
      (γpos i) εR (w := (conflictAt w ε i : ℝ))
    ⟨hex.choose, by
      have xR : 0 < (x.val : ℝ) := by exact_mod_cast x.property
      have low : 0 < (hex.choose : ℝ) := (mul_pos xR (Real.exp_pos _)).trans hex.choose_spec.1
      exact_mod_cast low⟩
  let sequence (i : Nat) : {x : ℚ // 0 < x} := Nat.rec ⟨d, d0⟩ next i
  let height (i : Nat) : ℚ := (sequence i).val
  have step (i : Nat) :
      nextHeight k (height i : ℝ) (ε : ℝ) (conflictAt w ε i : ℝ) ≤ (height (i+1) : ℝ) ∧
      (height (i+1) : ℝ) ≤ (1 + (gammaAt k γ ε i : ℝ) * (k : ℝ) * (ε : ℝ) / 2) *
        nextHeight k (height i : ℝ) (ε : ℝ) (conflictAt w ε i : ℝ) := by
    have h := (exists_rational_height k k0
      (show 0 < ((sequence i).val : ℝ) by exact_mod_cast (sequence i).property)
      (γpos i) εR (w := (conflictAt w ε i : ℝ))).choose_spec
    exact ⟨h.1.le, h.2.le⟩
  have positive (i : Nat) : 0 < (height i : ℝ) := by exact_mod_cast (sequence i).property
  refine ⟨height, rfl, fun i => (sequence i).property, ?_, ?_⟩
  · intro i _
    push_cast [gammaAt_succ, conflictAt_succ]
    exact roundBandTransfer_of_rational_height k k0 (positive i) (γpos i) εR εRle
      (wPos i).le (step i).1 (step i).2
  · intro i hi
    induction i with
    | zero => simp [height, sequence]
    | succ i ih =>
      obtain ⟨lower, upper⟩ := ih (Nat.le_of_succ_le hi)
      have gLe : (gammaAt k γ ε i : ℝ) ≤ 1 := by exact_mod_cast gammas i (Nat.le_of_succ_le hi)
      have expLower : Real.exp (-(ε : ℝ) * ((k : ℝ)-1+(w : ℝ))) ≤
          Real.exp (-(ε : ℝ) * ((k : ℝ)-1+(conflictAt w ε i : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith only [wLe i]) (by linarith))
      have expUpper :
          Real.exp (-(ε : ℝ) * ((k : ℝ)-1+(conflictAt w ε i : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith only [rank, wPos i])
      have gUpper : 1 + (gammaAt k γ ε i : ℝ)*(k : ℝ)*(ε : ℝ)/2 ≤ 1 + (k : ℝ)*(ε : ℝ)/2 := by
        have := mul_le_mul_of_nonneg_right gLe (show 0 ≤ (k : ℝ)*(ε : ℝ)/2 by positivity)
        nlinarith only [this]
      constructor
      · rw [pow_succ, ← mul_assoc]
        exact (mul_le_mul lower expLower (Real.exp_pos _).le
          (show 0 ≤ (height i : ℝ) from (positive i).le)).trans (step i).1
      · rw [pow_succ, ← mul_assoc]
        calc
          _ ≤ _ := (step i).2
          _ ≤ (1 + (k : ℝ)*(ε : ℝ)/2) * (height i : ℝ) := by
            apply mul_le_mul gUpper _ _ (by positivity)
            · exact (mul_le_of_le_one_right (positive i).le expUpper)
            · exact mul_nonneg (positive i).le (Real.exp_pos _).le
          _ = _ := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right upper (by positivity)

end
end WeakTotalColoring.Talagrand.NibbleConcentration

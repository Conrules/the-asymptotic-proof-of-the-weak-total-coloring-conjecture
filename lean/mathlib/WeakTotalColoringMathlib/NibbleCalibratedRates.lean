import WeakTotalColoringMathlib.NibbleSeedBridge

namespace WeakTotalColoring.Nibble.RoundRates

noncomputable section

private theorem sub_mul_degree_le_one_sub_pow {p : ℚ} (_p0 : 0 ≤ p) (p1 : p ≤ 1)
    (degree : Nat) : 1 - p * (degree : ℚ) ≤ (1 - p) ^ degree := by
  induction degree with
  | zero => norm_num
  | succ degree ih =>
    rw [pow_succ]
    calc
      _ ≤ (1 - p * (degree : ℚ)) * (1 - p) := by
        push_cast
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) degree) (sq_nonneg p)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr p1)

/-- The rational round seeds use the manuscript's proposal probability
and the minimum of one and the degree-dependent veto-trial ratio. -/
def calibrated (cap : Nat) (h w ε : ℚ) (h0 : 0 < h) (ε0 : 0 ≤ ε)
    (εlt : ε < h) (keep0 : ε * w ≤ 1) : RoundRates cap where
  proposal := ε / h
  keep d := min 1 ((1 - ε * w) / (1 - ε / h) ^ d.val)
  proposal_nonneg := div_nonneg ε0 h0.le
  proposal_le_one := (div_le_one h0).mpr εlt.le
  keep_nonneg _ := le_min zero_le_one (div_nonneg (sub_nonneg.mpr keep0)
    (pow_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr εlt.le)) _))
  keep_le_one _ := min_le_left _ _

theorem calibrated_keep_mul_pow (cap : Nat) (h w ε : ℚ) (h0 : 0 < h)
    (ε0 : 0 ≤ ε) (εlt : ε < h) (keep0 : ε * w ≤ 1)
    (d : Fin (cap + 1)) (degreeBound : (d.val : ℚ) ≤ w * h) :
    let rates := calibrated cap h w ε h0 ε0 εlt keep0
    rates.keep d * (1 - rates.proposal) ^ d.val = 1 - ε * w := by
  let p := ε / h
  have p0 : 0 ≤ p := div_nonneg ε0 h0.le
  have p1 : p < 1 := (div_lt_one h0).mpr εlt
  have lower : 1 - ε * w ≤ (1 - p) ^ d.val := by
    have product : p * (d.val : ℚ) ≤ ε * w := by
      calc
        _ ≤ p * (w * h) := mul_le_mul_of_nonneg_left degreeBound p0
        _ = _ := by dsimp [p]; field_simp
    exact (sub_le_sub_left product 1).trans (sub_mul_degree_le_one_sub_pow p0 p1.le _)
  have denom : 0 < (1 - p) ^ d.val := pow_pos (sub_pos.mpr p1) _
  have ratio := (div_le_one denom).mpr lower
  change min 1 ((1 - ε * w) / (1 - p) ^ d.val) * (1 - p) ^ d.val = 1 - ε * w
  rw [min_eq_right ratio, div_mul_cancel₀ _ denom.ne']

theorem calibrated_keep_mul_pow_cast (cap : Nat) (h w ε : ℚ) (h0 : 0 < h)
    (ε0 : 0 ≤ ε) (εlt : ε < h) (keep0 : ε * w ≤ 1)
    (d : Fin (cap + 1)) (degreeBound : (d.val : ℝ) ≤ (w : ℝ) * (h : ℝ)) :
    let rates := calibrated cap h w ε h0 ε0 εlt keep0
    ((rates.keep d : ℚ) : ℝ) * (1 - ((rates.proposal : ℚ) : ℝ)) ^ d.val =
      1 - (ε : ℝ) * (w : ℝ) := by
  dsimp only
  exact_mod_cast calibrated_keep_mul_pow cap h w ε h0 ε0 εlt keep0 d (by exact_mod_cast degreeBound)

end
end WeakTotalColoring.Nibble.RoundRates

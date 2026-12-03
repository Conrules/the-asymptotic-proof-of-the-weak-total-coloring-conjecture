import WeakTotalColoringMathlib.DyadicMatrix

namespace WeakTotalColoring
namespace DyadicLayers

noncomputable section
open scoped Classical

private theorem nat_add_one_le_two_pow (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, (show 0 ≤ (j : ℝ) by positivity)]

private theorem exists_dyadic_below {a : ℝ} (positive : 0 < a) : ∃ j : ℕ, dyadic (j + 1) < a := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / a)
  have hPow : (1 : ℝ) / a < (2 : ℝ) ^ (j + 1) := by
    refine hj.trans_le ?_
    have h := nat_add_one_le_two_pow (j + 1)
    push_cast at h
    linarith only [h]
  refine ⟨j, ?_⟩
  rw [dyadic_eq_inv_pow, ← one_div]
  apply (div_lt_iff₀ (pow_pos (by norm_num) _)).mpr
  have h := (div_lt_iff₀ positive).mp hPow
  simpa only [mul_comm] using h

/-- The dyadic index is the least k whose following dyadic width is strictly below the entry. -/
def bandIndex (a : ℝ) : ℕ := if h : 0 < a then Nat.find (exists_dyadic_below h) else 0

theorem bandIndex_lower {a : ℝ} (positive : 0 < a) : dyadic (bandIndex a + 1) < a := by
  rw [bandIndex, dif_pos positive]
  exact Nat.find_spec (exists_dyadic_below positive)

theorem bandIndex_upper {a : ℝ} (positive : 0 < a) (atMostOne : a ≤ 1) : a ≤ dyadic (bandIndex a) := by
  by_contra! h
  cases he : bandIndex a with
  | zero =>
    rw [he, dyadic, pow_zero] at h
    exact (not_lt_of_ge atMostOne) h
  | succ j =>
    rw [he] at h
    have hEarlier : bandIndex a ≤ j := by
      rw [bandIndex, dif_pos positive]
      exact Nat.find_min' (exists_dyadic_below positive) h
    omega

theorem bandIndex_le_of_le {a b : ℝ} (positive : 0 < a) (h : a ≤ b) : bandIndex b ≤ bandIndex a := by
  have hb := positive.trans_le h
  calc
    bandIndex b = Nat.find (exists_dyadic_below hb) := by rw [bandIndex, dif_pos hb]
    _ ≤ bandIndex a := Nat.find_min' (exists_dyadic_below hb) ((bandIndex_lower positive).trans_le h)

theorem two_le_bandIndex {a : ℝ} (positive : 0 < a) (small : a ≤ 1 / 4) : 2 ≤ bandIndex a := by
  by_contra! hn
  have h := bandIndex_lower positive
  have lo : dyadic 2 ≤ dyadic (bandIndex a + 1) := dyadic_antitone (by omega)
  have hTwo : dyadic 2 = 1 / 4 := by norm_num [dyadic]
  linarith only [h, lo, hTwo, small]

end
end DyadicLayers
end WeakTotalColoring

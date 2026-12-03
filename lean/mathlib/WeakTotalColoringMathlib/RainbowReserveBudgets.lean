import WeakTotalColoringMathlib.RainbowReserveFamily

namespace WeakTotalColoring.Rainbow.PartialMatching

noncomputable section

/-- A single density-fourth-power bound supplies all three quantitative
margins used by the reserve augmentation. -/
theorem reserve_family_numeric {d e : ℝ} {N Q T : Nat} (d0 : 0 < d) (d1 : d ≤ 1) (N0 : 0 < N)
    (enough : 4096 ≤ d^4*(N : ℝ)) (noise : e ≤ d^3*(N : ℝ)/1024)
    (layers : (Q : ℝ) ≤ d^3*(N : ℝ)/1024) (deficit : (T : ℝ) ≤ d^3*(N : ℝ)/1024) :
    ∃ K : Nat, 0 < K ∧
      ((K+4*T : Nat) : ℝ) ≤ d*(N : ℝ)-(e+Q) ∧
      (N : ℝ)/(K : ℝ)+3*(e+Q) < d^2*(K : ℝ)/4 ∧
      (((4+3*T)*N : Nat) : ℝ) ≤ d*(K : ℝ)^2/2 := by
  have n0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N0
  have d43 : d^4 ≤ d^3 := pow_le_pow_of_le_one d0.le d1 (by decide)
  have d31 : d^3 ≤ d := by simpa only [pow_one] using pow_le_pow_of_le_one d0.le d1 (by decide : 1 ≤ 3)
  have c3 : 4096 ≤ d^3*(N : ℝ) := enough.trans (mul_le_mul_of_nonneg_right d43 n0.le)
  have c1 : 4096 ≤ d*(N : ℝ) := c3.trans (mul_le_mul_of_nonneg_right d31 n0.le)
  let K := ⌊d*(N : ℝ)/4⌋₊
  have Kupper : (K : ℝ) ≤ d*(N : ℝ)/4 := Nat.floor_le (by positivity)
  have Kclose : d*(N : ℝ)/4 < (K : ℝ)+1 := Nat.lt_floor_add_one _
  have Klower : d*(N : ℝ)/8 ≤ (K : ℝ) := by linarith only [Kclose, c1]
  have Kpos : (0 : ℝ) < (K : ℝ) := (by positivity : 0 < d*(N : ℝ)/8).trans_le Klower
  have cLe : d^3*(N : ℝ) ≤ d*(N : ℝ) := mul_le_mul_of_nonneg_right d31 n0.le
  refine ⟨K, Nat.cast_pos.mp Kpos, ?_, ?_, ?_⟩
  · push_cast
    linarith only [Kupper, cLe, noise, layers, deficit, c1]
  · have quotient : (N : ℝ)/(K : ℝ) ≤ 8/d := by
      apply (div_le_iff₀ Kpos).mpr
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ d0).mpr (by nlinarith only [Klower])
    have small : 8/d ≤ d^3*(N : ℝ)/128 := by
      rw [div_le_iff₀ d0]
      nlinarith only [enough]
    have tail := mul_le_mul_of_nonneg_left Klower (show 0 ≤ d^2 by positivity)
    linarith only [quotient.trans small, tail, noise, layers, c3]
  · have Ksquare := pow_le_pow_left₀ (show 0 ≤ d*(N : ℝ)/8 by positivity) Klower 2
    have cap := mul_le_mul_of_nonneg_left Ksquare d0.le
    have size : 4+3*(T : ℝ) ≤ d^3*(N : ℝ)/256 := by linarith only [c3, deficit]
    have prod := mul_le_mul_of_nonneg_right size n0.le
    push_cast
    nlinarith only [prod, cap, show 0 ≤ d^3*(N : ℝ)^2 by positivity]

end
end WeakTotalColoring.Rainbow.PartialMatching

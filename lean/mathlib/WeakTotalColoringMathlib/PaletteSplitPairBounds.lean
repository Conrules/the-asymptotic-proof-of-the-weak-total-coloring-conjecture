import WeakTotalColoringMathlib.PaletteSplitPairs
import WeakTotalColoringMathlib.ReserveMissingLoad

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))
    (parent : V → A) (active : A → Prop) (sideSize : A → Bool → ℝ)

theorem endpointCharge_sum_le_one (x : V) :
    (∑ i : Coin (G := G) (D := D), endpointCharge old regular partner i x) ≤ 1 := by
  rw [Finset.sum_eq_single (coinAt old regular partner x)]
  · unfold endpointCharge
    split <;> norm_num
  · intro i _ different
    apply if_neg
    intro hm
    exact different ((mem_readEndpoints old regular partner i x).mp hm).1.symm
  · intro h
    exact (h (Finset.mem_univ _)).elim

omit [DecidableEq V] in
theorem pairCoeff_le_of_size {r : (V × V) × Bool} (hD : 0 < D) (scale : ℝ) (hScale : 0 < scale)
    (hSize : scale ≤ 4 * sideSize (parent r.1.1) r.2) :
    pairCoeff D parent sideSize r ≤ 4 / ((D : ℝ) * scale) := by
  have hS : 0 < sideSize (parent r.1.1) r.2 := by linarith only [hSize, hScale]
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold pairCoeff
  apply (div_le_iff₀ (mul_pos hDR hS)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hDR hScale)).mpr
  rw [one_mul]
  calc
    _ ≤ (D : ℝ) * (4 * sideSize (parent r.1.1) r.2) := mul_le_mul_of_nonneg_left hSize hDR.le
    _ = _ := by ring

def parentPairMass (G : Graph V) (D : ℕ) (parent : V → A) (active : A → Prop) (parentSize : A → ℝ) (v : V) : ℝ :=
  ∑ q ∈ splitPairs G parent active v, 1 / ((D : ℝ) * parentSize (parent q.1))

/-- The old pair count controls the sum of all coordinate oscillations
of the prospective pair statistic. -/
theorem pairEntry_rowSum_le (hD : 0 < D) (parentSize : A → ℝ)
    (positive : ∀ a, active a → 0 < parentSize a)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (rowMass : ∀ v, parentPairMass G D parent active parentSize v ≤ 2) (v : V) :
    (∑ i : Coin (G := G) (D := D), pairEntry old regular partner parent active sideSize v i) ≤ 32 := by
  let pairs := splitPairs G parent active v
  let row := pairs ×ˢ (Finset.univ : Finset Bool)
  let coeff := pairCoeff D parent sideSize
  let charge := endpointCharge old regular partner
  have hCoeff (r : (V × V) × Bool) (hr : r ∈ row) : 0 ≤ coeff r ∧
      coeff r ≤ 4 * (1 / ((D : ℝ) * parentSize (parent r.1.1))) := by
    have hAct := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).2.2.2
    have hSize := largeSide _ hAct r.2
    have hPos := positive _ hAct
    have hSide : 0 < sideSize (parent r.1.1) r.2 := by linarith only [hPos,hSize]
    refine ⟨by dsimp [coeff,pairCoeff]; positivity, ?_⟩
    exact (pairCoeff_le_of_size parent sideSize hD _ hPos hSize).trans_eq (by ring)
  have hSumCoeff : (∑ r ∈ row, coeff r) ≤ 16 := by
    calc
      _ ≤ ∑ r ∈ row, 4 * (1 / ((D : ℝ) * parentSize (parent r.1.1))) :=
        Finset.sum_le_sum (fun r hr => (hCoeff r hr).2)
      _ = ∑ p ∈ pairs, 8 * (1 / ((D : ℝ) * parentSize (parent p.1))) := by
        unfold row
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro p _
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      _ = 8 * parentPairMass G D parent active parentSize v := by
        unfold parentPairMass
        rw [Finset.mul_sum]
      _ ≤ _ := by linarith only [rowMass v]
  change (∑ i : Coin (G := G) (D := D), ∑ r ∈ row, coeff r * (charge i r.1.1 + charge i r.1.2)) ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ r ∈ row, 2 * coeff r := by
      apply Finset.sum_le_sum
      intro r hr
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (hCoeff r hr).1
      have h := add_le_add (endpointCharge_sum_le_one old regular partner r.1.1)
        (endpointCharge_sum_le_one old regular partner r.1.2)
      norm_num only [one_add_one_eq_two] at h
      exact h
    _ = 2 * (∑ r ∈ row, coeff r) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith only [hSumCoeff]

end
end WeakTotalColoring.PaletteAveraging

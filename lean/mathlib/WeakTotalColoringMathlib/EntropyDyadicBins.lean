import WeakTotalColoringMathlib.EntropyWeightedScores

namespace WeakTotalColoring.EntropyReplay

open scoped Classical BigOperators
noncomputable section

universe w x
variable {Mark : Type w} {Test : Type x} [DecidableEq Mark]

abbrev DyadicBin (W : Nat) := Fin (Nat.log2 W+1)

/-- Assign a positive integer weight to its dyadic interval. Clipping
only affects weights outside the range of the catalogue. -/
def dyadicBin (W w : Nat) : DyadicBin W :=
  ⟨min (Nat.log2 w) (Nat.log2 W), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def dyadicUpper {W : Nat} (b : DyadicBin W) : Nat := 2^(b.val+1)

theorem dyadicBin_value {W w : Nat} (positive : 0 < w) (bound : w ≤ W) :
    (dyadicBin W w).val = Nat.log2 w := by
  have W0 : W ≠ 0 := (positive.trans_le bound).ne'
  exact min_eq_left ((Nat.le_log2 W0).mpr ((Nat.log2_self_le positive.ne').trans bound))

theorem dyadicBin_lower {W w : Nat} (positive : 0 < w) (bound : w ≤ W) :
    2^(dyadicBin W w).val ≤ w := by
  rw [dyadicBin_value positive bound]
  exact Nat.log2_self_le positive.ne'

theorem dyadicBin_upper {W w : Nat} (positive : 0 < w) (bound : w ≤ W) :
    w ≤ dyadicUpper (dyadicBin W w) := by
  unfold dyadicUpper
  rw [dyadicBin_value positive bound]
  exact ((Nat.log2_lt positive.ne').mp (Nat.lt_succ_self _)).le

theorem dyadicUpper_le {W : Nat} (positive : 0 < W) (b : DyadicBin W) :
    dyadicUpper b ≤ 2*W := by
  unfold dyadicUpper
  rw [pow_succ, Nat.mul_comm]
  have step : b.val ≤ Nat.log2 W := Nat.le_of_lt_succ b.isLt
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) step).trans (Nat.log2_self_le positive.ne'))

def dyadicCap {W : Nat} (L : Nat) (b : DyadicBin W) : Nat :=
  (L/(Nat.log2 W+1))/dyadicUpper b

theorem dyadicCap_sum (W L : Nat) :
    (∑ b : DyadicBin W, dyadicCap L b * dyadicUpper b) ≤ L := by
  calc
    _ ≤ ∑ _ : DyadicBin W, L/(Nat.log2 W+1) :=
      Finset.sum_le_sum fun b _ => Nat.div_mul_le_self _ _
    _ = L/(Nat.log2 W+1)*(Nat.log2 W+1) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem dyadicCap_pos {W L : Nat} (positive : 0 < W) (margin : 2*W ≤ L/(Nat.log2 W+1))
    (b : DyadicBin W) : 0 < dyadicCap L b := by
  unfold dyadicCap
  exact Nat.div_pos ((dyadicUpper_le positive b).trans margin)
    (show 0 < 2^(b.val+1) from Nat.pow_pos (by decide))

def marksInBin (all : Test → Finset Mark) (weight : Test → Mark → Nat) {W : Nat}
    (t : Test) (b : DyadicBin W) : Finset Mark :=
  (all t).filter (fun m => dyadicBin W (weight t m) = b)

omit [DecidableEq Mark] in
theorem marksInBin_weight_le (all : Test → Finset Mark) (weight : Test → Mark → Nat) {W : Nat}
    (supported : ∀ t m, m ∈ all t → 0 < weight t m ∧ weight t m ≤ W)
    (t : Test) (b : DyadicBin W) (m : Mark) (included : m ∈ marksInBin all weight t b) :
    weight t m ≤ dyadicUpper b := by
  obtain ⟨member, eq⟩ := Finset.mem_filter.mp included
  have r := supported t m member
  rw [← eq]
  exact dyadicBin_upper r.1 r.2

omit [DecidableEq Mark] in
theorem marksInBin_card_bound (all : Test → Finset Mark) (weight : Test → Mark → Nat) {W M : Nat}
    (supported : ∀ t m, m ∈ all t → 0 < weight t m ∧ weight t m ≤ W)
    (mass : ∀ t, (∑ m ∈ all t, weight t m) ≤ M) (t : Test) (b : DyadicBin W) :
    (marksInBin all weight t b).card * 2^b.val ≤ M := by
  let marks := marksInBin all weight t b
  calc
    _ = ∑ _ ∈ marks, 2^b.val := by simp [marks, Nat.mul_comm]
    _ ≤ ∑ m ∈ marks, weight t m := by
      apply Finset.sum_le_sum
      intro m included
      obtain ⟨member, eq⟩ := Finset.mem_filter.mp included
      have r := supported t m member
      rw [← eq]
      exact dyadicBin_lower r.1 r.2
    _ ≤ ∑ m ∈ all t, weight t m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := mass t

end
end WeakTotalColoring.EntropyReplay

import WeakTotalColoringMathlib.VirtualQuietJoint

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

theorem retainedToHead_mass_lower {x y : Fin n}
    (source : x ∈ crossingHeads G bits y) {q m : ℝ} (m0 : 0 ≤ m)
    (palette : ((crossingHeads G bits x).length : ℝ) ≤ q)
    (survives : ∀ i : Fin (crossingHeads G bits x).length, m ≤ meanKernel (M := M) old bits i) :
    m/q ≤ (proposalLaw bits nonempty timePositive).mass (retainedToHead old bits x y) := by
  obtain ⟨i,headAt⟩ := source_head_index bits source
  have testEq : retainedToHead (M := M) old bits x y =
      (fun outcome => (outcome x).1 = i ∧ retainedAt old bits outcome x) := by
    funext outcome
    exact propext (and_congr (headAt (outcome x)) Iff.rfl)
  rw [testEq,retainedAndIndex_mass]
  have lenPos : (0 : ℝ) < (crossingHeads G bits x).length := by exact_mod_cast nonempty x
  calc
    _ ≤ m/((crossingHeads G bits x).length : ℝ) := div_le_div_of_nonneg_left m0 lenPos palette
    _ = (1/((crossingHeads G bits x).length : ℝ))*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (survives i) (by positivity)

theorem headUsedFrom_mass_lower (y : Fin n) (S : Finset (Fin n))
    (sources : ∀ x ∈ S, x ∈ crossingHeads G bits y) {q m : ℝ} (m0 : 0 ≤ m)
    (palette : ∀ x ∈ S, ((crossingHeads G bits x).length : ℝ) ≤ q)
    (survives : ∀ x ∈ S, ∀ i : Fin (crossingHeads G bits x).length, m ≤ meanKernel (M := M) old bits i) :
    (S.card : ℝ)*(m/q) ≤ (proposalLaw bits nonempty timePositive).mass (headUsedFrom old bits S y) := by
  have eq := headUsedFrom_mass_split old bits nonempty timePositive (fun _ => True) S y
  simp only [true_and] at eq
  rw [eq]
  calc
    _ = ∑ _x ∈ S, m/q := by simp
    _ ≤ _ := Finset.sum_le_sum fun x hx => retainedToHead_mass_lower old bits nonempty timePositive
      (sources x hx) m0 (palette x hx) (survives x hx)

theorem retentionLimit_ge_three_sevenths : (3/7 : ℝ) ≤ retentionLimit := by
  have lower := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
  have h : (7 : ℝ) ≤ Real.exp 2 := by norm_num [Finset.sum_range_succ] at lower ⊢; exact lower
  have upper : Real.exp (-2) ≤ (1/7 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ)<7)).mpr h
  unfold retentionLimit
  linarith only [upper]

theorem meanKernel_ge_twenty_one_fiftieths (regular : G.Regular D) {E : ℝ}
    (balance : CutBalance old bits E) (largeD : 8 ≤ D) (largeM : 4 ≤ M)
    (E0 : 0 ≤ E) (smallE : E ≤ (D : ℝ)/4)
    (smallError : 20*E/D+66/(D : ℝ)+10/(M : ℝ) ≤ 1/125)
    {x : Fin n} (i : Fin (crossingHeads G bits x).length) :
    (21/50 : ℝ) ≤ meanKernel (M := M) old bits i := by
  have approx := (abs_le.mp (meanKernel_error (M := M) old bits regular balance largeD largeM E0 smallE i)).1
  linarith only [approx,retentionLimit_ge_three_sevenths,smallError]

end
end WeakTotalColoring.VirtualColoring

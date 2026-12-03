import Mathlib.Analysis.Real.Sqrt
import WeakTotalColoringMathlib.OccupancyPotential

namespace WeakTotalColoring.AbsentColorPotential

open RealFiniteProbability
open scoped Classical BigOperators

noncomputable section

def avg (p : Bool → ℝ) : ℝ := (p false + p true) / 2

def fairCoin : RealFiniteProbability Bool := bernoulli (1 / 2) (by norm_num) (by norm_num)

theorem fairCoin_expectation (f : Bool → ℝ) : fairCoin.expectation f = avg f := by
  simp [fairCoin, bernoulli, expectation, weightedSum, avg]
  ring

/-- Two leaves can read the same fair bit. Their expected square-root
factor is at most the old factor by two-term Cauchy–Schwarz. A missing
second leaf can be represented by `q = 0`. -/
theorem pair_expectation_le (p q : Bool → ℝ) (hp : ∀ b, p b ≤ 1) (hq : ∀ b, q b ≤ 1) :
    fairCoin.expectation (fun b => Real.sqrt (1 - p b) * Real.sqrt (1 - q b)) ≤
      Real.sqrt (1 - avg p) * Real.sqrt (1 - avg q) := by
  rw [fairCoin_expectation]
  let a := Real.sqrt (1 - p false)
  let b := Real.sqrt (1 - p true)
  let c := Real.sqrt (1 - q false)
  let d := Real.sqrt (1 - q true)
  have aSq : a ^ 2 = 1 - p false := Real.sq_sqrt (sub_nonneg.mpr (hp false))
  have bSq : b ^ 2 = 1 - p true := Real.sq_sqrt (sub_nonneg.mpr (hp true))
  have cSq : c ^ 2 = 1 - q false := Real.sq_sqrt (sub_nonneg.mpr (hq false))
  have dSq : d ^ 2 = 1 - q true := Real.sq_sqrt (sub_nonneg.mpr (hq true))
  have pAvg : 0 ≤ 1 - avg p := by unfold avg; linarith [hp false, hp true]
  have qAvg : 0 ≤ 1 - avg q := by unfold avg; linarith [hq false, hq true]
  change (a * c + b * d) / 2 ≤ _
  apply (sq_le_sq₀ (by dsimp [a, b, c, d]; positivity) (by positivity)).mp
  calc
    _ ≤ ((a ^ 2 + b ^ 2) / 2) * ((c ^ 2 + d ^ 2) / 2) := by
      nlinarith [sq_nonneg (a * d - b * c)]
    _ = _ := by
      rw [aSq, bSq, cSq, dSq, mul_pow, Real.sq_sqrt pAvg, Real.sq_sqrt qAvg]
      unfold avg
      ring

/-- Distinct sampled bits are independent, even when each affects two
leaves. The per-color absence potential is conditionally nonincreasing. -/
theorem grouped_expectation_le {n : Nat} (p q : Fin n → Bool → ℝ)
    (hp : ∀ i b, p i b ≤ 1) (hq : ∀ i b, q i b ≤ 1) :
    (independentTrials (fun _ : Fin n => fairCoin)).expectation
      (fun bits => ∏ i, Real.sqrt (1 - p i (bits i)) * Real.sqrt (1 - q i (bits i))) ≤
        ∏ i, Real.sqrt (1 - avg (p i)) * Real.sqrt (1 - avg (q i)) := by
  let f i b := Real.sqrt (1 - p i b) * Real.sqrt (1 - q i b)
  change (independentTrials (fun _ : Fin n => fairCoin)).expectation (fun bits => ∏ i, f i (bits i)) ≤ _
  rw [expectation_product_independentTrials]
  apply Finset.prod_le_prod
  · intro i _
    apply fairCoin.expectation_nonneg
    intro row _ _
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact fun i _ => pair_expectation_le (p i) (q i) (hp i) (hq i)

universe u v

variable {A : Type u} {C : Type v} [Fintype A] [Fintype C]

/-- Summing the per-color bounds preserves the conditional
supermartingale inequality for the full absence test. -/
theorem grouped_total_expectation_le {n : Nat} (p q : C → Fin n → Bool → ℝ)
    (hp : ∀ c i b, p c i b ≤ 1) (hq : ∀ c i b, q c i b ≤ 1) :
    (independentTrials (fun _ : Fin n => fairCoin)).expectation
      (fun bits => ∑ c, ∏ i, Real.sqrt (1 - p c i (bits i)) * Real.sqrt (1 - q c i (bits i))) ≤
        ∑ c, ∏ i, Real.sqrt (1 - avg (p c i)) * Real.sqrt (1 - avg (q c i)) := by
  rw [OccupancyPotential.expectation_sum]
  exact Finset.sum_le_sum fun c _ => grouped_expectation_le (p c) (q c) (hp c) (hq c)

/-- Number of absent colors at the terminal stage, extended to arbitrary
probability vectors by square-root factors. -/
def potential (p : C → A → ℝ) : ℝ := ∑ c, ∏ y, Real.sqrt (1 - p c y)

theorem potential_indicator (color : A → C) :
    potential (fun c y => if color y = c then 1 else 0) =
      ((Finset.univ.filter fun c : C => ∀ y, color y ≠ c).card : ℝ) := by
  classical
  unfold potential
  have count : ((Finset.univ.filter fun c : C => ∀ y, color y ≠ c).card : ℝ) =
      ∑ c ∈ (Finset.univ.filter fun c : C => ∀ y, color y ≠ c), (1 : ℝ) := by simp
  rw [count, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases absent : ∀ y, color y ≠ c
  · rw [if_pos absent]
    exact Finset.prod_eq_one fun y _ => by simp [absent y]
  · rw [if_neg absent]
    obtain ⟨y, hy⟩ := not_forall.mp absent
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [not_ne_iff.mp hy])

theorem abs_sqrt_factor_sub_le {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : |Real.sqrt (1 - p) - Real.sqrt (1 - q)| ≤ p + q := by
  have below (r : ℝ) (h : 0 ≤ r) : Real.sqrt (1 - r) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (sub_le_self 1 h)
  have above (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) : 1 - r ≤ Real.sqrt (1 - r) := by
    have hn := sub_nonneg.mpr h'
    apply (Real.le_sqrt hn hn).mpr
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 h) hn
  exact abs_le.mpr ⟨by linarith [above p hp hp', below q hq], by linarith [below p hp, above q hq hq']⟩

omit [Fintype A] in
private theorem abs_prod_sub_le (s : Finset A) (f g : A → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hf' : ∀ i, f i ≤ 1) (hg' : ∀ i, g i ≤ 1) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ i ∈ s, f i
    set Q := ∏ i ∈ s, g i
    have hn : 0 ≤ P := Finset.prod_nonneg fun i _ => hf i
    have hP : P ≤ 1 := Finset.prod_le_one (fun i _ => hf i) (fun i _ => hf' i)
    calc
      _ = |(f a - g a) * P + g a * (P - Q)| := by congr 1; ring
      _ ≤ |(f a - g a) * P| + |g a * (P - Q)| := abs_add_le _ _
      _ ≤ |f a - g a| + |P - Q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (hg a)]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hP)
          (mul_le_of_le_one_left (abs_nonneg _) (hg' a))
      _ ≤ _ := add_le_add_right ih _

/-- A change on a set of leaves changes the whole potential by at most
two per changed leaf. In a Kempe round the set has at most two leaves. -/
theorem abs_potential_sub_le (p q : C → A → ℝ) (changed : Finset A)
    (hp : ∀ c y, 0 ≤ p c y) (hq : ∀ c y, 0 ≤ q c y)
    (hp' : ∀ c y, p c y ≤ 1) (hq' : ∀ c y, q c y ≤ 1)
    (hpSum : ∀ y, (∑ c, p c y) ≤ 1) (hqSum : ∀ y, (∑ c, q c y) ≤ 1)
    (agree : ∀ c y, y ∉ changed → p c y = q c y) : |potential p - potential q| ≤ 2 * changed.card := by
  let f (c : C) (y : A) := Real.sqrt (1 - p c y)
  let g (c : C) (y : A) := Real.sqrt (1 - q c y)
  have perColor (c : C) : |(∏ y, f c y) - (∏ y, g c y)| ≤ ∑ y ∈ changed, (p c y + q c y) := by
    calc
      _ ≤ ∑ y, |f c y - g c y| := abs_prod_sub_le Finset.univ (f c) (g c)
        (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
        (fun y => by simpa only [f, Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self 1 (hp c y)))
        (fun y => by simpa only [g, Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self 1 (hq c y)))
      _ = ∑ y ∈ changed, |f c y - g c y| := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ notIn
        simp [f, g, agree c y notIn]
      _ ≤ _ := Finset.sum_le_sum fun y _ => abs_sqrt_factor_sub_le (hp c y) (hp' c y) (hq c y) (hq' c y)
  change |(∑ c, ∏ y, f c y) - (∑ c, ∏ y, g c y)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, |(∏ y, f c y) - (∏ y, g c y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, ∑ y ∈ changed, (p c y + q c y) := Finset.sum_le_sum fun c _ => perColor c
    _ ≤ ∑ _ ∈ changed, (2 : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      rw [Finset.sum_add_distrib]
      linarith only [hpSum y, hqSum y]
    _ = _ := by simp [mul_comm]

end

end WeakTotalColoring.AbsentColorPotential

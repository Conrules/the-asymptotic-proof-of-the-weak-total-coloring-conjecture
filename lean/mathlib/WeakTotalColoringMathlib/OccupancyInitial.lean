import Mathlib.Data.Nat.Choose.Sum
import WeakTotalColoringMathlib.OccupancyRows

namespace WeakTotalColoring.OccupancyPotential

open scoped Classical BigOperators

noncomputable section

universe u

/-- The exact occupancy share when all leaves have the same probability. -/
def uniformMoment (p : ℝ) (n offset : Nat) : ℝ :=
  rowMoment (fun _ : Nat => p) (Finset.range n) offset

theorem uniformMoment_succ (p : ℝ) (n k : Nat) :
    uniformMoment p (n + 1) k = (1 - p) * uniformMoment p n k + p * uniformMoment p n (k + 1) := by
  let : DecidableEq Nat := Classical.decEq _
  have nextRange : Finset.range (n + 1) = insert n (Finset.range n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  unfold uniformMoment
  rw [nextRange]
  exact rowMoment_insert (fun _ : Nat => p) (Finset.range n) k (by simp)

theorem rowMoment_const_eq_uniform {A : Type u} (row : Finset A) (p : ℝ) (k : Nat) :
    rowMoment (fun _ => p) row k = uniformMoment p row.card k := by
  induction row using Finset.induction_on generalizing k with
  | empty => simp [uniformMoment, rowMoment]
  | @insert a row ha ih =>
    rw [rowMoment_insert _ _ _ ha, Finset.card_insert_of_notMem ha, uniformMoment_succ, ih, ih]

theorem uniformMoment_binomial (p : ℝ) (n : Nat) : uniformMoment p n 0 =
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j) / (j + 1)) := by
  let : DecidableEq Nat := Classical.decEq _
  simp only [uniformMoment, rowMoment, Nat.cast_zero, zero_add, Finset.prod_const]
  rw [Finset.sum_powerset, Finset.card_range]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _ ∈ (Finset.range n).powersetCard j, p ^ j * (1 - p) ^ (n - j) / (j + 1) := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp hs
      rw [Finset.card_sdiff_of_subset sub, Finset.card_range, size]
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]

/-- Exact binomial integral identity for a uniform row. -/
theorem uniformMoment_scaled (p : ℝ) (n : Nat) :
    ((n : ℝ) + 1) * p * uniformMoment p n 0 = 1 - (1 - p) ^ (n + 1) := by
  rw [uniformMoment_binomial, Finset.mul_sum]
  let term (j : Nat) := p ^ j * (1 - p) ^ (n + 1 - j) * ((n + 1).choose j : ℝ)
  have each (j : Nat) : ((n : ℝ) + 1) * p *
      ((n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j) / ((j : ℝ) + 1))) = term (j + 1) := by
    have count : ((n : ℝ) + 1) * (n.choose j : ℝ) = ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    have jPos : 0 < (j : ℝ) + 1 := by positivity
    dsimp [term]
    rw [pow_succ p, Nat.add_sub_add_right]
    calc
      _ = (((n : ℝ) + 1) * (n.choose j : ℝ)) * (p ^ j * p * (1 - p) ^ (n - j) / ((j : ℝ) + 1)) := by ring
      _ = _ := by rw [count]; field_simp [jPos.ne']
  simp only [each]
  have full : (∑ j ∈ Finset.range (n + 2), term j) = 1 := by
    rw [show n + 2 = n + 1 + 1 from by omega, ← add_pow p (1 - p) (n + 1)]
    simp
  rw [Finset.sum_range_succ'] at full
  have termZero : term 0 = (1 - p) ^ (n + 1) := by simp [term]
  linarith

private def fall (p : ℝ) (n k : Nat) : ℝ := uniformMoment p n k - uniformMoment p n (k + 1)

private theorem fall_range (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : Nat) :
    0 ≤ fall p n k ∧ fall p n k ≤ 1 / 2 := by
  unfold fall uniformMoment
  exact ⟨sub_nonneg.mpr (rowMoment_offset_le _ _ (fun _ => hp) (fun _ => hp') (Nat.le_succ _)),
    rowMoment_offset_fall_le_half _ _ _ (fun _ => hp) (fun _ => hp')⟩

private theorem fall_antitone (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : Nat) :
    Antitone (fun n => fall p n k) := by
  apply antitone_nat_of_succ_le
  intro n
  have hOffset : fall p n (k + 1) ≤ fall p n k := by
    unfold fall uniformMoment
    exact rowMoment_offset_fall_antitone _ _ (fun _ => hp) (fun _ => hp') (Nat.le_succ _)
  calc
    fall p (n + 1) k = (1 - p) * fall p n k + p * fall p n (k + 1) := by
      unfold fall
      rw [uniformMoment_succ, uniformMoment_succ]
      ring
    _ ≤ (1 - p) * fall p n k + p * fall p n k :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hOffset hp)
    _ = _ := by ring

/-- The uniform occupancy sequence is discretely convex. Its forward
supporting line at `N` gives a finite Jensen bound on row sizes. -/
theorem uniformMoment_supporting_line (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (N n : Nat) :
    uniformMoment p N 0 - ((n : ℝ) - N) * (p * fall p N 0) ≤ uniformMoment p n 0 := by
  let slope := p * fall p N 0
  let value (j : Nat) := uniformMoment p j 0 + (j : ℝ) * slope
  have step (j : Nat) : value (j + 1) - value j = slope - p * fall p j 0 := by
    unfold value fall
    rw [uniformMoment_succ]
    simp only [Nat.cast_add, Nat.cast_one, zero_add]
    ring
  have hUp : Monotone (fun d : Nat => value (N + d)) := by
    apply monotone_nat_of_le_succ
    intro d
    change value (N + d) ≤ value ((N + d) + 1)
    have h := mul_le_mul_of_nonneg_left (fall_antitone p hp hp' 0 (Nat.le_add_right N d)) hp
    linarith [step (N + d)]
  have hDown : Antitone (fun d : Nat => value (min d N)) := by
    apply antitone_nat_of_succ_le
    intro d
    by_cases h : d < N
    · simp only [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
      have hd := mul_le_mul_of_nonneg_left (fall_antitone p hp hp' 0 h.le) hp
      linarith [step d]
    · simp only [min_eq_right (Nat.le_of_not_gt h), min_eq_right ((Nat.le_of_not_gt h).trans (Nat.le_succ _)), le_rfl]
  have best : value N ≤ value n := by
    by_cases h : N ≤ n
    · have up := hUp (Nat.zero_le (n - N))
      simpa only [Nat.add_zero, Nat.add_sub_of_le h] using up
    · have down := hDown (Nat.le_of_not_ge h)
      simpa only [min_self, min_eq_left (Nat.le_of_not_ge h)] using down
  unfold value at best
  change uniformMoment p N 0 - ((n : ℝ) - N) * slope ≤ uniformMoment p n 0
  linarith

private theorem exp_neg_one_le : Real.exp (-1) ≤ 0.36788 := by
  have expLower : 1 / (0.36788 : ℝ) ≤ Real.exp 1 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 11)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by simpa [one_div] using expLower)

private theorem uniformMoment_reference_lower (N : Nat) (large : 10 ^ 6 ≤ N) :
    0.632119 ≤ uniformMoment (1 / (N : ℝ)) N 0 := by
  let q := 1 / (N : ℝ)
  have Npositive : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have Nlarge : (10 : ℝ) ^ 6 ≤ N := by exact_mod_cast large
  have qNonneg : 0 ≤ q := by positivity
  have qUpper : q ≤ 1 / (10 : ℝ) ^ 6 := one_div_le_one_div_of_le (by norm_num) Nlarge
  have qLe : q ≤ 1 := by linarith
  have product : (N : ℝ) * q = 1 := by dsimp [q]; field_simp
  have power : (1 - q) ^ (N + 1) ≤ Real.exp (-1) := by
    calc
      _ ≤ Real.exp (-q) ^ (N + 1) :=
        pow_le_pow_left₀ (sub_nonneg.mpr qLe) (by linarith [Real.add_one_le_exp (-q)]) _
      _ = Real.exp ((↑(N + 1) : ℝ) * (-q)) := (Real.exp_nat_mul (-q) (N + 1)).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
  have scale := uniformMoment_scaled q N
  have rhs : (0.63212 : ℝ) ≤ ((N : ℝ) + 1) * q * uniformMoment q N 0 := by
    rw [scale]
    linarith [power.trans exp_neg_one_le]
  have base : ((N : ℝ) + 1) * q * 0.632119 ≤ 0.63212 := by
    calc
      _ = (1 + q) * 0.632119 := by rw [add_mul, product, one_mul]
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left (base.trans rhs) (by positivity)

/-- The manuscript's initial (F_0) bound from the per-leaf probability
cap and mean row-size bound, by a finite discrete supporting line. -/
theorem initial_average_ge {A T : Type u} (centers : Finset T) (row : T → Finset A)
    (p : A → ℝ) (N : Nat) (large : 10 ^ 6 ≤ N) (nonneg : ∀ y, 0 ≤ p y)
    (cap : ∀ y, p y ≤ (1 + 1 / 100000 : ℝ) / N)
    (rowSize : (∑ v ∈ centers, ((row v).card : ℝ)) ≤ (1 + 1 / 100000 : ℝ) * N * centers.card) :
    0.63210 * centers.card ≤ ∑ v ∈ centers, rowMoment p (row v) 0 := by
  let eps : ℝ := 1 / 100000
  let q := 1 / (N : ℝ)
  let q' := (1 + eps) * q
  let σ := q * fall q N 0
  let d : ℝ := centers.card
  let m : ℝ := ∑ v ∈ centers, ((row v).card : ℝ)
  have Npos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have Nlarge : (10 : ℝ) ^ 6 ≤ N := by exact_mod_cast large
  have eps0 : 0 ≤ eps := by positivity
  have q0 : 0 ≤ q := by positivity
  have qUpper : q ≤ 1 / (10 : ℝ) ^ 6 := one_div_le_one_div_of_le (by norm_num) Nlarge
  have qOne : q ≤ 1 := by linarith
  have q'One : q' ≤ 1 := by dsimp [q', eps]; linarith
  have qLess : q ≤ q' := by dsimp [q']; nlinarith
  have qN : q * (N : ℝ) = 1 := by dsimp [q]; field_simp
  have σ0 : 0 ≤ σ := mul_nonneg q0 (fall_range q q0 qOne N 0).1
  have σCap : σ ≤ q / 2 := by
    exact (mul_le_mul_of_nonneg_left (fall_range q q0 qOne N 0).2 q0).trans (by ring_nf; rfl)
  have hRow (v : T) : uniformMoment q N 0 - (((row v).card : ℝ) - N) * σ - ((row v).card : ℝ) * (eps * q) ≤
      rowMoment p (row v) 0 := by
    have compare : ∀ y, p y ≤ q' := fun y => by simpa [q', q, eps, div_eq_mul_inv] using cap y
    have bound := rowMoment_antitone p (fun _ => q') (row v) 0 nonneg (fun _ => q'One) compare
    have perturb := (le_abs_self (rowMoment (fun _ => q) (row v) 0 - rowMoment (fun _ => q') (row v) 0)).trans
      (abs_rowMoment_sub_le (fun _ => q) (fun _ => q') (row v) 0
        (fun _ => q0) (fun _ => q0.trans qLess) (fun _ => qOne) (fun _ => q'One))
    have error : |q - q'| = eps * q := by rw [abs_of_nonpos (sub_nonpos.mpr qLess)]; dsimp [q']; ring
    have supporting := uniformMoment_supporting_line q q0 qOne N (row v).card
    simp only [rowMoment_const_eq_uniform] at bound perturb
    simp only [error, Finset.sum_const, nsmul_eq_mul] at perturb
    change uniformMoment q N 0 - (((row v).card : ℝ) - N) * σ ≤ uniformMoment q (row v).card 0 at supporting
    linarith
  have aggregate : d * uniformMoment q N 0 - (m - d * N) * σ - m * (eps * q) ≤
      ∑ v ∈ centers, rowMoment p (row v) 0 := by
    calc
      _ = ∑ v ∈ centers, (uniformMoment q N 0 - (((row v).card : ℝ) - N) * σ - ((row v).card : ℝ) * (eps * q)) := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, d, m]
      _ ≤ _ := Finset.sum_le_sum fun v _ => hRow v
  have d0 : 0 ≤ d := by positivity
  have hSize : m ≤ (1 + eps) * N * d := rowSize
  have lossSize : (m - d * N) * σ ≤ eps * d / 2 := by
    calc
      _ ≤ (eps * N * d) * σ := mul_le_mul_of_nonneg_right (by linarith) σ0
      _ ≤ (eps * N * d) * (q / 2) := mul_le_mul_of_nonneg_left σCap (by positivity)
      _ = _ := by calc
        _ = eps * d / 2 * (q * N) := by ring
        _ = _ := by rw [qN, mul_one]
  have lossProbability : m * (eps * q) ≤ (1 + eps) * eps * d := by
    calc
      _ ≤ ((1 + eps) * N * d) * (eps * q) := mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = _ := by calc
        _ = ((1 + eps) * eps * d) * (q * N) := by ring
        _ = _ := by rw [qN, mul_one]
  have base := mul_le_mul_of_nonneg_left (uniformMoment_reference_lower N large) d0
  change d * 0.632119 ≤ d * uniformMoment q N 0 at base
  change (0.63210 : ℝ) * d ≤ _
  dsimp only [eps] at aggregate lossSize lossProbability
  nlinarith only [aggregate, lossSize, lossProbability, base, d0]

end

end WeakTotalColoring.OccupancyPotential

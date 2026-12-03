import WeakTotalColoringMathlib.AbsentColorPotential
import WeakTotalColoringMathlib.KempeOccupancy

namespace WeakTotalColoring.KempeAbsence

open RealFiniteProbability AbsentColorPotential GraphFinsets
open scoped Classical BigOperators

noncomputable section

universe u

private theorem expectation_small_product {A : Type u} (s : Finset A) (small : s.card ≤ 2)
    (f : A → Bool → ℝ) (leOne : ∀ i b, f i b ≤ 1) :
    fairCoin.expectation (fun bit => ∏ i ∈ s, Real.sqrt (1 - f i bit)) ≤
      ∏ i ∈ s, Real.sqrt (1 - avg (f i)) := by
  have sizes : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases sizes with h₀ | h₁ | h₂
  · rw [Finset.card_eq_zero.mp h₀]
    simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h₁
    have single := pair_expectation_le (f i) (fun _ => 0) (leOne i) (fun _ => zero_le_one)
    simpa [avg] using single
  · obtain ⟨i, j, different, rfl⟩ := Finset.card_eq_two.mp h₂
    simp only [Finset.prod_insert (show i ∉ ({j} : Finset A) by simpa using different), Finset.prod_singleton]
    exact pair_expectation_le (f i) (f j) (leOne i) (leOne j)

private theorem expectation_product_with_fixed {A : Type u} (s : Finset A) (moves : A → Prop)
    [DecidablePred moves]
    (small : (s.filter moves).card ≤ 2) (f : A → Bool → ℝ) (leOne : ∀ i b, f i b ≤ 1)
    (fixed : ∀ i, ¬ moves i → f i true = f i false) :
    fairCoin.expectation (fun bit => ∏ i ∈ s, Real.sqrt (1 - f i bit)) ≤
      ∏ i ∈ s, Real.sqrt (1 - avg (f i)) := by
  let off := s.filter (fun i => ¬ moves i)
  let on := s.filter moves
  let constantTerm := ∏ i ∈ off, Real.sqrt (1 - f i false)
  have constNonneg : 0 ≤ constantTerm := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have factor (bit : Bool) : (∏ i ∈ s, Real.sqrt (1 - f i bit)) =
      constantTerm * ∏ i ∈ on, Real.sqrt (1 - f i bit) := by
    have split : (∏ i ∈ off, Real.sqrt (1 - f i bit)) * ∏ i ∈ on, Real.sqrt (1 - f i bit) =
        ∏ i ∈ s, Real.sqrt (1 - f i bit) := by
      rw [mul_comm]
      exact Finset.prod_filter_mul_prod_filter_not s moves _
    rw [← split]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    cases bit with
    | false => rfl
    | true => rw [fixed i (Finset.mem_filter.mp hi).2]
  rw [funext factor, expectation_mul]
  calc
    _ ≤ constantTerm * ∏ i ∈ on, Real.sqrt (1 - avg (f i)) :=
      mul_le_mul_of_nonneg_left (expectation_small_product on small f leOne) constNonneg
    _ = _ := by
      rw [← Finset.prod_filter_mul_prod_filter_not s moves (fun i => Real.sqrt (1 - avg (f i))), mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      unfold avg
      rw [fixed i (Finset.mem_filter.mp hi).2]
      ring_nf

private theorem trial_expectation_eq (f : Bool → ℝ) :
    RandomCut.fairBit.toReal.expectation f = fairCoin.expectation f := by
  rw [fairCoin_expectation]
  unfold RandomCut.fairBit
  rw [FiniteProbability.expectation_toReal_bernoulli]
  norm_num [avg]
  ring

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

/-- The absence statistic at a star, before assigning its final missing colors. -/
def potential (p : Fin (D + 1) → V → ℝ) (v : V) : ℝ :=
  ∑ c, ∏ y ∈ neighbors G v, Real.sqrt (1 - p c y)

theorem potential_terminal (missing : V → Fin (D + 1)) (v : V) :
    potential (G := G) (fun c y => if missing y = c then 1 else 0) v =
      ((Finset.univ \ (neighbors G v).image missing).card : ℝ) := by
  have count : ((Finset.univ \ (neighbors G v).image missing).card : ℝ) =
      ∑ c, if c ∈ (neighbors G v).image missing then 0 else 1 := by
    have eq : (Finset.univ.filter fun c => c ∉ (neighbors G v).image missing) =
        Finset.univ \ (neighbors G v).image missing := by ext c; simp
    have same (c : Fin (D + 1)) : (if c ∈ (neighbors G v).image missing then (0 : ℝ) else 1) =
        if c ∉ (neighbors G v).image missing then 1 else 0 := by
      split <;> simp_all
    simp only [same, ← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [potential, count]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c ∈ (neighbors G v).image missing
  · rw [if_pos h]
    obtain ⟨y, hy, hit⟩ := Finset.mem_image.mp h
    exact Finset.prod_eq_zero hy (by simp [hit])
  · rw [if_neg h]
    apply Finset.prod_eq_one
    intro y hy
    have away : missing y ≠ c := fun he => h (Finset.mem_image.mpr ⟨y, hy, he⟩)
    simp [away]

/-- The absence test after the actual simultaneous Kempe round has
conditional mean at most its preceding value. -/
theorem expectation_after_le_before (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → Fin (D + 1) → ℝ) (leOne : ∀ c b, future c b ≤ 1) (v : V) :
    (KempeRound.law G (D + 1)).toReal.expectation (fun bits => potential (G := G)
      (fun c y => future c ((KempeRound.recolor old partner involutive bits).missingColor regular y)) v) ≤
      potential (G := G) (fun c => KempeOccupancy.preceding old regular partner (future c)) v := by
  let draw := fun _ : MixingPotentials.Coin G D => RandomCut.fairBit.toReal
  let key := KempeDeactivation.key old regular partner
  let moves := KempeDeactivation.moves old regular partner
  let f := fun c => KempeOccupancy.trialValue old regular partner (future c)
  let row := neighbors G v
  have recolor (bits : MixingPotentials.Coin G D → Bool) (c : Fin (D + 1)) (y : V) :
      future c ((KempeRound.recolor old partner involutive bits).missingColor regular y) = f c y (bits (key y)) := by
    rw [KempeRound.recolor_missingColor]
    rfl
  simp only [potential, recolor, KempeRound.law, RandomCut.law]
  rw [FiniteProbability.expectation_toReal_independentTrials, OccupancyPotential.expectation_sum]
  apply Finset.sum_le_sum
  intro c _
  let factor (i : MixingPotentials.Coin G D) (bit : Bool) :=
    ∏ y ∈ row.filter (fun y => key y = i), Real.sqrt (1 - f c y bit)
  change (independentTrials draw).expectation (fun bits => ∏ y ∈ row, Real.sqrt (1 - f c y (bits (key y)))) ≤ _
  calc
    _ = (independentTrials draw).expectation (fun bits => ∏ i, factor i (bits i)) := by
      apply congrArg ((independentTrials draw).expectation)
      funext bits
      rw [← Finset.prod_fiberwise row key]
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro y hy
      rw [(Finset.mem_filter.mp hy).2]
    _ = ∏ i, (draw i).expectation (factor i) := expectation_product_independentTrials draw factor
    _ ≤ ∏ i, ∏ y ∈ row.filter (fun y => key y = i), Real.sqrt (1 - avg (f c y)) := by
      apply Finset.prod_le_prod
      · intro i _
        exact (draw i).expectation_nonneg _ (fun row _ _ => Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
      · intro i _
        have small : (((row.filter fun y => key y = i).filter moves).card) ≤ 2 := by
          have sub : ((row.filter fun y => key y = i).filter moves) ⊆
              (MixingPotentials.endpoints old regular partner i).toFinset := by
            intro y hy
            obtain ⟨atRow, hyMove⟩ := Finset.mem_filter.mp hy
            exact List.mem_toFinset.mpr ((MixingPotentials.mem_endpoints old regular partner).mpr
              ⟨(Finset.mem_filter.mp atRow).2, hyMove⟩)
          exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans
            (MixingPotentials.endpoints_length_le_two old regular partner involutive i))
        change RandomCut.fairBit.toReal.expectation (factor i) ≤ _
        rw [trial_expectation_eq]
        exact expectation_product_with_fixed _ moves small (f c)
          (fun _ _ => leOne c _) (fun y fixed => by
            have eq : partner (KempeDeactivation.missing old regular y) = KempeDeactivation.missing old regular y :=
              not_ne_iff.mp fixed
            simp [f, KempeOccupancy.trialValue, eq])
    _ = _ := Finset.prod_fiberwise row key _

end

end WeakTotalColoring.KempeAbsence

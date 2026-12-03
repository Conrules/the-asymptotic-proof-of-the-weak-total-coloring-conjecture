import WeakTotalColoringMathlib.FiniteDyadicConcentration
import WeakTotalColoringMathlib.WithinGroupAbsenceTails
import WeakTotalColoringMathlib.WithinGroupColumns

namespace WeakTotalColoring.OldColoringBasic

open DyadicLayers KempeDeactivation KempeOccupancy
open scoped Classical BigOperators

noncomputable section

universe u
variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

private abbrev Test (V : Type u) (D : Nat) := (V × Vector D) ⊕ (V × Vector D)

private def pairOf (t : Test V D) : V × Vector D := t.elim id id

private theorem revealedMean_no_parameters {m : Nat} (statistic : (Fin m → Bool) → ℝ) (bits : Fin m → Bool) :
    revealedMean (fun _ : Fin m => RandomCut.fairBit) ∅ statistic bits = (RandomCut.law m).toReal.expectation statistic := by
  unfold revealedMean RandomCut.law
  apply congrArg ((FiniteProbability.independentTrials fun _ : Fin m => RandomCut.fairBit).toReal.expectation)
  funext input
  have identity : splice ∅ bits input = input := by funext i; simp [splice]
  rw [identity]

set_option maxHeartbeats 800000 in
/-- Jointly enforce the `W` and `F` rows and all absence tests in a
single actual within-group Kempe round. -/
theorem exists_tested_round (positive : 0 < D) (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → Vector D) (range : ∀ c b, 0 ≤ future c b ∧ future c b ≤ 1)
    (simplex : ∀ b, (∑ c, future c b) ≤ 1) (active : V → Finset V)
    (neighbor : ∀ v x, x ∈ active v → G.Adj v x)
    (D₂ j : Nat) (codegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (priorW : ∀ r ∈ reachableRows old regular partner future,
      codegreePotential G (preceding old regular partner r.2) r.1 ≤ 1.001 * D)
    (entryCap : ∀ r ∈ reachableRows old regular partner future, ∀ coin,
      coinWeight old regular partner r.2 r.1 coin / D ≤ roundWidth j)
    (column : ∀ coin, ∑ r ∈ reachableRows old regular partner future,
      coinWeight old regular partner r.2 r.1 coin / D ≤ 50)
    (rate : (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ (D : ℝ) / (2 * 10 ^ 18))
    (budget : (2 : ℝ) * D * (1 / (D : ℝ) ^ 12) ≤ (roundWidth j) ^ 2 / 4) :
    ∃ bits : MixingPotentials.Coin G D → Bool,
      let after := KempeRound.recolor old partner involutive bits
      (∀ r ∈ reachableRows old regular partner future,
        codegreePotential G (fun y => r.2 (after.missingColor regular y)) r.1 ≤
          codegreePotential G (preceding old regular partner r.2) r.1 + roundError j * D ∧
        potential G active (preceding old regular partner r.2) r.1 ≤
          potential G (kept old regular partner active) (fun y => r.2 (after.missingColor regular y)) r.1 +
            roundError j * D + D₂) ∧
      (∀ v, KempeAbsence.potential (G := G) (fun c y => future c (after.missingColor regular y)) v ≤
        KempeAbsence.potential (G := G) (fun c => preceding old regular partner (future c)) v + KempeAbsence.tolerance D) := by
  let baseRows := reachableRows old regular partner future
  let rows : Finset (Test V D) := baseRows.disjSum baseRows
  let prob (f : Vector D) (bits : MixingPotentials.Coin G D → Bool) (y : V) :=
    trialValue old regular partner f y (bits (key old regular partner y))
  let rawW (r : V × Vector D) (bits : MixingPotentials.Coin G D → Bool) := codegreePotential G (prob r.2 bits) r.1
  let rawF (r : V × Vector D) (bits : MixingPotentials.Coin G D → Bool) := potential G
    (kept old regular partner active) (prob r.2 bits) r.1
  let stat : Test V D → (MixingPotentials.Coin G D → Bool) → ℝ :=
    Sum.elim (fun r bits => rawW r bits / D) (fun r bits => rawF r bits / D)
  let entry (r : Test V D) (i : MixingPotentials.Coin G D) :=
    coinWeight old regular partner (pairOf r).2 (pairOf r).1 i / D
  let law := KempeRound.law G (D + 1)
  let aux := G.vertices.toFinset.filter (fun v => (KempeAbsence.reads old regular partner v).Nonempty)
  let weight : ℝ := 1 / (D : ℝ) ^ 12
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr positive
  have weightNonneg : 0 ≤ weight := by dsimp [weight]; positivity
  have member (r : Test V D) (hr : r ∈ rows) : pairOf r ∈ baseRows := by
    cases r <;> simpa [rows, pairOf] using hr
  have unit (r : V × Vector D) (hr : r ∈ baseRows) : ∀ b, 0 ≤ r.2 b ∧ r.2 b ≤ 1 := by
    obtain ⟨c, hc, _⟩ := (mem_reachableRows old regular partner future r.1 r.2).mp hr
    exact hc ▸ range c
  have changeBound (r : Test V D) (hr : r ∈ rows) (i : MixingPotentials.Coin G D)
      (a b : MixingPotentials.Coin G D → Bool) (agree : ∀ q ≠ i, a q = b q) :
      stat r a ≤ stat r b + entry r i := by
    have effect : ∀ {s t w : ℝ}, |s - t| ≤ w → s / D ≤ t / D + w / D := by
      intro s t w h
      have h' := div_le_div_of_nonneg_right ((le_abs_self _).trans h) hD.le
      rw [sub_div] at h'
      linarith
    cases r with
    | inl r =>
      exact effect (abs_codegreePotential_change_le old regular partner r.2 i a b agree r.1)
    | inr r =>
      exact effect (abs_occupancy_change_le old regular partner _
        (fun v x hx => neighbor v x (kept_subset old regular partner active v hx)) r.2
        (unit r (member (.inr r) hr)) i a b agree r.1)
  have rowSum (r : Test V D) (hr : r ∈ rows) : (∑ i, entry r i) ≤ 3 := by
    let item := pairOf r
    change (∑ i, coinWeight old regular partner item.2 item.1 i / D) ≤ 3
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hD).mpr
    have h := coinWeight_sum_le old regular partner item.2 (fun b => (unit item (member r hr) b).1) item.1
    have p := priorW item (member r hr)
    linarith
  have hColumn (i : MixingPotentials.Coin G D) : (∑ r ∈ rows, entry r i) ≤ 100 := by
    simp only [rows, Finset.sum_disjSum, pairOf, Sum.elim_inl, Sum.elim_inr, entry, baseRows, id_eq]
    have h := column i
    linarith
  have auxBudget (i : MixingPotentials.Coin G D) :
      (∑ _ ∈ aux.filter (fun v => i ∈ KempeAbsence.reads old regular partner v), weight) ≤ (roundWidth j) ^ 2 / 4 := by
    have incl : aux.filter (fun v => i ∈ KempeAbsence.reads old regular partner v) ⊆
        G.vertices.toFinset.filter (fun v => i ∈ KempeAbsence.reads old regular partner v) := by
      intro v hv
      obtain ⟨ha, hr⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hr⟩
    have card := (Finset.card_le_card incl).trans (KempeAbsence.readingCenters_card_le old regular partner involutive i)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card :
      ((aux.filter (fun v => i ∈ KempeAbsence.reads old regular partner v)).card : ℝ) ≤ ((2 * D : Nat) : ℝ))
        weightNonneg
    push_cast at h
    exact h.trans budget
  obtain ⟨bits, concentrated, avoids⟩ := exists_dyadic_concentrated_outcome
    (fun _ => RandomCut.fairBit) false rows stat (fun _ => ∅) entry (fun _ => 3) (fun _ => roundWidth j)
    100 0 6 (roundWidth j) 1 (by norm_num) (by norm_num) (by norm_num)
    (roundWidth_pos j) (roundWidth_small j) (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    (roundWidth_normalization j)
    (fun r _ i => div_nonneg (coinWeight_nonneg old regular partner _ _ _) hD.le)
    (fun r hr => ⟨(roundWidth_pos j).le, le_rfl, entryCap (pairOf r) (member r hr)⟩)
    rowSum hColumn (fun _ => by simp) (fun _ _ _ h => by simp at h)
    (fun r hr i _ => changeBound r hr i)
    aux (KempeAbsence.reads old regular partner) (KempeAbsence.exceeds old regular partner future) (fun _ => weight)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun v _ => KempeAbsence.exceeds_depends old regular partner future v)
    (fun _ _ => weightNonneg) auxBudget
    (fun v _ => KempeAbsence.exceeds_mass_auxiliary old regular partner positive involutive future range simplex j rate v)
  have delta (r : Test V D) (hr : r ∈ rows) :
      |stat r bits - law.toReal.expectation (stat r)| ≤ roundError j := by
    have h := (concentrated r hr).1 (roundWidth_pos j)
    simp only [revealedMean_no_parameters, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      roundWidth_index] at h
    have widthDiv : (5 : ℝ) * 3 * (roundWidth j) ^ 2 / roundWidth j = 15 * roundWidth j := by
      have hp := (roundWidth_pos j).ne'
      field_simp [hp]
      norm_num
    simpa only [roundError, widthDiv, law, KempeRound.law] using h
  have realized (f : Vector D) (b : MixingPotentials.Coin G D → Bool) :
      prob f b = fun y => f ((KempeRound.recolor old partner involutive b).missingColor regular y) := by
    funext y
    rw [KempeRound.recolor_missingColor]
    rfl
  have meanW (r : V × Vector D) : law.toReal.expectation (rawW r) =
      codegreePotential G (preceding old regular partner r.2) r.1 := by
    simpa only [law, rawW, realized] using expectation_codegreePotential old regular partner involutive r.2 r.1
  have meanF (r : V × Vector D) (hr : r ∈ baseRows) :
      potential G active (preceding old regular partner r.2) r.1 - D₂ ≤ law.toReal.expectation (rawF r) := by
    simpa only [law, rawF, realized] using expectation_after_ge_before_sub old regular partner involutive
      active neighbor D₂ codegree r.2 (unit r hr) r.1
  have normalize (f : (MixingPotentials.Coin G D → Bool) → ℝ) :
      law.toReal.expectation (fun b => f b / D) = law.toReal.expectation f / D := by
    simp only [div_eq_inv_mul, RealFiniteProbability.expectation_mul]
  refine ⟨bits, ?_, ?_⟩
  · intro r hr
    have one := delta (.inl r) (Finset.inl_mem_disjSum.mpr hr)
    have two := delta (.inr r) (Finset.inr_mem_disjSum.mpr hr)
    simp only [stat, Sum.elim_inl, normalize, meanW] at one
    simp only [stat, Sum.elim_inr, normalize] at two
    have w := (abs_le.mp one).2
    rw [← sub_div] at w
    have hw := (div_le_iff₀ hD).mp w
    have f := (abs_le.mp two).1
    rw [← sub_div] at f
    have hf := (le_div_iff₀ hD).mp f
    have mf := meanF r hr
    simp only [rawW, rawF, realized] at hw hf mf
    exact ⟨by linarith only [hw], by linarith only [hf, mf]⟩
  · intro v
    have safe : KempeAbsence.exceeds old regular partner future v bits = false := by
      by_cases read : (KempeAbsence.reads old regular partner v).Nonempty
      · exact avoids v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices v), read⟩)
      · exact KempeAbsence.not_exceeds_if_no_reads old regular partner future v involutive
          (fun c b => (range c b).2) read bits
    have bound := le_of_not_gt (of_decide_eq_false safe)
    simpa only [KempeAbsence.statistic, KempeRound.recolor_missingColor, KempeRound.applyColor,
      trialValue, key, missing] using bound

end

end WeakTotalColoring.OldColoringBasic

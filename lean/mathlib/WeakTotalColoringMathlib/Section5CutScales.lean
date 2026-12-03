import WeakTotalColoringMathlib.Section5Cut
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.ColorCut

universe u

noncomputable section

/-- A rational approximation up to a constant factor to the (3/4) power of the degree. -/
def cutError (D : Nat) : ℚ := (D : ℚ) / (2 ^ (D.log2 / 4) : Nat)

/-- The missing-color multiplicity cap used by the cut. -/
def cutMissingCap (C D : Nat) : Nat := C * (D.log2 + 1) ^ 4

private theorem quarterPower_bounds {D : Nat} (positive : 0 < D) :
    (2 ^ (D.log2 / 4) : Nat) ^ 4 ≤ D ∧ D ≤ 16 * (2 ^ (D.log2 / 4) : Nat) ^ 4 := by
  have step : (D.log2 / 4) * 4 ≤ D.log2 := by omega
  have upper : D.log2 + 1 ≤ 4 + (D.log2 / 4) * 4 := by omega
  constructor
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) step).trans ((Nat.le_log2 positive.ne').mp le_rfl)
  · have max := (Nat.log2_lt positive.ne').mp (Nat.lt_succ_self D.log2)
    refine max.le.trans ((Nat.pow_le_pow_right (by decide) upper).trans_eq ?_)
    rw [pow_add, pow_mul]
    rfl

private theorem cut_depDegree_le {D : Nat} (large : 2 ≤ D) :
    (cutDepDegree D : ℝ) + 1 ≤ 128 * (D : ℝ) ^ 6 := by
  have d2 : (2 : ℝ) ≤ D := by exact_mod_cast large
  have a : (D : ℝ) + 1 ≤ 2 * D := by linarith
  have b : (D : ℝ) + 2 ≤ 2 * D := by linarith
  have ap := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ) + 1) a 4
  have product := mul_le_mul a b (by positivity : 0 ≤ (D : ℝ) + 2) (by positivity)
  have inside : 1 + ((D : ℝ) + 1) * ((D : ℝ) + 2) ≤ 5 * (D : ℝ) ^ 2 := by nlinarith
  have main := mul_le_mul ap inside (by positivity) (by positivity)
  have one : 1 ≤ (D : ℝ) ^ 6 := one_le_pow₀ (by linarith)
  unfold cutDepDegree
  push_cast
  nlinarith

private theorem local_lemma_parameters {D : Nat} (large : 16 ≤ D) :
    4 * (2 / (D : ℚ) ^ 10) * ((cutDepDegree D : ℚ) + 1) ≤ 1 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have real : 4 * (2 / (D : ℝ) ^ 10) * ((cutDepDegree D : ℝ) + 1) ≤ 1 := by
    have geometry := cut_depDegree_le (show 2 ≤ D by omega)
    calc
      _ ≤ 4 * (2 / (D : ℝ) ^ 10) * (128 * (D : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left geometry (by positivity)
      _ = (1024 : ℝ) / (D : ℝ) ^ 4 := by field_simp [hd.ne']; ring
      _ ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        have bound : (16 : ℝ) ≤ D := by exact_mod_cast large
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) bound 4
        nlinarith
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact real

/-- A common polynomial tail and explicit rational errors for the initial cut tests. -/
theorem eventually_section5_cut_parameters (C : Nat) (positiveC : 0 < C) :
    ∃ cutoff : Nat, 16 ≤ cutoff ∧ ∀ D ≥ cutoff,
      (cutError D + (cutMissingCap C D : ℚ) / 2) ^ 4 ≤ 256 * (D : ℚ) ^ 3 ∧
      0 < cutError D ∧ 0 < cutMissingCap C D ∧
      2 * Real.exp (-(cutError D : ℝ) ^ 2 / (4 * (D : ℝ) * (cutMissingCap C D : ℝ) ^ 2)) ≤
        2 / (D : ℝ) ^ 10 := by
  obtain ⟨boundary, _, eventuallyBig⟩ := eventually_log2_succ_pow_le_degree (1600 * (C : ℝ) ^ 4)
    (by positivity) 18
  refine ⟨max 16 boundary, Nat.le_max_left _ _, ?_⟩
  intro D large
  have dLarge : 16 ≤ D := (Nat.le_max_left _ _).trans large
  have dNat : 0 < D := by omega
  let L := (D.log2 : ℝ) + 1
  let Q : ℝ := ((2 ^ (D.log2 / 4) : Nat) : ℝ)
  let K : ℝ := cutMissingCap C D
  have d : (0 : ℝ) < D := by exact_mod_cast dNat
  have l1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) D.log2]
  have q : 0 < Q := by positivity
  have kNat : 0 < cutMissingCap C D := by unfold cutMissingCap; positivity
  have k : 0 < K := by change (0 : ℝ) < (cutMissingCap C D : ℝ); exact_mod_cast kNat
  have k1 : 1 ≤ K := by change (1 : ℝ) ≤ (cutMissingCap C D : ℝ); exact_mod_cast Nat.succ_le_of_lt kNat
  have qPower : Q ^ 4 ≤ (D : ℝ) := by
    have hb := (quarterPower_bounds dNat).1
    change ((2 ^ (D.log2 / 4) : Nat) : ℝ) ^ 4 ≤ (D : ℝ)
    exact_mod_cast hb
  have dUpper : (D : ℝ) ≤ 16 * Q ^ 4 := by
    have hb := (quarterPower_bounds dNat).2
    change (D : ℝ) ≤ 16 * ((2 ^ (D.log2 / 4) : Nat) : ℝ) ^ 4
    exact_mod_cast hb
  have castK : K = (C : ℝ) * L ^ 4 := by simp [K, L, cutMissingCap]
  have base : (40 * L * K ^ 2) ^ 2 ≤ (D : ℝ) := by
    calc
      _ = 1600 * (C : ℝ) ^ 4 * L ^ 18 := by rw [castK]; ring
      _ ≤ _ := eventuallyBig D ((Nat.le_max_right _ _).trans large)
  have mulBound : (40 * L * K ^ 2) * Q ^ 2 ≤ (D : ℝ) := by
    have square : ((40 * L * K ^ 2) * Q ^ 2) ^ 2 ≤ (D : ℝ) ^ 2 := by
      rw [mul_pow, show (Q ^ 2) ^ 2 = Q ^ 4 by ring, pow_two (D : ℝ)]
      exact mul_le_mul base qPower (by positivity) d.le
    by_contra! less
    exact (not_lt_of_ge square) ((pow_lt_pow_left₀ less d.le (by decide)) : (D : ℝ) ^ 2 < _)
  have castZ : (cutError D : ℝ) = (D : ℝ) / Q := by simp [cutError, Q]
  have rZ : 0 < (D : ℝ) / Q := div_pos d q
  have kLeError : K ≤ (D : ℝ) / Q := by
    apply (le_div_iff₀ q).mpr
    have mono : K * Q ≤ (40 * L * K ^ 2) * Q ^ 2 := by
      have q1 : 1 ≤ Q := by
        change (1 : ℝ) ≤ ((2 ^ (D.log2 / 4) : Nat) : ℝ)
        exact_mod_cast Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : Nat)) (n := D.log2 / 4))
      have kSq : K ≤ K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left k1 k.le]
      have qSq : Q ≤ Q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left q1 q.le]
      calc
        _ ≤ K ^ 2 * Q ^ 2 := mul_le_mul kSq qSq q.le (by positivity)
        _ ≤ _ := by
          have one : 1 ≤ 40 * L := by linarith
          have hs := mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ K ^ 2 * Q ^ 2)
          linarith only [show (40 * L) * (K ^ 2 * Q ^ 2) = (40 * L * K ^ 2) * Q ^ 2 by ring, hs]
    exact mono.trans mulBound
  have fourth : ((D : ℝ) / Q + K / 2) ^ 4 ≤ 256 * (D : ℝ) ^ 3 := by
    have simple : ((D : ℝ) / Q) ^ 4 ≤ 16 * (D : ℝ) ^ 3 := by
      rw [div_pow]
      apply (div_le_iff₀ (pow_pos q _)).mpr
      calc
        _ = (D : ℝ) ^ 3 * D := by ring
        _ ≤ (D : ℝ) ^ 3 * (16 * Q ^ 4) := mul_le_mul_of_nonneg_left dUpper (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (2 * ((D : ℝ) / Q)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 16 * ((D : ℝ) / Q) ^ 4 := by ring
      _ ≤ _ := by linarith
  have rate : (10 : ℝ) * L ≤ (cutError D : ℝ) ^ 2 / (4 * (D : ℝ) * K ^ 2) := by
    rw [castZ]
    have pos : 0 < 4 * Q ^ 2 * K ^ 2 := by positivity
    have rateBound : (10 : ℝ) * L ≤ (D : ℝ) / (4 * Q ^ 2 * K ^ 2) :=
      (le_div_iff₀ pos).mpr (by linarith only [show (10 : ℝ) * L * (4 * Q ^ 2 * K ^ 2) =
        (40 * L * K ^ 2) * Q ^ 2 by ring, mulBound])
    calc
      _ ≤ _ := rateBound
      _ = _ := by field_simp [q.ne', k.ne', d.ne']
  refine ⟨?_, ?_, kNat, ?_⟩
  · rw [← castZ] at fourth
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact fourth
  · have h : (0 : ℝ) < (cutError D : ℝ) := castZ ▸ rZ
    exact_mod_cast h
  · have tail := exp_neg_le_inverse_power_of_degree dNat 10 rate
    rw [neg_div]
    linarith only [mul_le_mul_of_nonneg_left tail (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (1 / (D : ℝ) ^ 10) = 2 / (D : ℝ) ^ 10 by ring]

/-- A uniform degree cutoff with explicit rational errors for all the initial cut tests. -/
theorem eventually_section5_cut (C : Nat) (positiveC : 0 < C) :
    ∃ cutoff : Nat, 16 ≤ cutoff ∧ ∀ D ≥ cutoff,
      (cutError D + (cutMissingCap C D : ℚ) / 2) ^ 4 ≤ 256 * (D : ℚ) ^ 3 ∧
      ∀ {n : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag]
        (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (tag : Fin n → Tag),
        (∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ cutMissingCap C D) →
        ∃ bits : Fin n → Bool, Section5CutGood old regular tag (cutMissingCap C D) (cutError D) bits := by
  obtain ⟨cutoff, big, ready⟩ := eventually_section5_cut_parameters C positiveC
  refine ⟨cutoff, big, ?_⟩
  intro D large
  obtain ⟨fourth, positiveZ, positiveK, tail⟩ := ready D large
  have dLarge := big.trans large
  refine ⟨fourth, ?_⟩
  intro n G Tag inst old regular tag missingBound
  apply exists_section5_cut old regular tag (cutMissingCap C D) positiveK (by omega) missingBound positiveZ
    (local_lemma_parameters dLarge)
  push_cast
  exact tail

end

end WeakTotalColoring.ColorCut


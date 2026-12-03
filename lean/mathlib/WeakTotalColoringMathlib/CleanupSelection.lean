import WeakTotalColoringMathlib.CleanupAsymptotic
import WeakTotalColoringMathlib.CleanupPrepared

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open scoped Classical
open ConflictCleanup RealFiniteProbability

universe u v

private theorem cleanup_tail_sum_le {D : Nat} (D0 : 0 < D) {B : ℝ} (B0 : 0 ≤ B)
    (a : Nat) (large : 5 + 4 * B ≤ (D : ℝ)) :
    (4 / (D : ℝ) ^ (a + 1) + 4 * (B / (D : ℝ) ^ (a + 1 + 3))) +
      1 / (D : ℝ) ^ (a + 1) ≤ 1 / (D : ℝ) ^ a := by
  have d0 : 0 < (D : ℝ) := by exact_mod_cast D0
  have d1 : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt D0
  have numerator : B / (D : ℝ) ^ (a + 1 + 3) ≤ B / (D : ℝ) ^ (a + 1) := by
    apply div_le_div_of_nonneg_left B0 (by positivity)
    rw [pow_add _ (a + 1) 3]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ d1)
  calc
    _ ≤ (5 + 4 * B) / (D : ℝ) ^ (a + 1) := by
      have h := mul_le_mul_of_nonneg_left numerator (show 0 ≤ (4 : ℝ) by norm_num)
      linarith only [h, show (5 + 4 * B) / (D : ℝ) ^ (a + 1) =
        4 / (D : ℝ) ^ (a + 1) + 4 * (B / (D : ℝ) ^ (a + 1)) + 1 / (D : ℝ) ^ (a + 1) by
          ring]
    _ ≤ (D : ℝ) / (D : ℝ) ^ (a + 1) := div_le_div_of_nonneg_right large (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

private theorem cleanup_local_lemma_slack {D roots host k times : Nat} (D0 : 0 < D)
    {F C : ℝ} (F0 : 0 ≤ F) (_C0 : 0 ≤ C)
    (a : Nat) (rootBound : (roots : ℝ) ≤ F * (D : ℝ) ^ 2)
    (hostBound : (host : ℝ) ≤ C * (D : ℝ)) (timeBound : times ≤ D ^ a)
    (large : 4 * (F * C ^ 4 * (k : ℝ) + 1) ≤ (D : ℝ)) :
    4 * (1 / (D : ℚ) ^ (a + 8)) * ((roots * (host ^ 4 * (k * times)) : Nat) + 1 : ℚ) ≤ 1 := by
  have d0 : 0 < (D : ℝ) := by exact_mod_cast D0
  have d1 : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt D0
  let dep := roots * (host ^ 4 * (k * times))
  have count : (dep : ℝ) ≤ (F * C ^ 4 * (k : ℝ)) * (D : ℝ) ^ (a + 6) := by
    dsimp [dep]
    push_cast
    calc
      _ ≤ (F * (D : ℝ) ^ 2) * ((C * (D : ℝ)) ^ 4 * ((k : ℝ) * (D : ℝ) ^ a)) := by
        have timeReal : (times : ℝ) ≤ (D : ℝ) ^ a := by exact_mod_cast timeBound
        gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring
  have gap : 1 ≤ (D : ℝ) ^ (a + 6) := one_le_pow₀ d1
  have needed : 4 * ((dep : ℝ) + 1) ≤ (D : ℝ) ^ (a + 8) := by
    calc
      _ ≤ 4 * ((F * C ^ 4 * (k : ℝ)) * (D : ℝ) ^ (a + 6) + (D : ℝ) ^ (a + 6)) := by linarith
      _ = (4 * (F * C ^ 4 * (k : ℝ) + 1)) * (D : ℝ) ^ (a + 6) := by ring
      _ ≤ (D : ℝ) * (D : ℝ) ^ (a + 6) := mul_le_mul_of_nonneg_right large (by positivity)
      _ ≤ (D : ℝ) ^ 2 * (D : ℝ) ^ (a + 6) := by
        have h : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith [mul_nonneg d0.le (sub_nonneg.mpr d1)]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have result : 4 * (1 / (D : ℝ) ^ (a + 8)) * ((dep : ℝ) + 1) ≤ 1 := by
    have repr : 4 * (1 / (D : ℝ) ^ (a + 8)) * ((dep : ℝ) + 1) =
        (4 * ((dep : ℝ) + 1)) / (D : ℝ) ^ (a + 8) := by ring
    rw [repr, div_le_iff₀ (by positivity), one_mul]
    exact needed
  have asReal : ((4 * (1 / (D : ℚ) ^ (a + 8)) * ((dep : ℚ) + 1) : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
    push_cast
    exact result
  exact_mod_cast asReal

/-- The local cleanup succeeds for every sufficiently large degree if
both row means are at most δD. The cutoff depends only on the displayed
scale and test bounds. The number of vertices and items is unrestricted. -/
theorem exists_retained_host_at_large_degree {F C U R δ : ℝ}
    (F0 : 0 ≤ F) (C0 : 0 ≤ C) (U0 : 0 ≤ U) (R0 : 0 ≤ R) (δpos : 0 < δ)
    (k a : Nat) (k0 : 0 < k) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ (D : Nat), D₀ ≤ D →
      ∀ {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)} (d : ConflictCleanup H)
        {T : Type v} [DecidableEq T] (tests : List T), tests.Nodup → ∀ row : T → List S,
      ∀ {slotDegreeCap rowSizeCap multiplicity hostCap threshold markCap lowCap : Nat},
      H.IsUniform k →
      (∀ s, H.degree s ≤ slotDegreeCap) →
      (∀ t ∈ tests, (row t).length ≤ rowSizeCap) →
      (∀ t ∈ tests, (row t).Nodup) →
      (∀ s, (testsAtSlot tests row s).length ≤ multiplicity) →
      (∀ i, (d.staticNeighbors i).card ≤ hostCap) →
      (hostCap : ℝ) ≤ C * (D : ℝ) →
      ((rowSizeCap * slotDegreeCap : Nat) : ℝ) ≤ F * (D : ℝ) ^ 2 →
      multiplicity ≤ D ^ a →
      (d.markingCertificateSize : ℝ) ≤ R →
      2 * δ * (D : ℝ) < (markCap : ℝ) + 1 →
      2 * δ * (D : ℝ) < (lowCap : ℝ) + 1 →
      ∀ (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1),
      (p : ℝ) ≤ U / (D : ℝ) →
      (∀ t ∈ tests, (realLaw n p p0 p1).expectation (d.markedCount (rowItems H (row t)).toFinset) ≤
        δ * (D : ℝ)) →
      (∀ t ∈ tests, (realLaw n p p0 p1).expectation
        (fun bits => (lowSlotCount H (row t) threshold bits : ℝ)) ≤ δ * (D : ℝ)) →
      ∃ bits : Fin n → Bool, ∀ t ∈ tests,
        lowSlotCount H (row t) threshold ({d with sampled := bits} : ConflictCleanup H).kept ≤
          lowCap + markCap * k := by
  let rate := δ ^ 2 / (2 * (U * (k : ℝ) ^ 2 * F + 1 + (k : ℝ) * δ))
  have ratePos : 0 < rate := by dsimp [rate]; positivity
  obtain ⟨X, X0, xBound⟩ := eventually_markedCount_high_tail.{u} F0 C0 U0 R0 δpos (a + 9)
  obtain ⟨Y, _, yBound⟩ := eventually_log2_succ_pow_le_degree (((a + 9 : Nat) : ℝ) / rate)
    (by positivity) 1
  obtain ⟨Z, zBound⟩ := exists_nat_gt (max (5 + 4 * (F * C ^ 3)) (4 * (F * C ^ 4 * (k : ℝ) + 1)))
  refine ⟨max (max X Y) Z, Nat.lt_of_lt_of_le X0 ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)), ?_⟩
  intro D Dlarge S n H d T _ tests testsDistinct row slotDegreeCap rowSizeCap multiplicity
    hostCap threshold markCap lowCap uniform slotDegree rowSize rowsDistinct times neighbors
    hostScale rootScale multScale certScale markCut lowCut p p0 p1 sample markMean lowMean
  have DX : X ≤ D := (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans Dlarge)
  have DY : Y ≤ D := (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans Dlarge)
  have D0 : 0 < D := Nat.lt_of_lt_of_le X0 DX
  have DZ : (Z : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.le_max_right _ _).trans Dlarge
  have zScale := zBound.le.trans DZ
  have atRate : ((a + 9 : Nat) : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ rate * (D : ℝ) := by
    have prod := mul_le_mul_of_nonneg_left (yBound D DY) ratePos.le
    rwa [pow_one, ← mul_assoc, mul_comm rate (((a + 9 : Nat) : ℝ) / rate),
      div_mul_cancel₀ _ ratePos.ne'] at prod
  let A := 4 / (D : ℝ) ^ (a + 9) + 4 * (F * C ^ 3 / (D : ℝ) ^ (a + 9 + 3))
  let B := 1 / (D : ℝ) ^ (a + 9)
  let prob := 1 / (D : ℚ) ^ (a + 8)
  let P := realLaw n p p0 p1
  have rows (t : T) (ht : t ∈ tests) :
      ((rowItems H (row t)).length : ℝ) ≤ F * (D : ℝ) ^ 2 := by
    refine le_trans ?_ rootScale
    exact_mod_cast (rowItems_length_le (row t) slotDegreeCap slotDegree).trans
      (Nat.mul_le_mul_right _ (rowSize t ht))
  have marks (t : T) (ht : t ∈ tests) :
      P.mass (fun bits => (markCap : ℝ) < d.markedCount (rowItems H (row t)).toFinset bits) ≤ A := by
    have count : ((rowItems H (row t)).toFinset.card : ℝ) ≤ F * (D : ℝ) ^ 2 :=
      (by exact_mod_cast List.toFinset_card_le (rowItems H (row t)) :
        ((rowItems H (row t)).toFinset.card : ℝ) ≤ ((rowItems H (row t)).length : ℝ)).trans (rows t ht)
    have bound := xBound D DX d (rowItems H (row t)).toFinset hostCap p p0 p1 count hostScale neighbors
      sample certScale (markMean t ht)
    refine (P.mass_mono_of_event_imp ?_).trans bound
    intro bits h
    have integer : markCap + 1 ≤ (({d with sampled := bits} : ConflictCleanup H).markedMeeting (row t)).length := by
      change (markCap : ℝ) < d.markedCount (rowItems H (row t)).toFinset bits at h
      rw [← markedMeeting_length_cast_eq] at h
      exact Nat.succ_le_of_lt (by exact_mod_cast h)
    have lift : (markCap : ℝ) + 1 ≤ d.markedCount (rowItems H (row t)).toFinset bits := by
      rw [← markedMeeting_length_cast_eq]
      exact_mod_cast integer
    exact markCut.trans_le lift
  have low (t : T) (ht : t ∈ tests) :
      P.mass (fun bits => lowCap < lowSlotCount H (row t) threshold bits) ≤ B := by
    have bound := lowSlotCount_high_tail_degree H (row t) (rowsDistinct t ht) threshold uniform k0 D0
      F0 U0 δpos p0 p1 sample (rows t ht) (lowMean t ht)
    have contained : P.mass (fun bits => lowCap < lowSlotCount H (row t) threshold bits) ≤
        P.mass (fun bits => 2 * δ * (D : ℝ) ≤ (lowSlotCount H (row t) threshold bits : ℝ)) := by
      apply P.mass_mono_of_event_imp
      intro bits h
      have weaker : lowCap + 1 ≤ lowSlotCount H (row t) threshold bits := h
      exact lowCut.le.trans (by exact_mod_cast weaker)
    exact contained.trans (bound.trans (exp_neg_le_inverse_power_of_degree D0 (a + 9) atRate))
  have both : A + B ≤ (prob : ℝ) := by
    have h := cleanup_tail_sum_le D0 (show 0 ≤ F * C ^ 3 by positivity) (a + 8)
      ((le_max_left _ _).trans zScale)
    simpa [A, B, prob, Rat.cast_div] using h
  have small := cleanup_local_lemma_slack (k := k) D0 F0 C0 a rootScale hostScale multScale
    ((le_max_right _ _).trans zScale)
  exact exists_retained_host_of_real_row_tails d tests testsDistinct row uniform slotDegree rowSize
    rowsDistinct times neighbors p0 p1 (fun _ => A) (fun _ => B) marks low (fun _ _ => both) small

end
end WeakTotalColoring.CleanupSampling

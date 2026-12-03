import WeakTotalColoringMathlib.Talagrand

namespace WeakTotalColoring.Talagrand

noncomputable section
open scoped Classical

universe u

variable {Ω : Type u}

structure IsMedian (P : RealFiniteProbability Ω) (X : Ω → ℝ) (m : ℝ) : Prop where
  below : 1 / 2 ≤ P.mass (fun x => X x ≤ m)
  above : 1 / 2 ≤ P.mass (fun x => m ≤ X x)

private theorem mass_eq_of_iff_on_support (P : RealFiniteProbability Ω) (A B : Ω → Prop)
    (same : ∀ row ∈ P.support, A row.1 ↔ B row.1) : P.mass A = P.mass B := by
  unfold RealFiniteProbability.mass
  apply P.expectation_congr_of_almostSure
  intro row inSupport _
  by_cases a : A row.1
  · rw [if_pos a, if_pos ((same row inSupport).mp a)]
  · rw [if_neg a, if_neg (fun b => a ((same row inSupport).mpr b))]

theorem complement_mass (P : RealFiniteProbability Ω) (A : Ω → Prop) :
    P.mass (fun x => ¬ A x) = 1 - P.mass A := by
  have addMass : P.mass A + P.mass (fun x => ¬ A x) = 1 := by
    unfold RealFiniteProbability.mass
    rw [← P.expectation_add, ← P.expectation_const 1]
    apply congrArg P.expectation
    funext x
    by_cases yes : A x <;> simp [yes]
  linarith

/-- A finite law has a median that is one of the observed values. -/
theorem exists_finite_median (P : RealFiniteProbability Ω) (X : Ω → ℝ) :
    ∃ row ∈ P.support, IsMedian P X (X row.1) := by
  let admitted := fun row : Ω × ℝ => 1 / 2 ≤ P.mass (fun x => X x ≤ X row.1)
  let candidates := P.support.filter (fun row => decide (admitted row))
  obtain ⟨maximum, maxMem, maxBound⟩ := list_maximum P.support (support_ne_nil P) (fun row => X row.1)
  have maxMass : P.mass (fun x => X x ≤ X maximum.1) = 1 := by
    rw [mass_eq_of_iff_on_support P _ (fun _ => True)
      (fun row h => iff_true_intro (maxBound row h)), RealFiniteProbability.mass_const, if_pos trivial]
  have maxEnough : admitted maximum := by unfold admitted; rw [maxMass]; norm_num
  have maxCandidate : maximum ∈ candidates := List.mem_filter.mpr ⟨maxMem, decide_eq_true maxEnough⟩
  have neCandidates : candidates ≠ [] := List.ne_nil_of_mem maxCandidate
  obtain ⟨middle, hmid, minimal⟩ := list_maximum candidates neCandidates (fun row => - X row.1)
  obtain ⟨middleMem, middleEnough⟩ := List.mem_filter.mp hmid
  refine ⟨middle, middleMem, ⟨of_decide_eq_true middleEnough, ?_⟩⟩
  let m := X middle.1
  change 1 / 2 ≤ P.mass (fun x => m ≤ X x)
  by_contra! upperSmall
  have belowLarge : 1 / 2 < P.mass (fun x => X x < m) := by
    have equality : P.mass (fun x => X x < m) = 1 - P.mass (fun x => m ≤ X x) := by
      simpa only [not_le] using complement_mass P (fun x => m ≤ X x)
    linarith
  let belowRows := P.support.filter (fun row => decide (X row.1 < m))
  have belowNonempty : belowRows ≠ [] := by
    intro empty
    have noRows : ∀ row ∈ P.support, ¬ X row.1 < m := by
      intro row inSupport h
      have inBelow : row ∈ belowRows := List.mem_filter.mpr ⟨inSupport, decide_eq_true h⟩
      simp [empty] at inBelow
    have noMass : P.mass (fun x => X x < m) = 0 := by
      rw [mass_eq_of_iff_on_support P _ (fun _ => False)
        (fun row h => iff_false_intro (noRows row h)), RealFiniteProbability.mass_const, if_neg id]
    linarith
  obtain ⟨lastBelow, lastMem, lastMax⟩ := list_maximum belowRows belowNonempty (fun row => X row.1)
  obtain ⟨lastSupport, lastStrict⟩ := List.mem_filter.mp lastMem
  have lastBelowM : X lastBelow.1 < m := of_decide_eq_true lastStrict
  have sameMass : P.mass (fun x => X x < m) = P.mass (fun x => X x ≤ X lastBelow.1) := by
    apply mass_eq_of_iff_on_support
    intro row hr
    exact ⟨fun h => lastMax row (List.mem_filter.mpr ⟨hr, decide_eq_true h⟩),
      fun h => h.trans_lt lastBelowM⟩
  have lastCandidate : lastBelow ∈ candidates := List.mem_filter.mpr
    ⟨lastSupport, decide_eq_true (show admitted lastBelow by unfold admitted; linarith)⟩
  have contrary := minimal lastBelow lastCandidate
  dsimp [m] at lastBelowM
  linarith

theorem median_le_twice_expectation (P : RealFiniteProbability Ω) (X : Ω → ℝ) (m : ℝ)
    (median : IsMedian P X m) (nonneg : ∀ x, 0 ≤ X x) (mNonneg : 0 ≤ m) : m ≤ 2 * P.expectation X := by
  have aboveIndicator : m * P.mass (fun x => m ≤ X x) ≤ P.expectation X := by
    unfold RealFiniteProbability.mass
    rw [← P.expectation_mul]
    apply P.expectation_mono_of_almostSure
    intro row _ _
    by_cases hm : m ≤ X row.1
    · simp [hm]
    · simpa [hm] using nonneg row.1
  linarith [mul_le_mul_of_nonneg_left median.above mNonneg]

theorem mean_median_gap_le_abs_mean (P : RealFiniteProbability Ω) (X : Ω → ℝ) (m : ℝ) :
    |P.expectation X - m| ≤ P.expectation (fun x => |X x - m|) := by
  apply abs_le.mpr
  constructor
  · have low : P.expectation (fun x => m - X x) ≤ P.expectation (fun x => |X x - m|) := by
      apply P.expectation_mono_of_almostSure
      intro row _ _
      linarith [neg_abs_le (X row.1 - m)]
    rw [expectation_sub, P.expectation_const] at low
    linarith
  · have high : P.expectation (fun x => X x - m) ≤ P.expectation (fun x => |X x - m|) :=
      P.expectation_mono_of_almostSure (fun row _ _ => le_abs_self (X row.1 - m))
    rwa [expectation_sub, P.expectation_const] at high

end
end WeakTotalColoring.Talagrand

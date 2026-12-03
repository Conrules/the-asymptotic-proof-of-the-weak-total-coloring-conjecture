import WeakTotalColoringMathlib.OptionNarrowing
import WeakTotalColoringMathlib.OptionLoadSchedule

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- The common row quota before taking the integer floor. -/
def narrowingFactor (ρ r t penalty trimming : ℚ) : ℚ :=
  (1 - ρ * r) * (1 - ρ * t - penalty) - trimming

/-- The aggregate concentration inequalities needed from a single sample.
Head-load inequalities are needed only at retained heads. -/
structure NarrowingEstimates (J : Graph (Fin n)) (sample : A.NarrowingDraw)
    (ρ r t penalty trimming error : ℚ) : Prop where
  enough : ∀ x, A.sourceTaken J x sample.proposals = false →
    ⌊((A.row x).length : ℚ) * narrowingFactor ρ r t penalty trimming⌋₊ ≤
      (A.twoTestIndices J sample x).length
  heads : ∀ y, A.headSurvives J sample y = true →
    A.headNumerator J sample y ≤ r * (1 - ρ * t - penalty) * (1 - ρ + error)
  colors : ∀ x c,
    A.colorNumerator J sample x c ≤ t * (1 - ρ * r) * (1 - ρ + error)

/-- The sampled estimates yield the two load recurrences after actual
integer trimming. The additive error includes the color-retention
penalty, the trimming allowance, and the loss from the integer floor. -/
theorem narrowed_load_recurrence (J : Graph (Fin n)) (sample : A.NarrowingDraw)
    {ρ r t penalty trimming error : ℚ} {minSize : Nat}
    (estimates : A.NarrowingEstimates J sample ρ r t penalty trimming error)
    (rho : 0 ≤ ρ) (rhoUpper : ρ ≤ 1/4)
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (pen0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming) (error0 : 0 ≤ error)
    (minPositive : 0 < minSize)
    (priorSize : ∀ x, 0 < (A.row x).length → minSize ≤ (A.row x).length)
    (small : penalty + trimming + 1 / (minSize : ℚ) ≤ 1/8) :
    let B := A.narrowed J sample (narrowingFactor ρ r t penalty trimming)
    let E := 8 * error + 32 * (penalty + trimming + 1 / (minSize : ℚ))
    (∀ y, B.headLoad y ≤ loadStep ρ r + E) ∧
      (∀ x c, B.conflictLoad J x c ≤ loadStep ρ t + E) := by
  let l := trimming + 1 / (minSize : ℚ)
  let R := 1 - ρ * r
  let P := 1 - ρ * t - penalty
  let C := 1 - ρ * t
  have rSub := mul_le_mul_of_nonneg_left r1 rho
  have tSub := mul_le_mul_of_nonneg_left t1 rho
  have hR : 3/4 ≤ R := by dsimp [R]; linarith
  have hC : 3/4 ≤ C := by dsimp [C]; linarith
  have hP : 5/8 ≤ P := by
    have q0 : 0 ≤ (1 / (minSize : ℚ)) := by positivity
    dsimp [P]
    linarith
  have rOne : R ≤ 1 := by dsimp [R]; linarith only [mul_nonneg rho r0]
  have pOne : P ≤ 1 := by dsimp [P]; linarith only [mul_nonneg rho t0, pen0]
  have rPos : 0 ≤ R := by linarith only [hR]
  have pPos : 0 ≤ P := by linarith only [hP]
  have l0 : 0 ≤ l := add_nonneg trim0 (by positivity)
  have lp0 : 0 ≤ l + R * penalty := add_nonneg l0 (mul_nonneg rPos pen0)
  have lsmall : l ≤ 1/8 := by dsimp [l]; linarith
  have lpsmall : l + R * penalty ≤ 1/8 := by
    have m := mul_le_mul_of_nonneg_right rOne pen0
    dsimp [l]
    linarith
  have minRP : 1/4 ≤ R * P := by
    have h := mul_le_mul hR hP (by norm_num) rPos
    linarith only [h]
  have minCR : 1/4 ≤ C * R := by
    have h := mul_le_mul hC hR (by norm_num) (show 0 ≤ C by linarith)
    linarith only [h]
  have pos : 0 < narrowingFactor ρ r t penalty trimming - 1 / (minSize : ℚ) := by
    change 0 < R * P - trimming - 1 / (minSize : ℚ)
    dsimp [l] at lsmall
    linarith only [minRP, lsmall]
  let factor := narrowingFactor ρ r t penalty trimming
  let E := 8 * error + 32 * (penalty + trimming + 1 / (minSize : ℚ))
  have minRow (x : Fin n) (positive : 0 < A.roundQuota J sample factor x) : minSize ≤ (A.row x).length := by
    apply priorSize x
    by_contra! h
    have zero : (A.row x).length = 0 := Nat.eq_zero_of_le_zero h
    simp only [roundQuota, zero, Nat.cast_zero, zero_mul, Nat.floor_zero, ite_self, lt_self_iff_false]
      at positive
  have headRec := normalized_load_recurrence (ρ := ρ) (z := r) (b := P) (eta := error)
    (loss := l) (floor := 1/4) rho (by linarith) r0 r1 pPos pOne error0 l0 (by norm_num)
    minRP (by linarith only [lsmall])
  have colorRec := normalized_load_recurrence (ρ := ρ) (z := t) (b := R) (eta := error)
    (loss := l + R * penalty) (floor := 1/4) rho (by linarith) t0 t1 rPos rOne error0 lp0 (by norm_num)
    minCR (by linarith only [lpsmall])
  change (∀ y, (A.narrowed J sample factor).headLoad y ≤ loadStep ρ r + E) ∧
    (∀ x c, (A.narrowed J sample factor).conflictLoad J x c ≤ loadStep ρ t + E)
  constructor
  · intro y
    cases tested : A.headSurvives J sample y
    · rw [A.narrowed_rejected_head_zero J sample y tested]
      have step0 : 0 ≤ loadStep ρ r := by unfold loadStep; exact div_nonneg (mul_nonneg r0 (by linarith)) rPos
      have e0 : 0 ≤ E := by dsimp [E]; positivity
      linarith
    · calc
        _ ≤ A.headNumerator J sample y / (factor - 1 / (minSize : ℚ)) :=
          A.narrowed_headLoad_le J sample minPositive minRow estimates.enough pos y
        _ ≤ r * P * (1 - ρ + error) / (factor - 1 / (minSize : ℚ)) :=
          div_le_div_of_nonneg_right (estimates.heads y tested) pos.le
        _ ≤ loadStep ρ r + E := by
          change r * P * (1 - ρ + error) / (R * P - trimming - 1 / (minSize : ℚ)) ≤ _
          rw [show R * P - trimming - 1 / (minSize : ℚ) = R * P - l by dsimp [l]; ring]
          apply headRec.trans
          dsimp [E, l]
          norm_num
          linarith
  · intro x c
    calc
      _ ≤ A.colorNumerator J sample x c / (factor - 1 / (minSize : ℚ)) :=
        A.narrowed_colorLoad_le J sample minPositive minRow estimates.enough pos x c
      _ ≤ t * R * (1 - ρ + error) / (factor - 1 / (minSize : ℚ)) :=
        div_le_div_of_nonneg_right (estimates.colors x c) pos.le
      _ ≤ loadStep ρ t + E := by
        change t * R * (1 - ρ + error) / (R * P - trimming - 1 / (minSize : ℚ)) ≤ _
        rw [show R * P - trimming - 1 / (minSize : ℚ) = C * R - (l + R * penalty) by
          dsimp [l, C, P]
          ring]
        apply colorRec.trans
        dsimp [E, l]
        norm_num
        linarith only [mul_le_mul_of_nonneg_right rOne pen0]

end

end WeakTotalColoring.OptionTable


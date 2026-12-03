import WeakTotalColoringMathlib.RainbowCutOutcome
import WeakTotalColoringMathlib.RainbowCutCorrections

namespace WeakTotalColoring.Rainbow.CutSampling

universe u v w a
variable {n : Nat} {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable [DecidableEq V] {old : EdgeColoring G C} {M : Matrix Row Color V}
variable (P : HeadPresentation old M) (layout : Layout V Color n) (shape : Shape Row Color)

abbrev _root_.WeakTotalColoring.Rainbow.HeadPresentation.cutRowBit (vertexBit : V → Bool) (r : Row) :=
  vertexBit (P.vertex r)

abbrev _root_.WeakTotalColoring.Rainbow.HeadPresentation.cutShape
    (vertexBit : V → Bool) (colorBit : Color → Bool) (b : Bool) :=
  shape.onSide (P.cutRowBit vertexBit) colorBit b

abbrev _root_.WeakTotalColoring.Rainbow.HeadPresentation.cutMatrix
    (vertexBit : V → Bool) (colorBit : Color → Bool) (b : Bool) :=
  M.onSide (P.cutRowBit vertexBit) colorBit vertexBit b

abbrev _root_.WeakTotalColoring.Rainbow.HeadPresentation.sideSize (vertexBit : V → Bool) (b : Bool) :=
  sideCount shape.rows (P.cutRowBit vertexBit) b

/-- Both corrected parts have the same size and have the required
absolute windows around density one half. -/
structure BalancedSide (vertexBit : V → Bool) (colorBit : Color → Bool) (b : Bool)
    (delta : ℝ) (loss cap : Nat) : Prop where
  balanced : (P.cutShape shape vertexBit colorBit b).colors.length = P.sideSize shape vertexBit b
  size : |(P.sideSize shape vertexBit b : ℝ) - (shape.rows.length : ℝ) / 2| ≤ delta
  proper : (P.cutMatrix vertexBit colorBit b).Proper
  row_degree : ∀ r, |(Matrix.rowDegree (P.cutShape shape vertexBit colorBit b)
    (P.cutMatrix vertexBit colorBit b) r : ℝ) - (P.sideSize shape vertexBit b : ℝ) / 2| ≤ 4 * delta + loss
  column_degree : ∀ c, |(Matrix.columnDegree (P.cutShape shape vertexBit colorBit b)
    (P.cutMatrix vertexBit colorBit b) c : ℝ) - (P.sideSize shape vertexBit b : ℝ) / 2| ≤ 4 * delta + loss
  row_codegree : ∀ r s, r ≠ s → |(Matrix.rowCodegree (P.cutShape shape vertexBit colorBit b)
    (P.cutMatrix vertexBit colorBit b) r s : ℝ) - (P.sideSize shape vertexBit b : ℝ) / 4| ≤ 4 * delta + loss
  column_codegree : ∀ c d, c ≠ d → |(Matrix.columnCodegree (P.cutShape shape vertexBit colorBit b)
    (P.cutMatrix vertexBit colorBit b) c d : ℝ) - (P.sideSize shape vertexBit b : ℝ) / 4| ≤ 4 * delta + loss
  head : ∀ h, (Matrix.headMultiplicity (P.cutShape shape vertexBit colorBit b)
    (P.cutMatrix vertexBit colorBit b) h : ℝ) ≤ (cap : ℝ) / 4 + 3 * delta

private theorem abs_count_change {earlier later changes : Nat}
    (before : earlier ≤ later + changes) (after : later ≤ earlier + changes) :
    |(later : ℝ) - (earlier : ℝ)| ≤ (changes : ℝ) := by
  have h₁ : (earlier : ℝ) ≤ (later : ℝ) + (changes : ℝ) := by exact_mod_cast before
  have h₂ : (later : ℝ) ≤ (earlier : ℝ) + (changes : ℝ) := by exact_mod_cast after
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem cast_sub_sum_abs (x y : Nat) :
    (((x - y) + (y - x) : Nat) : ℝ) = |(x : ℝ) - (y : ℝ)| := by
  by_cases h : x ≤ y
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · have h' : y ≤ x := le_of_lt (lt_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le h', add_zero, Nat.cast_sub h', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]

private theorem recenter {a b center target loss delta : ℝ}
    (test : |b - center| ≤ delta + loss) (edit : |a - b| ≤ 2 * delta)
    (centerEdit : |center - target| ≤ delta) : |a - target| ≤ 4 * delta + loss := by
  have first := abs_sub_le a b target
  have second := abs_sub_le b center target
  linarith only [first, second, test, edit, centerEdit]

private theorem half_center {total part delta denominator : ℝ} (h : |part - total / 2| ≤ delta)
    (hd : 1 ≤ denominator) :
    |total / (2 * denominator) - part / denominator| ≤ delta := by
  have pos : 0 < denominator := by linarith only [hd]
  have eq : total / (2 * denominator) - part / denominator = -(part - total / 2) / denominator := by
    ring
  rw [eq, abs_div, abs_neg, abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (h.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h) hd))

/-- Convert a tested outcome to two balanced rainbow graphs by changing
only color bits. Each correction affects a fixed symbol at most once. -/
theorem TestedCut.balance {prescribed : Fin n → Option Bool} {bits : Fin n → Bool} {delta : ℝ}
    {loss cap : Nat} (tested : TestedCut P layout shape prescribed bits delta loss cap)
    (balanced : shape.rows.length = shape.colors.length) :
    ∃ colorBit : Color → Bool, ∀ b,
      BalancedSide P shape (fun v => bits (layout.vertex v)) colorBit b delta loss cap := by
  let vertexBit (v : V) := bits (layout.vertex v)
  let rowBit := P.cutRowBit vertexBit
  let before (c : Color) := bits (layout.color c)
  obtain ⟨colorBit, balancedSides, corrections⟩ := exists_balanced_color_bits shape balanced rowBit before
  have nonneg : 0 ≤ delta := (abs_nonneg _).trans (tested.rows true)
  have edits : (changedCount shape.colors before colorBit : ℝ) ≤ 2 * delta := by
    rw [corrections, cast_sub_sum_abs]
    let center : ℝ := (shape.rows.length : ℝ) / 2
    have a : |(sideCount shape.rows rowBit true : ℝ) - center| ≤ delta := tested.rows true
    have b : |center - (sideCount shape.colors before true : ℝ)| ≤ delta := by
      rw [abs_sub_comm]
      exact tested.colors true
    exact (abs_sub_le _ center _).trans (by linarith only [a, b])
  refine ⟨colorBit, fun b => ?_⟩
  have size : |(P.sideSize shape vertexBit b : ℝ) - (shape.rows.length : ℝ) / 2| ≤ delta := tested.rows b
  have centerDegree : |(shape.rows.length : ℝ) / 4 - (P.sideSize shape vertexBit b : ℝ) / 2| ≤ delta := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using half_center (denominator := 2) size (by norm_num)
  have centerCodegree : |(shape.rows.length : ℝ) / 8 - (P.sideSize shape vertexBit b : ℝ) / 4| ≤ delta := by
    simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using half_center (denominator := 4) size (by norm_num)
  refine ⟨?_, size, Matrix.onSide_proper P.proper rowBit colorBit vertexBit b, ?_, ?_, ?_, ?_, ?_⟩
  · exact (balancedSides b).symm.trans (Shape.onSide_rows_length ..)
  · intro r
    rw [Matrix.rowDegree_onSide]
    have span := side_count_change shape.colors before colorBit b (M.pointsAcross vertexBit b r.val)
    exact recenter (tested.row_degree r.val b) ((abs_count_change span.1 span.2).trans edits) centerDegree
  · intro c
    rw [Matrix.columnDegree_onSide]
    exact recenter (tested.column_degree c.val b)
      (show |(testValue P layout shape bits (.columnDegree c.val b) : ℝ) -
        (testValue P layout shape bits (.columnDegree c.val b) : ℝ)| ≤ 2 * delta by simp; linarith) centerDegree
  · intro r s distinct
    rw [Matrix.rowCodegree_onSide]
    have different : r.val ≠ s.val := fun eq => distinct (Subtype.ext eq)
    have span := side_count_change shape.colors before colorBit b (fun c =>
      M.pointsAcross vertexBit b r.val c && M.pointsAcross vertexBit b s.val c)
    exact recenter (tested.row_codegree r.val s.val different b)
      ((abs_count_change span.1 span.2).trans edits) centerCodegree
  · intro c d distinct
    rw [Matrix.columnCodegree_onSide]
    have different : c.val ≠ d.val := fun eq => distinct (Subtype.ext eq)
    exact recenter (tested.column_codegree c.val d.val different b)
      (show |(testValue P layout shape bits (.columnCodegree c.val d.val b) : ℝ) -
        (testValue P layout shape bits (.columnCodegree c.val d.val b) : ℝ)| ≤ 2 * delta by simp; linarith) centerCodegree
  · intro h
    have hb := headMultiplicity_balanced_le P shape rowBit before colorBit vertexBit b h
    have after : (Matrix.headMultiplicity (P.cutShape shape vertexBit colorBit b)
          (P.cutMatrix vertexBit colorBit b) h : ℝ) ≤ (testValue P layout shape bits (.head h.val b) : ℝ) +
          (changedCount shape.colors before colorBit : ℝ) := by exact_mod_cast hb
    linarith only [after, tested.head h.val b, edits]

end WeakTotalColoring.Rainbow.CutSampling

import WeakTotalColoring.RainbowCutBalance
import WeakTotalColoringMathlib.RainbowCutWindows

namespace WeakTotalColoring.Rainbow.CutSampling

universe u v w a
variable {n : Nat} {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable [DecidableEq V] {old : EdgeColoring G C} {M : Matrix Row Color V}
variable (P : HeadPresentation old M) (layout : Layout V Color n) (shape : Shape Row Color)

/-- Bounds on the raw cut, before correcting the color-side counts. -/
structure TestedCut (prescribed : Fin n → Option Bool) (bits : Fin n → Bool)
    (delta : ℝ) (loss headCap : Nat) : Prop where
  agrees : ∀ i b, prescribed i = some b → bits i = b
  rows : ∀ b, |(testValue P layout shape bits (.rows b) : ℝ) - (shape.rows.length : ℝ) / 2| ≤ delta
  colors : ∀ b, |(testValue P layout shape bits (.colors b) : ℝ) - (shape.rows.length : ℝ) / 2| ≤ delta
  row_degree : ∀ r b, |(testValue P layout shape bits (.rowDegree r b) : ℝ) -
    (shape.rows.length : ℝ) / 4| ≤ delta + loss
  column_degree : ∀ c b, |(testValue P layout shape bits (.columnDegree c b) : ℝ) -
    (shape.rows.length : ℝ) / 4| ≤ delta + loss
  row_codegree : ∀ r s, r ≠ s → ∀ b, |(testValue P layout shape bits (.rowCodegree r s b) : ℝ) -
    (shape.rows.length : ℝ) / 8| ≤ delta + loss
  column_codegree : ∀ c d, c ≠ d → ∀ b, |(testValue P layout shape bits (.columnCodegree c d b) : ℝ) -
    (shape.rows.length : ℝ) / 8| ≤ delta + loss
  head : ∀ h b, (testValue P layout shape bits (.head h b) : ℝ) ≤ (headCap : ℝ) / 4 + delta

private theorem countP_and_lower {A : Type u} (xs : List A) (p q : A → Bool) :
    xs.countP p + xs.countP q ≤ xs.length + xs.countP (fun x => p x && q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

private theorem empirical_full {v μ denominator z pins : ℝ} {full present loss : Nat}
    (denPositive : 0 < denominator) (hi : present ≤ full) (lo : full ≤ present + loss)
    (estimate : |v - μ| ≤ z)
    (close : |μ - (1 / denominator) * (present : ℝ)| ≤ pins) :
    |v - (full : ℝ) / denominator| ≤ z + pins + (loss : ℝ) / denominator := by
  have hiReal : (present : ℝ) ≤ (full : ℝ) := by exact_mod_cast hi
  have loReal : (full : ℝ) ≤ (present : ℝ) + (loss : ℝ) := by exact_mod_cast lo
  have centerHi := (div_le_div_iff_of_pos_right denPositive).mpr hiReal
  have centerLo := (div_le_div_iff_of_pos_right denPositive).mpr loReal
  rw [add_div] at centerLo
  rw [one_div_mul_eq_div] at close
  obtain ⟨eLow, eHigh⟩ := abs_le.mp estimate
  obtain ⟨cLow, cHigh⟩ := abs_le.mp close
  have nonneg : 0 ≤ (loss : ℝ) / denominator := by positivity
  exact abs_le.mpr ⟨by linarith only [eLow, cLow, centerLo], by linarith only [eHigh, cHigh, centerHi, nonneg]⟩

private theorem no_head_no_test (heads : List V) (cover : ∀ r c h, M.Cell r c h → h ∈ heads)
    {h : V} (absent : h ∉ heads) (bits : Fin n → Bool) (b : Bool) :
    testValue P layout shape bits (.head h b) = 0 := by
  have hit (r : Row) : headColor shape M r h = none := by
    cases found : headColor shape M r h with
    | none => rfl
    | some c => exact (absent (cover r c h (headColor_sound shape found))).elim
  simp [testValue, headTest, CountTest.evaluate, headHit, hit]

/-- Choose a single cut meeting both-side size, degree, codegree and
head bounds. The loss budget bounds missing cells in each original row and column. -/
theorem exists_tested_cut (prescribed : Fin n → Option Bool) (heads : List V) (loss headCap length : Nat)
    (balanced : shape.rows.length = shape.colors.length)
    (rows : shape.rows.length ≤ length) (positive : 0 < length)
    (colorsFree : ∀ c, prescribed (layout.color c) = none)
    (cover : ∀ r c h, M.Cell r c h → h ∈ heads)
    (rowCoverage : ∀ r, shape.colors.length ≤ Matrix.rowDegree shape M r + loss)
    (columnCoverage : ∀ c, shape.rows.length ≤ Matrix.columnDegree shape M c + loss)
    (headBound : ∀ h, Matrix.headMultiplicity shape M h ≤ headCap)
    (z : ℝ) (hz : 0 < z)
    (total : ((tests shape heads).length : ℝ) * (2 * rate length z) < 1) :
    ∃ bits, TestedCut P layout shape prescribed bits (z + 3 * (pinnedCount prescribed : ℝ)) loss headCap := by
  obtain ⟨bits, agrees, good⟩ := exists_concentrated P layout shape prescribed heads length rows
    (balanced ▸ rows) positive z hz total
  let pins := (3 : ℝ) * (pinnedCount prescribed : ℝ)
  have pins_nonneg : 0 ≤ pins := by positivity
  have loss_nonneg : (0 : ℝ) ≤ (loss : ℝ) := by positivity
  have close {i : TestIndex Row Color V} (hi : i ∈ tests shape heads) :
      |(testValue P layout shape bits i : ℝ) - mean P layout shape prescribed i| ≤ z :=
    (good i hi).le
  refine ⟨bits, agrees, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    have emp := close (rows_mem shape heads b)
    have m := mean_rows P layout shape prescribed b
    have split := abs_sub_le (testValue P layout shape bits (.rows b) : ℝ)
      (mean P layout shape prescribed (.rows b)) ((shape.rows.length : ℝ) / 2)
    exact split.trans (add_le_add emp m)
  · intro b
    have emp := close (colors_mem shape heads b)
    rw [mean_colors P layout shape prescribed b colorsFree, ← balanced] at emp
    exact emp.trans (le_add_of_nonneg_right pins_nonneg)
  · intro r b
    have emp := close (rowDegree_mem shape heads r b)
    have upper : Matrix.rowDegree shape M r ≤ shape.rows.length := balanced ▸ List.countP_le_length
    have lower : shape.rows.length ≤ Matrix.rowDegree shape M r + loss := balanced.symm ▸ rowCoverage r
    have raw := empirical_full (by norm_num : 0 < (4 : ℝ)) upper lower emp
      (mean_row_degree P layout shape prescribed r b colorsFree)
    exact raw.trans (by linarith only [loss_nonneg])
  · intro c b
    have raw := empirical_full (by norm_num : 0 < (4 : ℝ)) List.countP_le_length (columnCoverage c)
      (close (columnDegree_mem shape heads c b)) (mean_column_degree P layout shape prescribed c b)
    exact raw.trans (by linarith only [loss_nonneg])
  · intro r s different b
    have coverPair := countP_and_lower shape.colors (fun c => (M r c).isSome) (fun c => (M s c).isSome)
    change Matrix.rowDegree shape M r + Matrix.rowDegree shape M s ≤
      shape.colors.length + Matrix.rowCodegree shape M r s at coverPair
    have upper : Matrix.rowCodegree shape M r s ≤ shape.rows.length := balanced ▸ List.countP_le_length
    have lower : shape.rows.length ≤ Matrix.rowCodegree shape M r s + 2 * loss := by
      have hr := rowCoverage r
      have hs := rowCoverage s
      omega
    have raw := empirical_full (by norm_num : 0 < (8 : ℝ)) upper lower
      (close (rowCodegree_mem shape heads r s b)) (mean_row_codegree P layout shape prescribed different b colorsFree)
    push_cast at raw
    exact raw.trans (by linarith only [loss_nonneg])
  · intro c d different b
    have coverPair := countP_and_lower shape.rows (fun r => (M r c).isSome) (fun r => (M r d).isSome)
    change Matrix.columnDegree shape M c + Matrix.columnDegree shape M d ≤
      shape.rows.length + Matrix.columnCodegree shape M c d at coverPair
    have lower : shape.rows.length ≤ Matrix.columnCodegree shape M c d + 2 * loss := by
      have hc := columnCoverage c
      have hd := columnCoverage d
      omega
    have raw := empirical_full (by norm_num : 0 < (8 : ℝ)) List.countP_le_length lower
      (close (columnCodegree_mem shape heads c d b)) (mean_column_codegree P layout shape prescribed different b)
    push_cast at raw
    exact raw.trans (by linarith only [loss_nonneg])
  · intro h b
    by_cases listed : h ∈ heads
    · have emp := (abs_le.mp (close (head_mem shape heads listed b))).2
      have meanUpper := (abs_le.mp (mean_head P layout shape prescribed h b colorsFree)).2
      have bound : (Matrix.headMultiplicity shape M h : ℝ) ≤ (headCap : ℝ) := by exact_mod_cast headBound h
      linarith only [emp, meanUpper, bound]
    · rw [no_head_no_test P layout shape heads cover listed bits b]
      simp only [Nat.cast_zero]
      positivity

end WeakTotalColoring.Rainbow.CutSampling

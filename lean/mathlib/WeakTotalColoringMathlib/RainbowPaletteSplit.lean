import WeakTotalColoringMathlib.RainbowPaletteTrials
import WeakTotalColoringMathlib.RainbowCutScales

namespace WeakTotalColoring.Rainbow.PaletteSampling

open CutSampling FiniteProbability
open scoped Classical
noncomputable section

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w} {n : Nat}
variable (shape : Shape Row Color) (M : Matrix Row Color Head)

def matrixSide (headSide : Head → Bool) (side : Bool) : Matrix Row Color Head :=
  filterHeads M (fun h => decide (headSide h = side))

theorem matrixSide_cell (headSide : Head → Bool) (side : Bool) (r : Row) (c : Color) (h : Head) :
    (matrixSide M headSide side).Cell r c h ↔ M.Cell r c h ∧ headSide h = side := by
  simp [matrixSide, filterHeads_cell]

theorem matrixSide_restricts (headSide : Head → Bool) (side : Bool) : (matrixSide M headSide side).Restricts M :=
  filterHeads_restricts M _

inductive Statistic (Row : Type u) (Color : Type v)
  | row (r : Row)
  | column (c : Color)
  | rowPair (r s : Row)
  | columnPair (c d : Color)

def indices : List (Statistic Row Color) :=
  shape.rows.map .row ++ shape.colors.map .column ++
    shape.rows.flatMap (fun r => shape.rows.map (.rowPair r)) ++
    shape.colors.flatMap (fun c => shape.colors.map (.columnPair c))

def splitTests : List (Statistic Row Color × Bool) :=
  (indices shape).map (fun i => (i, false)) ++ (indices shape).map (fun i => (i, true))

theorem splitTests_length : (splitTests shape).length =
    2 * (shape.rows.length + shape.colors.length + shape.rows.length ^ 2 + shape.colors.length ^ 2) := by
  simp [splitTests, indices, pow_two, two_mul, Nat.add_assoc]

private theorem splitTests_mem (i : Statistic Row Color) (b : Bool) : (i, b) ∈ splitTests shape := by
  cases i <;> cases b <;> simp [splitTests, indices, shape.mem_rows, shape.mem_colors]

def value (headSide : Head → Bool) (side : Bool) (i : Statistic Row Color) : Nat :=
  let after := matrixSide M headSide side
  match i with
  | .row r => Matrix.rowDegree shape after r
  | .column c => Matrix.columnDegree shape after c
  | .rowPair r s => Matrix.rowCodegree shape after r s
  | .columnPair c d => Matrix.columnCodegree shape after c d

private def rowTest (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (r : Row) : CountTest Color n :=
  degreeTest index b shape.colors shape.colors_nodup (M r) (proper.1 r)

private def columnTest (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (c : Color) : CountTest Row n :=
  degreeTest index b shape.rows shape.rows_nodup (fun r => M r c) (fun r s h => proper.2 r s c h)

private def rowPairTest (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (r s : Row) : CountTest Color n :=
  codegreeTest index b shape.colors shape.colors_nodup (M r) (M s) (proper.1 r) (proper.1 s)

private def columnPairTest (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (c d : Color) : CountTest Row n :=
  codegreeTest index b shape.rows shape.rows_nodup (fun r => M r c) (fun r => M r d)
    (fun r s h => proper.2 r s c h) (fun r s h => proper.2 r s d h)

variable {shape M}

private theorem row_evaluate (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (r : Row) (bits : Fin n → Bool) :
    (rowTest shape M proper index b r).evaluate bits = value shape M (bits ∘ index) b (.row r) :=
  degreeTest_evaluate .. 

private theorem column_evaluate (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (c : Color) (bits : Fin n → Bool) :
    (columnTest shape M proper index b c).evaluate bits = value shape M (bits ∘ index) b (.column c) :=
  degreeTest_evaluate ..

private theorem rowPair_evaluate (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (r s : Row) (bits : Fin n → Bool) :
    (rowPairTest shape M proper index b r s).evaluate bits = value shape M (bits ∘ index) b (.rowPair r s) :=
  codegreeTest_evaluate ..

private theorem columnPair_evaluate (proper : M.Proper) (index : Head ↪ Fin n) (b : Bool) (c d : Color) (bits : Fin n → Bool) :
    (columnPairTest shape M proper index b c d).evaluate bits = value shape M (bits ∘ index) b (.columnPair c d) :=
  codegreeTest_evaluate ..

variable (shape M)

def mean (index : Head ↪ Fin n) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (i : Statistic Row Color) : ℝ :=
  (trialLaw p p0 p1 n).toReal.expectation (fun bits => (value shape M (bits ∘ index) b i : ℝ))

private theorem count_test_tail (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (i : Statistic Row Color)
    {A : Type a} (T : CountTest A n) (length : Nat) (bound : T.terms.length ≤ length)
    (equal : ∀ bits, T.evaluate bits = value shape M (bits ∘ index) b i)
    (positive : 0 < length) (z : ℝ) (hz : 0 < z) :
    (trialLaw p p0 p1 n).toReal.mass (fun bits => z ≤ |(value shape M (bits ∘ index) b i : ℝ) -
      mean shape M index p p0 p1 b i|) ≤ 2 * rate length z := by
  have tail := T.mass_deviation_le_product (fun _ => bernoulli p p0 p1) (fun _ => (p : ℝ))
    (fun _ => by exact_mod_cast p0) (fun _ => by exact_mod_cast p1)
    (fun _ f => expectation_toReal_bernoulli p p0 p1 f) length bound positive z hz
  dsimp only at tail
  simp_rw [equal] at tail
  exact tail

private theorem test_tail (proper : M.Proper) (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (i : Statistic Row Color)
    (length : Nat) (rowBudget : shape.rows.length ≤ length) (columnBudget : shape.colors.length ≤ length)
    (positive : 0 < length) (z : ℝ) (hz : 0 < z) :
    (trialLaw p p0 p1 n).toReal.mass (fun bits => z ≤ |(value shape M (bits ∘ index) b i : ℝ) -
      mean shape M index p p0 p1 b i|) ≤ 2 * rate length z := by
  cases i with
  | row r =>
    exact count_test_tail shape M index p p0 p1 b (.row r) (rowTest shape M proper index b r)
      length columnBudget (row_evaluate proper index b r) positive z hz
  | column c =>
    exact count_test_tail shape M index p p0 p1 b (.column c) (columnTest shape M proper index b c)
      length rowBudget (column_evaluate proper index b c) positive z hz
  | rowPair r s =>
    exact count_test_tail shape M index p p0 p1 b (.rowPair r s) (rowPairTest shape M proper index b r s)
      length columnBudget (rowPair_evaluate proper index b r s) positive z hz
  | columnPair c d =>
    exact count_test_tail shape M index p p0 p1 b (.columnPair c d) (columnPairTest shape M proper index b c d)
      length rowBudget (columnPair_evaluate proper index b c d) positive z hz

private theorem mean_row (proper : M.Proper) (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (r : Row) :
    mean shape M index p p0 p1 b (.row r) = (sideProbability p b : ℝ) * (Matrix.rowDegree shape M r : ℝ) := by
  have h := expectation_degreeTest index b shape.colors shape.colors_nodup (M r) (proper.1 r) p p0 p1
  change (trialLaw p p0 p1 n).toReal.expectation (fun bits => ((rowTest shape M proper index b r).evaluate bits : ℝ)) = _ at h
  simp_rw [row_evaluate proper index b r] at h
  exact h

private theorem mean_column (proper : M.Proper) (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (c : Color) :
    mean shape M index p p0 p1 b (.column c) = (sideProbability p b : ℝ) * (Matrix.columnDegree shape M c : ℝ) := by
  have h := expectation_degreeTest index b shape.rows shape.rows_nodup (fun r => M r c)
    (fun r s h => proper.2 r s c h) p p0 p1
  change (trialLaw p p0 p1 n).toReal.expectation
    (fun bits => ((columnTest shape M proper index b c).evaluate bits : ℝ)) = _ at h
  simp_rw [column_evaluate proper index b c] at h
  exact h

private theorem mean_rowPair (proper : M.Proper) (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (r s : Row) (different : r ≠ s) :
    mean shape M index p p0 p1 b (.rowPair r s) =
      (sideProbability p b : ℝ) ^ 2 * (Matrix.rowCodegree shape M r s : ℝ) := by
  have distinct (c : Color) (h k : Head) (left : M r c = some h) (right : M s c = some k) : h ≠ k := by
    rintro rfl
    exact different (proper.2 r s c h left right)
  have h := expectation_codegreeTest index b shape.colors shape.colors_nodup (M r) (M s)
    (proper.1 r) (proper.1 s) distinct p p0 p1
  change (trialLaw p p0 p1 n).toReal.expectation
    (fun bits => ((rowPairTest shape M proper index b r s).evaluate bits : ℝ)) = _ at h
  simp_rw [rowPair_evaluate proper index b r s] at h
  exact h

private theorem mean_columnPair (proper : M.Proper) (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) (c d : Color) (different : c ≠ d) :
    mean shape M index p p0 p1 b (.columnPair c d) =
      (sideProbability p b : ℝ) ^ 2 * (Matrix.columnCodegree shape M c d : ℝ) := by
  have distinct (r : Row) (h k : Head) (left : M r c = some h) (right : M r d = some k) : h ≠ k := by
    rintro rfl
    exact different (proper.1 r c d h left right)
  have h := expectation_codegreeTest index b shape.rows shape.rows_nodup (fun r => M r c) (fun r => M r d)
    (fun r s h => proper.2 r s c h) (fun r s h => proper.2 r s d h) distinct p p0 p1
  change (trialLaw p p0 p1 n).toReal.expectation
    (fun bits => ((columnPairTest shape M proper index b c d).evaluate bits : ℝ)) = _ at h
  simp_rw [columnPair_evaluate proper index b c d] at h
  exact h

structure SplitEstimates (headSide : Head → Bool) (b : Bool) (q z : ℝ) : Prop where
  row : ∀ r, |(value shape M headSide b (.row r) : ℝ) - q * (Matrix.rowDegree shape M r : ℝ)| < z
  column : ∀ c, |(value shape M headSide b (.column c) : ℝ) - q * (Matrix.columnDegree shape M c : ℝ)| < z
  rowPair : ∀ r s, r ≠ s → |(value shape M headSide b (.rowPair r s) : ℝ) -
    q ^ 2 * (Matrix.rowCodegree shape M r s : ℝ)| < z
  columnPair : ∀ c d, c ≠ d → |(value shape M headSide b (.columnPair c d) : ℝ) -
    q ^ 2 * (Matrix.columnCodegree shape M c d : ℝ)| < z

/-- Select one split of the entire head palette, with both sides
simultaneously retaining their expected degrees and codegrees. -/
theorem exists_palette_split (proper : M.Proper) (index : Head ↪ Fin n)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (length : Nat)
    (rowBudget : shape.rows.length ≤ length) (columnBudget : shape.colors.length ≤ length)
    (positive : 0 < length) (z : ℝ) (hz : 0 < z)
    (small : ((splitTests shape).length : ℝ) * (2 * rate length z) < 1) :
    ∃ headSide : Head → Bool, ∀ b, SplitEstimates shape M headSide b (sideProbability p b : ℝ) z := by
  let P := trialLaw p p0 p1 n
  let event (i : Statistic Row Color × Bool) (bits : Fin n → Bool) :=
    decide (z ≤ |(value shape M (bits ∘ index) i.2 i.1 : ℝ) - mean shape M index p p0 p1 i.2 i.1|)
  obtain ⟨bits, _, avoids⟩ := exists_avoiding_under P (fun _ => True) (fun _ _ _ => trivial)
    ((splitTests shape).map event) (2 * rate length z) (by
      intro e he
      obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.mp he
      simpa [P, event, ← mass_toReal] using
        test_tail shape M proper index p p0 p1 b i length rowBudget columnBudget positive z hz)
    (by simpa using small)
  have all (i : Statistic Row Color) (b : Bool) :
      |(value shape M (bits ∘ index) b i : ℝ) - mean shape M index p p0 p1 b i| < z :=
    lt_of_not_ge (of_decide_eq_false (avoids (event (i, b)) (List.mem_map_of_mem (splitTests_mem shape i b))))
  refine ⟨bits ∘ index, fun b => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro r
    simpa only [mean_row shape M proper index p p0 p1 b r] using all (.row r) b
  · intro c
    simpa only [mean_column shape M proper index p p0 p1 b c] using all (.column c) b
  · intro r s different
    simpa only [mean_rowPair shape M proper index p p0 p1 b r s different] using all (.rowPair r s) b
  · intro c d different
    simpa only [mean_columnPair shape M proper index p p0 p1 b c d different] using all (.columnPair c d) b

end
end WeakTotalColoring.Rainbow.PaletteSampling

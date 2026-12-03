import Mathlib.Logic.Equiv.Fin.Basic
import WeakTotalColoringMathlib.RainbowPaletteSplit
import WeakTotalColoringMathlib.RainbowReserveMixing

namespace WeakTotalColoring.Rainbow.PaletteSampling

open CutSampling
open scoped Classical
noncomputable section

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color]
variable (M : Matrix Row Color Head)

def finiteShape (Row : Type u) (Color : Type v) [Fintype Row] [Fintype Color] : Shape Row Color where
  rows := (Finset.univ : Finset Row).toList
  colors := (Finset.univ : Finset Color).toList
  rows_nodup := Finset.nodup_toList _
  colors_nodup := Finset.nodup_toList _
  mem_rows r := by simp
  mem_colors c := by simp

private theorem countP_to_card {A : Type a} [Fintype A] (xs : List A) (nd : xs.Nodup)
    (complete : ∀ a, a ∈ xs) (predicate : A → Bool) :
    xs.countP predicate = (Finset.univ.filter (fun a => predicate a = true)).card := by
  have all : xs.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun a => List.mem_toFinset.mpr (complete a))
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter, all]

omit [Fintype Row] in
theorem rowDegree_eq_fintype (shape : Shape Row Color) (r : Row) :
    Matrix.rowDegree shape M r = PartialMatching.rowDegree M r :=
  countP_to_card _ shape.colors_nodup shape.mem_colors _

omit [Fintype Color] in
theorem columnDegree_eq_fintype (shape : Shape Row Color) (c : Color) :
    Matrix.columnDegree shape M c = PartialMatching.columnDegree M c :=
  countP_to_card _ shape.rows_nodup shape.mem_rows _

omit [Fintype Row] in
theorem rowCodegree_eq_fintype (shape : Shape Row Color) (r s : Row) :
    Matrix.rowCodegree shape M r s = PartialMatching.rowCodegree M r s :=
  countP_to_card _ shape.colors_nodup shape.mem_colors _

def columnCodegree (M : Matrix Row Color Head) (c d : Color) : Nat :=
  (Finset.univ.filter fun r => (M r c).isSome && (M r d).isSome).card

omit [Fintype Color] in
theorem columnCodegree_eq_fintype (shape : Shape Row Color) (c d : Color) :
    Matrix.columnCodegree shape M c d = columnCodegree M c d :=
  countP_to_card _ shape.rows_nodup shape.mem_rows _

/-- Common absolute errors in degree and codegree targets. -/
structure Window (N : Nat) (density error : ℝ) : Prop where
  row : ∀ r, |(PartialMatching.rowDegree M r : ℝ) - density * (N : ℝ)| ≤ error
  column : ∀ c, |(PartialMatching.columnDegree M c : ℝ) - density * (N : ℝ)| ≤ error
  rowPair : ∀ r s, r ≠ s → |(PartialMatching.rowCodegree M r s : ℝ) - density ^ 2 * (N : ℝ)| ≤ error
  columnPair : ∀ c d, c ≠ d → |(columnCodegree M c d : ℝ) - density ^ 2 * (N : ℝ)| ≤ error

private theorem scaled_near {x y target q e z : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (control : |x - q * y| ≤ z) (base : |y - target| ≤ e) :
    |x - q * target| ≤ z + e := by
  have extract : q * y - q * target = q * (y - target) := by ring
  have scaled : |q * y - q * target| ≤ e := by
    rw [extract, abs_mul, abs_of_nonneg q0]
    have h := mul_le_mul_of_nonneg_right q1 (abs_nonneg (y - target))
    exact (by simpa using h : q * |y - target| ≤ |y - target|).trans base
  exact (abs_sub_le x (q * y) (q * target)).trans (add_le_add control scaled)

private theorem SplitEstimates.window {shape : Shape Row Color} {headSide : Head → Bool} {b : Bool}
    {q z : ℝ} {N : Nat} {d e : ℝ} (base : Window M N d e)
    (split : SplitEstimates shape M headSide b q z) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    Window (matrixSide M headSide b) N (q * d) (z + e) := by
  have cq : 0 ≤ q ^ 2 := sq_nonneg _
  have uq : q ^ 2 ≤ 1 := by nlinarith only [q0, q1]
  have center : (q * d) * (N : ℝ) = q * (d * (N : ℝ)) := by ring
  have pairCenter : (q * d) ^ 2 * (N : ℝ) = q ^ 2 * (d ^ 2 * (N : ℝ)) := by ring
  constructor
  · intro r
    have h := (split.row r).le
    simp only [value, rowDegree_eq_fintype] at h
    rw [center]
    exact scaled_near q0 q1 h (base.row r)
  · intro c
    have h := (split.column c).le
    simp only [value, columnDegree_eq_fintype] at h
    rw [center]
    exact scaled_near q0 q1 h (base.column c)
  · intro r s diff
    have h := (split.rowPair r s diff).le
    simp only [value, rowCodegree_eq_fintype] at h
    rw [pairCenter]
    exact scaled_near cq uq h (base.rowPair r s diff)
  · intro c d' diff
    have h := (split.columnPair c d' diff).le
    simp only [value, columnCodegree_eq_fintype] at h
    rw [pairCenter]
    exact scaled_near cq uq h (base.columnPair c d' diff)

private theorem abs_inWindow {n : Nat} {target error : Rat} (window : Matrix.InWindow target error n) :
    |(n : ℝ) - (target : ℝ)| ≤ (error : ℝ) := by
  have lo : (target : ℝ) - (error : ℝ) ≤ (n : ℝ) := by exact_mod_cast window.1
  have hi : (n : ℝ) ≤ (target : ℝ) + (error : ℝ) := by exact_mod_cast window.2
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

theorem window_of_typical {shape : Shape Row Color} {γ d : Rat} {N : Nat}
    (typical : Matrix.Typical shape M γ d N) (gamma : 0 ≤ γ) (density : 0 ≤ d) (upper : d ≤ 1) :
    Window M N (d : ℝ) ((γ : ℝ) * (d : ℝ) * (N : ℝ)) := by
  have dg : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast density
  have df : (d : ℝ) ≤ 1 := by exact_mod_cast upper
  have gg : (0 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast gamma
  have step : (d : ℝ) ^ 2 ≤ (d : ℝ) := by nlinarith only [dg, df]
  have fits : (γ : ℝ) * ((d : ℝ) ^ 2 * (N : ℝ)) ≤ (γ : ℝ) * (d : ℝ) * (N : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right step (by positivity)) gg
  have convertDegree {count : Nat} (h : Matrix.InWindow (d * (N : Rat)) (γ * (d * (N : Rat))) count) :
      |(count : ℝ) - (d : ℝ) * (N : ℝ)| ≤ (γ : ℝ) * (d : ℝ) * (N : ℝ) := by
    have a := abs_inWindow h
    push_cast at a
    simpa only [mul_assoc] using a
  have convertPair {count : Nat} (h : Matrix.InWindow ((d * d) * (N : Rat)) (γ * ((d * d) * (N : Rat))) count) :
      |(count : ℝ) - (d : ℝ) ^ 2 * (N : ℝ)| ≤ (γ : ℝ) * (d : ℝ) * (N : ℝ) := by
    have a := abs_inWindow h
    push_cast at a
    have a' : |(count : ℝ) - (d : ℝ) ^ 2 * (N : ℝ)| ≤ (γ : ℝ) * ((d : ℝ) ^ 2 * (N : ℝ)) := by
      simpa only [pow_two] using a
    exact a'.trans fits
  exact ⟨fun r => by rw [← rowDegree_eq_fintype M shape]; exact convertDegree (typical.2.2.row_degree r),
    fun c => by rw [← columnDegree_eq_fintype M shape]; exact convertDegree (typical.2.2.column_degree c),
    fun r s diff => by rw [← rowCodegree_eq_fintype M shape]; exact convertPair (typical.2.2.row_codegree r s diff),
    fun c d diff => by rw [← columnCodegree_eq_fintype M shape]; exact convertPair (typical.2.2.column_codegree c d diff)⟩

/-- A random reserve-color palette of retention p leaves a main
palette of retention 1-p. Both inherit the expected typicality. -/
theorem exists_window_split [Fintype Head] {N : Nat} {d e : ℝ}
    (base : Window M N d e) (proper : M.Proper)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (length : Nat)
    (rows : Fintype.card Row ≤ length) (cols : Fintype.card Color ≤ length) (positive : 0 < length)
    (z : ℝ) (hz : 0 < z)
    (small : (2 * (Fintype.card Row + Fintype.card Color + Fintype.card Row ^ 2 + Fintype.card Color ^ 2) : ℕ) *
      (2 * rate length z) < 1) :
    ∃ headSide : Head → Bool, Window (matrixSide M headSide true) N ((p : ℝ) * d) (z + e) ∧
      Window (matrixSide M headSide false) N ((1 - (p : ℝ)) * d) (z + e) := by
  let shape := finiteShape Row Color
  let index := (Fintype.equivFin Head).toEmbedding
  obtain ⟨headSide, result⟩ := exists_palette_split shape M proper index p p0 p1 length
    (by simpa [shape, finiteShape] using rows) (by simpa [shape, finiteShape] using cols) positive z hz
    (by simpa [shape, finiteShape, splitTests_length] using small)
  have windows (b : Bool) :
      Window (matrixSide M headSide b) N ((sideProbability p b : ℝ) * d) (z + e) :=
    SplitEstimates.window M base (result b) (by exact_mod_cast sideProbability_nonneg p p0 p1 b)
      (by exact_mod_cast sideProbability_le_one p p0 p1 b)
  exact ⟨headSide, by simpa [sideProbability] using windows true, by simpa [sideProbability] using windows false⟩

end
end WeakTotalColoring.Rainbow.PaletteSampling

import WeakTotalColoringMathlib.RainbowCutHeads
import WeakTotalColoringMathlib.RainbowCutTails

namespace WeakTotalColoring.Rainbow.CutSampling

open FiniteProbability

universe u v w a
variable {n : Nat} {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (layout : Layout V Color n) (shape : Shape Row Color)

inductive TestIndex (Row : Type w) (Color : Type v) (Head : Type u)
  | rows (side : Bool)
  | colors (side : Bool)
  | rowDegree (r : Row) (side : Bool)
  | columnDegree (c : Color) (side : Bool)
  | rowCodegree (r s : Row) (side : Bool)
  | columnCodegree (c d : Color) (side : Bool)
  | head (h : Head) (side : Bool)

def testValue [DecidableEq V] (bits : Fin n → Bool) : TestIndex Row Color V → Nat
  | .rows b => (rowSizeTest P layout shape b).evaluate bits
  | .colors b => (colorSizeTest layout shape b).evaluate bits
  | .rowDegree r b => (rowTest P layout shape r b).evaluate bits
  | .columnDegree c b => (columnTest P layout shape c b).evaluate bits
  | .rowCodegree r s b => (rowPairTest P layout shape r s b).evaluate bits
  | .columnCodegree c d b => (columnPairTest P layout shape c d b).evaluate bits
  | .head h b => (headTest P layout shape h b).evaluate bits

def sideTests (shape : Shape Row Color) (heads : List V) (b : Bool) : List (TestIndex Row Color V) :=
  [.rows b, .colors b] ++ shape.rows.map (fun r => .rowDegree r b) ++
    shape.colors.map (fun c => .columnDegree c b) ++
    shape.rows.flatMap (fun r => shape.rows.map (fun s => .rowCodegree r s b)) ++
    shape.colors.flatMap (fun c => shape.colors.map (fun d => .columnCodegree c d b)) ++
    heads.map (fun h => .head h b)

def tests (shape : Shape Row Color) (heads : List V) : List (TestIndex Row Color V) :=
  sideTests shape heads false ++ sideTests shape heads true

theorem tests_length (heads : List V) : (tests shape heads).length =
    2 * (2 + shape.rows.length + shape.colors.length + shape.rows.length ^ 2 +
      shape.colors.length ^ 2 + heads.length) := by
  have counts (b : Bool) : (sideTests shape heads b).length =
      2 + shape.rows.length + shape.colors.length + shape.rows.length ^ 2 +
        shape.colors.length ^ 2 + heads.length := by
    simp [sideTests, pow_two]
    omega
  simp only [tests, List.length_append, counts, two_mul]

theorem rows_mem (heads : List V) (b : Bool) : TestIndex.rows b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests]

theorem colors_mem (heads : List V) (b : Bool) : TestIndex.colors b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests]

theorem rowDegree_mem (heads : List V) (r : Row) (b : Bool) :
    TestIndex.rowDegree r b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests, shape.mem_rows]

theorem columnDegree_mem (heads : List V) (c : Color) (b : Bool) :
    TestIndex.columnDegree c b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests, shape.mem_colors]

theorem rowCodegree_mem (heads : List V) (r s : Row) (b : Bool) :
    TestIndex.rowCodegree r s b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests, shape.mem_rows]

theorem columnCodegree_mem (heads : List V) (c d : Color) (b : Bool) :
    TestIndex.columnCodegree c d b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests, shape.mem_colors]

theorem head_mem (heads : List V) {h : V} (present : h ∈ heads) (b : Bool) :
    TestIndex.head h b ∈ tests shape heads := by
  cases b <;> simp [tests, sideTests, present]

variable [DecidableEq V]

noncomputable def mean (prescribed : Fin n → Option Bool) (i : TestIndex Row Color V) : ℝ :=
  (law prescribed).toReal.expectation (fun bits => (testValue P layout shape bits i : ℝ))

theorem test_deviation (prescribed : Fin n → Option Bool) (length : Nat)
    (rows : shape.rows.length ≤ length) (colors : shape.colors.length ≤ length) (positive : 0 < length)
    (z : ℝ) (hz : 0 < z) (i : TestIndex Row Color V) :
    (law prescribed).toReal.mass
      (fun bits => z ≤ |(testValue P layout shape bits i : ℝ) - mean P layout shape prescribed i|) ≤
        2 * rate length z := by
  cases i with
  | rows b => exact (rowSizeTest P layout shape b).mass_deviation_le prescribed length rows positive z hz
  | colors b => exact (colorSizeTest layout shape b).mass_deviation_le prescribed length colors positive z hz
  | rowDegree r b => exact (rowTest P layout shape r b).mass_deviation_le prescribed length colors positive z hz
  | columnDegree c b => exact (columnTest P layout shape c b).mass_deviation_le prescribed length rows positive z hz
  | rowCodegree r s b =>
    exact (rowPairTest P layout shape r s b).mass_deviation_le prescribed length colors positive z hz
  | columnCodegree c d b =>
    exact (columnPairTest P layout shape c d b).mass_deviation_le prescribed length rows positive z hz
  | head h b => exact (headTest P layout shape h b).mass_deviation_le prescribed length rows positive z hz

theorem exists_concentrated (prescribed : Fin n → Option Bool) (heads : List V) (length : Nat)
    (rows : shape.rows.length ≤ length) (colors : shape.colors.length ≤ length) (positive : 0 < length)
    (z : ℝ) (hz : 0 < z)
    (total : ((tests shape heads).length : ℝ) * (2 * rate length z) < 1) :
    ∃ bits : Fin n → Bool, (∀ i b, prescribed i = some b → bits i = b) ∧
      ∀ i ∈ tests shape heads, |(testValue P layout shape bits i : ℝ) -
        mean P layout shape prescribed i| < z := by
  classical
  let bad (i : TestIndex Row Color V) (bits : Fin n → Bool) :=
    decide (z ≤ |(testValue P layout shape bits i : ℝ) - mean P layout shape prescribed i|)
  obtain ⟨bits, agrees, avoids⟩ := exists_avoiding_with_prescribed prescribed ((tests shape heads).map bad)
    (2 * rate length z) (fun e he => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      simpa [bad, ← mass_toReal] using test_deviation P layout shape prescribed length rows colors positive z hz i)
    (by simpa using total)
  refine ⟨bits, agrees, fun i hi => ?_⟩
  exact lt_of_not_ge (of_decide_eq_false (avoids (bad i) (List.mem_map_of_mem hi)))

end WeakTotalColoring.Rainbow.CutSampling

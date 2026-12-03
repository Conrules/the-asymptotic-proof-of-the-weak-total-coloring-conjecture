import WeakTotalColoring.RainbowCutSampling
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring.Rainbow.CutSampling

open FiniteProbability BinaryCoordinateMixing

universe u v w a b

private theorem expectation_countP_cons {Ω : Type u} {A : Type v}
    (P : FiniteProbability Ω) (x : A) (xs : List A) (hit : A → Ω → Bool) :
    P.toReal.expectation (fun bits => ((x :: xs).countP fun y => hit y bits : ℝ)) =
      (P.mass (hit x) : ℝ) + P.toReal.expectation (fun bits => (xs.countP fun y => hit y bits : ℝ)) := by
  rw [← P.expectation_toReal_indicator (hit x), ← RealFiniteProbability.expectation_add]
  congr 1
  funext bits
  cases hx : hit x bits <;> simp [hx, add_comm]

/-- The terms outside the free-coordinate calculation incur at most one
unit of error each. Missing cells contribute zero. -/
theorem expectation_countP_window {Ω : Type u} {A : Type v} (P : FiniteProbability Ω)
    (xs : List A) (present exceptional : A → Bool) (hit : A → Ω → Bool) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (absent : ∀ x ∈ xs, present x = false → ∀ bits, hit x bits = false)
    (free : ∀ x ∈ xs, present x = true → exceptional x = false → (P.mass (hit x) : ℝ) = q) :
    |P.toReal.expectation (fun bits => (xs.countP fun x => hit x bits : ℝ)) -
        q * xs.countP present| ≤ (xs.countP exceptional : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => absent y (List.mem_cons_of_mem _ hy))
      (fun y hy => free y (List.mem_cons_of_mem _ hy))
    have head : |(P.mass (hit x) : ℝ) - q * (if present x then 1 else 0)| ≤
        (if exceptional x then 1 else 0) := by
      have h0 : (0 : ℝ) ≤ (P.mass (hit x) : ℝ) := by exact_mod_cast P.mass_nonneg (hit x)
      have h1 : (P.mass (hit x) : ℝ) ≤ 1 := by exact_mod_cast P.mass_le_one (hit x)
      cases hp : present x
      · have he : hit x = fun _ => false := funext (absent x List.mem_cons_self hp)
        cases exceptional x <;> simp [he, mass_const]
      · cases hb : exceptional x
        · simp [free x List.mem_cons_self hp hb]
        · simp only [↓reduceIte, mul_one, abs_le]
          constructor <;> linarith
    rw [expectation_countP_cons]
    have split (p : A → Bool) :
        ((x :: xs).countP p : ℝ) = (if p x then 1 else 0) + (xs.countP p : ℝ) := by
      cases h : p x <;> simp [h, add_comm]
    rw [split present, split exceptional, mul_add]
    let a := (P.mass (hit x) : ℝ) - q * (if present x then 1 else 0)
    let b := P.toReal.expectation (fun bits => (xs.countP fun y => hit y bits : ℝ)) -
      q * xs.countP present
    have reassociate : (P.mass (hit x) : ℝ) +
        P.toReal.expectation (fun bits => (xs.countP fun y => hit y bits : ℝ)) -
        (q * (if present x then 1 else 0) + q * xs.countP present) = a + b := by
      dsimp [a, b]
      ring
    rw [reassociate]
    exact (abs_add_le a b).trans (add_le_add head tail)

private theorem remainingWeight_two : (remainingWeight 2 : ℝ) = 1 / 4 := by
  norm_num [remainingWeight]

private theorem remainingWeight_three : (remainingWeight 3 : ℝ) = 1 / 8 := by
  norm_num [remainingWeight]

variable {n : Nat} {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (layout : Layout V Color n) (prescribed : Fin n → Option Bool)

def blockedHead (M : Matrix Row Color V) (r : Row) (c : Color) : Bool :=
  (M r c).any (fun h => (prescribed (layout.vertex h)).isSome)

theorem expectation_row_degree (shape : Shape Row Color) (r : Row) (side : Bool)
    (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    |(law prescribed).toReal.expectation (fun bits =>
        (shape.colors.countP fun c => rowHit M layout r c side bits : ℝ)) -
          (1 / 4 : ℝ) * Matrix.rowDegree shape M r| ≤
      (shape.colors.countP (blockedHead layout prescribed M r) : ℝ) := by
  apply expectation_countP_window _ _ _ _ _ _ (by norm_num) (by norm_num)
  · intro c _ absent bits
    cases hc : M r c <;> simp_all [rowHit, Matrix.pointsAcross]
  · intro c _ present free
    cases hc : M r c with
    | none => simp [hc] at present
    | some h =>
      have hf : prescribed (layout.vertex h) = none := by simpa [blockedHead, hc] using free
      rw [rowHit_mass_of_free layout prescribed (show M.Cell r c h from hc) side (colorsFree c) hf]
      exact remainingWeight_two

theorem expectation_column_degree (shape : Shape Row Color) (c : Color) (side : Bool) :
    |(law prescribed).toReal.expectation (fun bits =>
        (shape.rows.countP fun r => columnHit P layout r c side bits : ℝ)) -
          (1 / 4 : ℝ) * Matrix.columnDegree shape M c| ≤
      (shape.rows.countP (fun r => (prescribed (layout.vertex (P.vertex r))).isSome ||
        blockedHead layout prescribed M r c) : ℝ) := by
  apply expectation_countP_window _ _ _ _ _ _ (by norm_num) (by norm_num)
  · intro r _ absent bits
    cases hc : M r c <;> simp_all [columnHit, Matrix.pointsAcross]
  · intro r _ present free
    cases hc : M r c with
    | none => simp [hc] at present
    | some h =>
      have hf : prescribed (layout.vertex (P.vertex r)) = none ∧ prescribed (layout.vertex h) = none := by
        simpa [blockedHead, hc] using free
      rw [columnHit_mass_of_free P layout prescribed (show M.Cell r c h from hc) side hf.1 hf.2]
      exact remainingWeight_two

include P in
theorem expectation_row_codegree (shape : Shape Row Color) {r s : Row} (distinct : r ≠ s)
    (side : Bool) (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    |(law prescribed).toReal.expectation (fun bits =>
        (shape.colors.countP fun c => rowPairHit M layout r s c side bits : ℝ)) -
          (1 / 8 : ℝ) * Matrix.rowCodegree shape M r s| ≤
      (shape.colors.countP (fun c => blockedHead layout prescribed M r c ||
        blockedHead layout prescribed M s c) : ℝ) := by
  apply expectation_countP_window _ _ _ _ _ _ (by norm_num) (by norm_num)
  · intro c _ absent bits
    cases hr : M r c <;> cases hs : M s c <;> simp_all [rowPairHit, Matrix.pointsAcross]
  · intro c _ present free
    cases hr : M r c <;> cases hs : M s c <;> try simp [hr, hs] at present
    rename_i h k
    have hf : prescribed (layout.vertex h) = none ∧ prescribed (layout.vertex k) = none := by
      simpa [blockedHead, hr, hs] using free
    rw [rowPairHit_mass_of_free P layout prescribed distinct (show M.Cell r c h from hr)
      (show M.Cell s c k from hs) side (colorsFree c) hf]
    exact remainingWeight_three

theorem expectation_column_codegree (shape : Shape Row Color) {c d : Color} (distinct : c ≠ d)
    (side : Bool) :
    |(law prescribed).toReal.expectation (fun bits =>
        (shape.rows.countP fun r => columnPairHit P layout r c d side bits : ℝ)) -
          (1 / 8 : ℝ) * Matrix.columnCodegree shape M c d| ≤
      (shape.rows.countP (fun r => (prescribed (layout.vertex (P.vertex r))).isSome ||
        (blockedHead layout prescribed M r c || blockedHead layout prescribed M r d)) : ℝ) := by
  apply expectation_countP_window _ _ _ _ _ _ (by norm_num) (by norm_num)
  · intro r _ absent bits
    cases hc : M r c <;> cases hd : M r d <;> simp_all [columnPairHit, Matrix.pointsAcross]
  · intro r _ present free
    cases hc : M r c <;> cases hd : M r d <;> try simp [hc, hd] at present
    rename_i h k
    have hf : prescribed (layout.vertex (P.vertex r)) = none ∧
        prescribed (layout.vertex h) = none ∧ prescribed (layout.vertex k) = none := by
      simpa [blockedHead, hc, hd] using free
    rw [columnPairHit_mass_of_free P layout prescribed distinct (show M.Cell r c h from hc)
      (show M.Cell r d k from hd) side hf.1 hf.2]
    exact remainingWeight_three

end WeakTotalColoring.Rainbow.CutSampling

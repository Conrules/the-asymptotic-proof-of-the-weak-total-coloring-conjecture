import Std

namespace WeakTotalColoring
namespace HeavyItems

private def sumSquares (entries : List Int) : Int := (entries.map fun t => t * t).sum

private def squaredDistances (x : Int) (entries : List Int) : Int :=
  sumSquares (entries.map (fun y => x - y))

private theorem sumSquares_nonneg (entries : List Int) : 0 ≤ sumSquares entries := by
  induction entries with
  | nil => decide
  | cons a entries ih =>
    have nonneg : 0 ≤ a * a := by
      rcases Int.le_total 0 a with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    change 0 ≤ a * a + sumSquares entries
    omega

private theorem squaredDistances_identity (x : Int) (entries : List Int) :
    squaredDistances x entries = (entries.length : Int) * x * x - 2 * x * entries.sum + sumSquares entries := by
  induction entries with
  | nil => simp [squaredDistances, sumSquares]
  | cons a entries ih =>
    change (x - a) * (x - a) + squaredDistances x entries =
      (entries.length + 1 : Int) * x * x - 2 * x * (a + entries.sum) + (a * a + sumSquares entries)
    rw [ih]
    grind

/-- Cauchy--Schwarz for the finite list of column-incidence counts used in Section 13. -/
theorem square_sum_le (entries : List Int) : entries.sum * entries.sum ≤
    (entries.length : Int) * (entries.map fun t => t * t).sum := by
  change entries.sum * entries.sum ≤ (entries.length : Int) * sumSquares entries
  induction entries with
  | nil => decide
  | cons a entries ih =>
    have nonneg : 0 ≤ squaredDistances a entries := sumSquares_nonneg _
    have difference :
        (entries.length + 1 : Int) * (a * a + sumSquares entries) - (a + entries.sum) * (a + entries.sum) =
          (entries.length : Int) * sumSquares entries - entries.sum * entries.sum + squaredDistances a entries := by
      rw [squaredDistances_identity]
      grind
    change (a + entries.sum) * (a + entries.sum) ≤
      (entries.length + 1 : Int) * (a * a + sumSquares entries)
    omega

/-- Arithmetic step in the heavy-vertex count. If the total incidences `inc`
are bounded by Cauchy--Schwarz and by the pairwise codegree bound, fewer than
`2 * columns` incidences are forced unless the codegree scale is too large. -/
theorem heavy_incidence_bound (rows columns threshold codegree inc : Nat)
    (lower : rows * threshold < inc)
    (moment : inc * inc ≤ columns * (inc + rows * (rows - 1) * codegree))
    (small : 2 * columns * codegree ≤ threshold * threshold) : inc ≤ 2 * columns := by
  by_cases before : inc ≤ 2 * columns
  · exact before
  exfalso
  have incPos : 0 < inc := by omega
  have linearPart : 2 * columns * inc < inc * inc :=
    Nat.mul_lt_mul_of_pos_right (by omega) incPos
  have first : (rows * threshold) * (rows * threshold) ≤ inc * (rows * threshold) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt lower)
  have second : inc * (rows * threshold) < inc * inc :=
    Nat.mul_lt_mul_of_pos_left lower incPos
  have quadraticPart : (rows * threshold) * (rows * threshold) < inc * inc :=
    Nat.lt_of_le_of_lt first second
  have pairMonotone : rows * (rows - 1) ≤ rows * rows := Nat.mul_le_mul_left _ (by omega)
  have pairs : 2 * columns * (rows * (rows - 1) * codegree) ≤ (rows * threshold) * (rows * threshold) := by
    calc
      _ ≤ 2 * columns * (rows * rows * codegree) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pairMonotone)
      _ = (rows * rows) * (2 * columns * codegree) := by grind
      _ ≤ (rows * rows) * (threshold * threshold) := Nat.mul_le_mul_left _ small
      _ = _ := by grind
  have twoMoments := Nat.mul_le_mul_left 2 moment
  have expand : 2 * (columns * (inc + rows * (rows - 1) * codegree)) =
      2 * columns * inc + 2 * columns * (rows * (rows - 1) * codegree) := by grind
  rw [expand] at twoMoments
  omega

end HeavyItems
end WeakTotalColoring

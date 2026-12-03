import Std

namespace WeakTotalColoring
namespace StarOccupancy

/-- For a family of weighted paths and cycles, leaf occupancy equals arc
weight plus total weight of paths. A singleton contributes one path and no arc. -/
theorem occupation_eq_arc_plus_path {A : Type} (operations : List A) (weight : A → Rat)
    (leaves arcs : A → Nat) (isPath : A → Bool)
    (shape : ∀ p ∈ operations, leaves p = arcs p + (if isPath p then 1 else 0)) :
    (operations.map fun p => weight p * (leaves p : Rat)).sum =
      (operations.map fun p => weight p * (arcs p : Rat)).sum +
      (operations.map fun p => if isPath p then weight p else 0).sum := by
  induction operations with
  | nil => simp [Rat.add_zero]
  | cons p rest ih =>
    have hp := shape p List.mem_cons_self
    have tail := ih (fun q hq => shape q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, hp, Rat.natCast_add]
    rw [tail]
    cases isPath p <;> simp [Rat.mul_add, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm, Rat.add_zero, Rat.zero_add]

/-- The numerical estimate in the proof of Lemma 10.4 from the tail, center,
and occupancy bounds after cutting and discarding auxiliary singleton paths.
The loss 0.00099 is `2 * 0.99 / 2000` per unit of degree. -/
theorem shared_occupation_bound (D reserve oldTail oldCenter internalWeight retainedCenter
    pathWeight auxiliaryWeight : Rat)
    (large : 10000 ≤ D)
    (fewReserve : reserve ≤ 0.0001 * D)
    (initial : 1.01079 * D ≤ oldTail + oldCenter)
    (tailLoss : oldTail - 0.0002 * D - 0.99 * reserve - 0.00099 * D ≤ internalWeight)
    (centerLoss : oldCenter - 0.99 * reserve - 0.00099 * D ≤ retainedCenter)
    (occupancy : pathWeight + retainedCenter ≤ D + D / (D - reserve) + 0.99 * reserve)
    (auxiliary : auxiliaryWeight ≤ 0.99 * reserve)
    (pathNonneg : 0 ≤ pathWeight) (auxNonneg : 0 ≤ auxiliaryWeight)
    (internalUpper : internalWeight ≤ 0.99 * D) :
    let u := internalWeight / D
    0.008 ≤ u ∧ u ≤ 0.99 ∧ pathWeight + auxiliaryWeight ≤ (u - 0.008) * D := by
  have positive : 0 < D := by grind
  have denominator : 0 < D - reserve := by grind
  have ratio : D / (D - reserve) ≤ 2 := by
    apply Rat.not_lt.mp
    intro h
    have tooLarge := (Rat.lt_div_iff denominator).mp h
    grind
  have shared : pathWeight + auxiliaryWeight ≤ internalWeight - 0.008 * D := by
    grind
  have enoughInternal : (0.008 : Rat) * D ≤ internalWeight :=
    (Rat.le_iff_sub_nonneg _ _).mpr (Rat.le_trans (Rat.add_nonneg pathNonneg auxNonneg) shared)
  dsimp only
  constructor
  · apply Rat.not_lt.mp
    intro h
    exact (Rat.not_lt.mpr enoughInternal) ((Rat.div_lt_iff positive).mp h)
  constructor
  · apply Rat.not_lt.mp
    intro h
    exact (Rat.not_lt.mpr internalUpper) ((Rat.lt_div_iff positive).mp h)
  · have expand : (internalWeight / D - 0.008) * D = internalWeight / D * D - 0.008 * D := by grind
    rw [expand, Rat.div_mul_cancel (Rat.ne_of_gt positive)]
    exact shared

end StarOccupancy
end WeakTotalColoring

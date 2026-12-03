import WeakTotalColoring.RainbowCut

namespace WeakTotalColoring.Rainbow.Matrix

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w} {Exterior : Type a}
variable {before after : Matrix Row Color Head}

theorem onSide_restricts (h : after.Restricts before) (rowBit : Row → Bool) (colorBit : Color → Bool)
    (headBit : Head → Bool) (b : Bool) :
    (after.onSide rowBit colorBit headBit b).Restricts (before.onSide rowBit colorBit headBit b) := by
  intro r c z hit
  exact (onSide_cell_iff before rowBit colorBit headBit b r c z).mpr
    (h _ _ _ ((onSide_cell_iff after rowBit colorBit headBit b r c z).mp hit))

variable [DecidableEq Color]
variable (shape : Shape Row Color) (M : Matrix Row Color Head)
variable (external : Row → List Exterior) (assigned : Exterior → Option Color)
variable (rowBit : Row → Bool) (colorBit : Color → Bool) (headBit : Head → Bool) (b : Bool)

private def assignmentOnSide (x : Exterior) : Option {c // colorBit c = b} :=
  (assigned x).bind fun c => if h : colorBit c = b then some ⟨c, h⟩ else none

omit [DecidableEq Color] in
private theorem assignmentOnSide_eq (c : {c // colorBit c = b}) (x : Exterior) :
    assignmentOnSide assigned colorBit b x = some c ↔ assigned x = some c.val := by
  unfold assignmentOnSide
  cases hx : assigned x with
  | none => simp
  | some d =>
    simp only [Option.bind_some, Option.some.injEq]
    constructor
    · intro h
      split at h
      · exact congrArg Subtype.val (Option.some.inj h)
      · contradiction
    · rintro rfl
      rw [dif_pos c.property]

private theorem assignmentOnSide_test (c : {c // colorBit c = b}) :
    (fun x => decide (assignmentOnSide assigned colorBit b x = some c)) =
      (fun x => decide (assigned x = some c.val)) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using assignmentOnSide_eq assigned colorBit b c x

/-- Restricting to one side commutes with deleting cells that conflict
with previously assigned exterior neighbors. -/
theorem onSide_eraseExteriorConflicts :
    (eraseExteriorConflicts external assigned M).onSide rowBit colorBit headBit b =
      eraseExteriorConflicts (fun r => external r.val) (assignmentOnSide assigned colorBit b)
        (M.onSide rowBit colorBit headBit b) := by
  funext r c
  unfold eraseExteriorConflicts erase exteriorConflict onSide
  dsimp only
  simp only [assignmentOnSide_test assigned colorBit b c]
  by_cases keep : (!(external r.val).any (fun x => decide (assigned x = some c.val))) = true <;> simp [keep]

/-- Both initial and later light-footprint budgets transfer to an
actual cut side. For a column, the side counts only a subset of rows. -/
theorem sideLossBound_eraseExteriorConflicts {rowBudget columnBudget : Nat}
    (rowBound : ∀ r, (external r).length ≤ rowBudget)
    (columnBound : ∀ c, exteriorFootprint external assigned shape c ≤ columnBudget) :
    LossBound (shape.onSide rowBit colorBit b) (M.onSide rowBit colorBit headBit b)
      ((eraseExteriorConflicts external assigned M).onSide rowBit colorBit headBit b) rowBudget columnBudget := by
  rw [onSide_eraseExteriorConflicts M external assigned rowBit colorBit headBit b]
  apply lossBound_eraseExteriorConflicts
  · intro r
    exact rowBound r.val
  · intro c
    unfold exteriorFootprint
    simp only [assignmentOnSide_test assigned colorBit b c]
    exact Nat.le_trans (Shape.sum_rows_onSide_le shape rowBit colorBit b
      (fun r => (external r).countP (fun x => decide (assigned x = some c.val)))) (columnBound c.val)

end WeakTotalColoring.Rainbow.Matrix

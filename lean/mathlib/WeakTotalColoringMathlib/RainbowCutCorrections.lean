import WeakTotalColoring.RainbowCutBalance
import WeakTotalColoringMathlib.RainbowCutHeads

namespace WeakTotalColoring.Rainbow.CutSampling

universe u v w a
variable {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable [DecidableEq V] {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (shape : Shape Row Color)

private theorem countP_eq_filter_card {A : Type u} [DecidableEq A] {xs : List A} (nd : xs.Nodup)
    (p : A → Bool) : xs.countP p = (xs.toFinset.filter (fun x => p x = true)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_filter]
  exact (List.toFinset_card_of_nodup (nd.filter _)).symm

include P in
private theorem changed_head_rows_le (h : V) (before after : Color → Bool) :
    shape.rows.countP (fun r => (headColor shape M r h).any (fun c => decide (before c ≠ after c))) ≤
      changedCount shape.colors before after := by
  classical
  rw [countP_eq_filter_card shape.rows_nodup]
  change _ ≤ shape.colors.countP (fun c => decide (before c ≠ after c))
  rw [countP_eq_filter_card shape.colors_nodup]
  let source := shape.rows.toFinset.filter (fun r =>
    (headColor shape M r h).any (fun c => decide (before c ≠ after c)) = true)
  let target := shape.colors.toFinset.filter (fun c => before c ≠ after c)
  have found (r : Row) (hr : r ∈ source) : ∃ c, headColor shape M r h = some c ∧ before c ≠ after c := by
    have reading := (Finset.mem_filter.mp hr).2
    cases hc : headColor shape M r h <;> simp_all
  have htarget : (shape.colors.toFinset.filter (fun c => decide (before c ≠ after c) = true)) = target := by
    ext c
    simp [target]
  rw [htarget]
  have maps : Set.MapsTo (fun r => headColor shape M r h) (source : Set Row) (target.image some : Set (Option Color)) := by
    intro r hr
    obtain ⟨c, cell, changed⟩ := found r hr
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (shape.mem_colors c), changed⟩, cell.symm⟩
  have injective : Set.InjOn (fun r => headColor shape M r h) (source : Set Row) := by
    intro r hr s _ same
    obtain ⟨c, cell, _⟩ := found r hr
    exact P.proper.2 r s c h (headColor_sound shape cell) (headColor_sound shape (same.symm.trans cell))
  exact (Finset.card_le_card_of_injOn _ maps injective).trans Finset.card_image_le

include P in
/-- One recolored column can add at most one occurrence of a fixed
head, since a head's cells form a matching. -/
theorem headMultiplicity_balanced_le (rowBit : Row → Bool) (before after : Color → Bool)
    (headBit : V → Bool) (side : Bool) (head : {h // headBit h ≠ side}) :
    Matrix.headMultiplicity (shape.onSide rowBit after side) (M.onSide rowBit after headBit side) head ≤
      shape.rows.countP (fun r => decide (rowBit r = side) &&
        (headColor shape M r head.val).any (fun c => decide (before c = side))) +
        changedCount shape.colors before after := by
  rw [headMultiplicity_onSide_eq_count P]
  refine (countP_le_of_changes shape.rows _ _
    (fun r => (headColor shape M r head.val).any (fun c => decide (before c ≠ after c))) ?_).trans
    (Nat.add_le_add_left (changed_head_rows_le P shape head.val before after) _)
  intro r unchanged
  cases hc : headColor shape M r head.val with
  | none => simp
  | some c =>
    have hEq : before c = after c := by simpa [hc] using unchanged
    simp [hEq]

end WeakTotalColoring.Rainbow.CutSampling

import WeakTotalColoringMathlib.DenseBlockMatrix

namespace WeakTotalColoring.NeutralSelection

open Rainbow
open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [DecidableEq C] {G : Graph V} (old : EdgeColoring G C)
variable (missing : V → C) (block : V → B) (eligible : Finset V)
variable (data : BlockData V C) (bits : Bits V) (b : B)
variable (within : ∀ x ∈ data.rows, block x = b)
variable (available : ∀ x ∈ data.rows, x ∈ eligible → missing x ∈ data.colors)
variable (keep : V → C → Prop)

local notation "remaining" => residualBlock G missing block eligible data bits b within available keep

theorem residual_supported (x : V) (c : C) :
    (remaining).supported old x c ↔ data.supported old x c ∧ keep x c := by
  change ((data.allowed x c ∧ keep x c) ∧ ∃ z ∈ data.heads, old.HeadCell x c z) ↔ _
  unfold BlockData.supported
  tauto

/-- Equal row and column deletion preserves the additive degree loss
of each surviving row, up to its new exterior restrictions. -/
theorem residual_row_coverage (x : (remaining).Row) {initial new : Nat}
    (initialLoss : (data.colors.filter (fun c => ¬ data.supported old x c)).card ≤ initial)
    (newLoss : ((remaining).colors.filter (fun c => ¬ keep x c)).card ≤ new) :
    (remaining).shape.colors.length ≤ Matrix.rowDegree (remaining).shape ((remaining).matrix old) x + (initial+new) := by
  have incl : (remaining).colors.filter (fun c => ¬ (remaining).supported old x c) ⊆
      data.colors.filter (fun c => ¬ data.supported old x c) ∪
        (remaining).colors.filter (fun c => ¬ keep x c) := by
    intro c hc
    obtain ⟨left,lost⟩ := Finset.mem_filter.mp hc
    by_cases prior : data.supported old x c
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨left, fun h => ?_⟩
      exact lost ((residual_supported old missing block eligible data bits b within available keep _ _).mpr ⟨prior,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp left).1,prior⟩)
  have loss := (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add initialLoss newLoss))
  rw [← (remaining).matrix_row_loss old x]
  exact Nat.add_le_add_left loss _

theorem residual_column_coverage (c : (remaining).Column) {initial new : Nat}
    (initialLoss : (data.rows.filter (fun x => ¬ data.supported old x c)).card ≤ initial)
    (newLoss : ((remaining).rows.filter (fun x => ¬ keep x c)).card ≤ new) :
    (remaining).shape.rows.length ≤ Matrix.columnDegree (remaining).shape ((remaining).matrix old) c + (initial+new) := by
  have incl : (remaining).rows.filter (fun x => ¬ (remaining).supported old x c) ⊆
      data.rows.filter (fun x => ¬ data.supported old x c) ∪
        (remaining).rows.filter (fun x => ¬ keep x c) := by
    intro x hx
    obtain ⟨left,lost⟩ := Finset.mem_filter.mp hx
    by_cases prior : data.supported old x c
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨left, fun h => ?_⟩
      exact lost ((residual_supported old missing block eligible data bits b within available keep _ _).mpr ⟨prior,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp left).1,prior⟩)
  have loss := (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add initialLoss newLoss))
  rw [← (remaining).matrix_column_loss old c]
  exact Nat.add_le_add_left loss _

theorem residual_matrix_head_slack (mean : ℝ)
    (nonneg : 0 ≤ ((remaining).rows.card:ℝ)-0.9*mean)
    (slack : ∀ z ∈ data.heads,
      ((headMatching G old data.rows data.colors z data.allowed).survivors
        (kept G missing block eligible) (selectedColor G missing block eligible data.rows) bits : ℝ) ≤
        ((remaining).rows.card:ℝ)-0.9*mean) (z : V) :
    (Matrix.headMultiplicity (remaining).shape ((remaining).matrix old) z : ℝ) ≤
      ((remaining).rows.card:ℝ)-0.9*mean := by
  by_cases hz : z ∈ (remaining).heads
  · have checked := ((remaining).matrix_head_count_le old z).trans
      (residual_head_card_le missing block eligible data bits old b within available keep z)
    exact (show (Matrix.headMultiplicity (remaining).shape ((remaining).matrix old) z : ℝ) ≤ _ by
      exact_mod_cast checked).trans (slack z hz)
  · rw [(remaining).matrix_head_count_of_outside old z hz, Nat.cast_zero]
    exact nonneg

end
end WeakTotalColoring.NeutralSelection

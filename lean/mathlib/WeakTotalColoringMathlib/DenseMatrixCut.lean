import WeakTotalColoringMathlib.DenseBlockMatrix
import WeakTotalColoringMathlib.RainbowBlockCompletion
import WeakTotalColoringMathlib.RainbowCutScales

namespace WeakTotalColoring.NeutralSelection.BlockData

open Rainbow Rainbow.CutSampling
open scoped Classical
noncomputable section

universe u v

/-- A balanced residual matrix admits the manuscript's physical cut
with one dyadic deviation bound and the true preassigned vertex bits. -/
theorem eventually_matrix_cut :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C] {G : Graph V}
      (old : EdgeColoring G C) (data : BlockData V C)
      (fixed : V → Option Bool) (loss : Nat) (mean : ℝ),
      data.colors.card ≤ D+1 →
      data.heads.card ≤ 2*D →
      (∀ x : data.Row, (data.colors.filter (fun c => ¬ data.supported old x c)).card ≤ loss) →
      (∀ c : data.Column, (data.rows.filter (fun x => ¬ data.supported old x c)).card ≤ loss) →
      (∀ z : V, (Matrix.headMultiplicity data.shape (data.matrix old) z:ℝ) ≤ (data.rows.card:ℝ)-0.9*mean) →
      ∃ (vertexBit : V → Bool) (colorBit : data.Column → Bool),
        (∀ v bit, fixed v = some bit → vertexBit v = bit) ∧
        ∀ bit, BalancedSide (data.presentation old) data.shape vertexBit colorBit bit
          (cutDeviation D+3*(G.vertices.countP (fun v => (fixed v).isSome):ℝ)) loss
          ⌊(data.rows.card:ℝ)-0.9*mean⌋₊ := by
  obtain ⟨D₀,pos,cert⟩ := eventually_cut_union_bound_wide_heads.{u,v,u}
  refine ⟨D₀,pos,?_⟩
  intro D large V C _ _ G old data fixed loss mean colors heads rowsGood columnsGood slack
  have sizeColors : data.shape.colors.length ≤ D+1 := data.shape_colors.trans_le colors
  have sizeRows : data.shape.rows.length ≤ D+1 := data.shape_balanced.trans_le sizeColors
  have sizeHeads : data.heads.toList.length ≤ 2*D := by simpa only [Finset.length_toList] using heads
  have cover (r : data.Row) (c : data.Column) (z : V)
      (cell : (data.matrix old).Cell r c z) : z ∈ data.heads.toList :=
    Finset.mem_toList.mpr ((data.matrix_cell_iff old r c z).mp cell).2.1
  exact exists_prescribed_balanced_cut (data.presentation old) data.shape fixed data.heads.toList loss
    ⌊(data.rows.card:ℝ)-0.9*mean⌋₊ (D+1) data.shape_balanced sizeRows (Nat.succ_pos _)
    cover
    (fun r => by rw [← data.matrix_row_loss old r]; exact Nat.add_le_add_left (rowsGood r) _)
    (fun c => by rw [← data.matrix_column_loss old c]; exact Nat.add_le_add_left (columnsGood c) _)
    (fun z => Nat.le_floor (slack z)) (cutDeviation D) (cutDeviation_positive D)
    (cert D large data.shape data.heads.toList sizeRows sizeColors sizeHeads)

end
end WeakTotalColoring.NeutralSelection.BlockData

import WeakTotalColoringMathlib.NeutralResidualStage
import WeakTotalColoringMathlib.DenseResidualCompletion

namespace WeakTotalColoring.NeutralSelection.ResidualStage

open DenseAssignments PointChoices Rainbow Rainbow.CutSampling GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] {G : Graph V} {D : Nat}
variable {old : EdgeColoring G (Fin (D+1))} {earlier : Selection old}
variable {blocks : B → Finset V} {data : B → BlockData V (Fin (D+1))}
variable {A J W L M rowLoss columnLoss : Nat}

/-- Transport the unchanged pins and prior arcs across the neutral
selection, and supply the physical residual matrices to the final
dense matching problem. -/
def toResidualBlocks (stage : ResidualStage earlier blocks data A rowLoss columnLoss)
    (owner : V → B) (fixed : B → V → Option Bool) (sparseBit : V → Bool)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (ownerEq : ∀ b x, x ∈ blocks b → owner x = b)
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (headsInside : ∀ b, (data b).heads ⊆ blocks b)
    (cover : ∀ x, earlier.Domain x ∨ ∃ b, x ∈ (data b).rows)
    (fresh : ∀ b x, x ∈ (data b).rows → ¬ earlier.Domain x)
    (clearHeads : ∀ b z, z ∈ (data b).heads → ∀ x, ¬ earlier.HasArc x z)
    (clearColors : ∀ b x c, (data b).allowed x c → allowedBy earlier x c)
    (sparseCrossing : ∀ x z, earlier.HasArc x z → (∀ b, x ∉ blocks b) → sparseBit x ≠ sparseBit z)
    (densePins : ∀ x z, earlier.HasArc x z → ∀ b, x ∈ blocks b →
      z ∈ blocks b ∧ ∃ a c, fixed b x = some a ∧ fixed b z = some c ∧ a ≠ c)
    (headsUpper : ∀ b, (data b).heads.card ≤ 2*D)
    (lossSmall : ((max rowLoss columnLoss : Nat) : ℝ) ≤ (matchingTolerance D A J : ℝ)*(D : ℝ)/1000)
    (pinSmall : ∀ b, (G.vertices.countP (fun x => (fixed b x).isSome) : ℝ) ≤
      (matchingTolerance D A J : ℝ)*(D : ℝ)/1000)
    (exteriorSmall : ((max W L : Nat) : ℝ) ≤ (matchingTolerance D A J : ℝ)*(D : ℝ)/1000)
    (exteriorRows : ∀ b x, x ∈ (data b).rows → (neighbors G x \ blocks b).card ≤ W)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤ M) :
    ResidualBlocks old B A J W L M where
  points := blocks
  owner := owner
  data := stage.after
  fixed := fixed
  mean := stage.mean
  loss := fun _ => max rowLoss columnLoss
  earlier := earlier.merge stage.neutral stage.compatible
  sparseBit := sparseBit
  apart := apart
  owner_eq := ownerEq
  rowsInside := fun b => (stage.after_rows_subset b).trans (rowsInside b)
  headsInside := by intro b; rw [stage.heads]; exact headsInside b
  covered := by
    intro x
    rcases cover x with previous | ⟨b,row⟩
    · exact .inl ((Selection.merge_domain stage.compatible x).mpr (.inl previous))
    · by_cases picked : stage.neutral.Domain x
      · exact .inl ((Selection.merge_domain stage.compatible x).mpr (.inr picked))
      · refine .inr ⟨b, ?_⟩
        rw [stage.rows, Finset.mem_filter]
        exact ⟨row,picked⟩
  newRows := by
    intro b x hx selected
    have before := stage.after_rows_subset b hx
    have notNeutral : ¬ stage.neutral.Domain x := by
      rw [stage.rows, Finset.mem_filter] at hx
      exact hx.2
    exact ((Selection.merge_domain stage.compatible x).mp selected).elim (fresh b x before) notNeutral
  clearHeads := by
    intro b z hz x arc
    rw [stage.heads] at hz
    exact clearHeads b z hz x ((stage.merge_hasArc x z).mp arc)
  neighborColors := by
    intro b r c z cell x edge label
    have allowed := ((stage.after b).matrix_cell_iff old r c z).mp cell |>.1
    obtain ⟨prior,later⟩ := (stage.allowed b r.val c.val).mp allowed
    have noPrior := clearColors b r.val c.val prior x edge
    have noLater := later x edge
    change (earlier.colors.color x).or (stage.neutral.colors.color x) = some c.val at label
    cases hc : earlier.colors.color x with
    | none => exact noLater (by simpa only [hc, Option.none_or] using label)
    | some d => exact noPrior (by simpa only [hc, Option.some_or] using label)
  sparseCrossing := fun x z arc outside => sparseCrossing x z ((stage.merge_hasArc x z).mp arc) outside
  densePins := fun x z arc b inside => densePins x z ((stage.merge_hasArc x z).mp arc) b inside
  rowCount := stage.sizeLower
  colorCount := fun b => by simpa only [Fintype.card_fin] using Finset.card_le_univ (stage.after b).colors
  headCount := by intro b; rw [stage.heads]; exact headsUpper b
  meanLower := stage.meanLower
  rowLoss := fun b x => (stage.rowLoss_le b x.val x.property).trans (Nat.le_max_left _ _)
  columnLoss := fun b c => (stage.columnLoss_le b c.val c.property).trans (Nat.le_max_right _ _)
  headSlack := stage.headSlack
  lossSmall := fun _ => lossSmall
  pinSmall := pinSmall
  exteriorSmall := exteriorSmall
  exteriorRows := fun b x hx => exteriorRows b x (stage.after_rows_subset b hx)
  boundary := boundary

end
end WeakTotalColoring.NeutralSelection.ResidualStage

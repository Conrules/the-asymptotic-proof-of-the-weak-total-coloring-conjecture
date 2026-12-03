import WeakTotalColoringMathlib.RainbowBlockColoring

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection Rainbow
open scoped Classical
noncomputable section

universe u w
variable {V : Type u} {B : Type w} {G : Graph V} {D : Nat}
variable {old : EdgeColoring G (Fin (D+1))}
variable (blocks : B → Finset V) (owner : V → B) (bit : B → V → Bool)

/-- The earlier stages and the residual block assignments jointly
produce exactly the sparse and dense arc geometry needed in Section 9. -/
theorem totalColorable_of_completed_dense_blocks
    (data : B → BlockData V (Fin (D+1)))
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (headsInside : ∀ b, (data b).heads ⊆ blocks b)
    (blockOwner : ∀ b x, x ∈ blocks b → owner x = b)
    (earlier residual : Selection old) (compatible : earlier.Compatibility residual)
    (residual_domain : ∀ x, residual.Domain x ↔ ∃ b, x ∈ (data b).rows)
    (residual_arcs : ∀ x z, residual.HasArc x z →
      ∃ b, x ∈ (data b).rows ∧ z ∈ (data b).heads ∧ bit b x ≠ bit b z)
    (covered : ∀ x, earlier.Domain x ∨ ∃ b, x ∈ (data b).rows)
    (sparseBit : V → Bool)
    (sparseArcs : ∀ x z, earlier.HasArc x z → (∀ b, x ∉ blocks b) → sparseBit x ≠ sparseBit z)
    (denseArcs : ∀ x z, earlier.HasArc x z → ∀ b, x ∈ blocks b → z ∈ blocks b ∧ bit b x ≠ bit b z) :
    TotalColorable G (D+3) := by
  let p := earlier.merge residual compatible
  let dense := fun x => ∃ b, x ∈ blocks b
  let denseBit := fun x => bit (owner x) x
  have all (x : V) : p.Domain x :=
    (Selection.merge_domain compatible x).mpr ((covered x).imp id (residual_domain x).mpr)
  have localArc (x z : V) (arc : p.HasArc x z) (isDense : dense x) :
      ∃ b, x ∈ blocks b ∧ z ∈ blocks b ∧ bit b x ≠ bit b z := by
    rcases (Selection.merge_hasArc compatible x z).mp arc with oldArc | newArc
    · obtain ⟨b,inBlock⟩ := isDense
      exact ⟨b,inBlock,denseArcs x z oldArc b inBlock⟩
    · obtain ⟨b,rx,hz,cross⟩ := residual_arcs x z newArc
      exact ⟨b,rowsInside b rx,headsInside b hz,cross⟩
  apply p.totalColorable_of_sparse_dense_arcs all dense sparseBit denseBit
  · intro x z arc notDense
    rcases (Selection.merge_hasArc compatible x z).mp arc with oldArc | newArc
    · exact sparseArcs x z oldArc (fun b hx => notDense ⟨b,hx⟩)
    · obtain ⟨b,hx,_,_⟩ := residual_arcs x z newArc
      exact False.elim (notDense ⟨b,rowsInside b hx⟩)
  · intro x z arc isDense
    obtain ⟨b,_,hz,_⟩ := localArc x z arc isDense
    exact ⟨b,hz⟩
  · intro x z arc isDense
    obtain ⟨b,hx,hz,cross⟩ := localArc x z arc isDense
    exact fun h => cross (by simpa [denseBit,blockOwner b x hx,blockOwner b z hz] using h)

end
end WeakTotalColoring.DenseAssignments

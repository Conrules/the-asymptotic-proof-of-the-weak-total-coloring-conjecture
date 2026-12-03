import WeakTotalColoringMathlib.BalancedPartitionCut
import WeakTotalColoringMathlib.NarrowComplementGeometry
import WeakTotalColoringMathlib.NarrowRetarget
import WeakTotalColoringMathlib.SparseDenseScoreBridge
import WeakTotalColoringMathlib.NeutralCompletionScales
import WeakTotalColoringMathlib.SparseStartupSimultaneous
import WeakTotalColoringMathlib.SparseBlockRestrictions

namespace WeakTotalColoring

open DenseAssignments NeutralSelection PointChoices GraphFinsets ColorCut SparseStartup
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)}

def denseBoundaryConstant (scale : Nat) : Nat := 66*2^(scale+1)*2^scale

def denseNarrowWidth (D scale : Nat) : Nat := (dyadicDegreeRoot D scale)^(scale-1)

def denseHeavyThreshold (D scale : Nat) : Nat := (dyadicDegreeRoot D scale)^(scale-20)

def densePairThreshold (D scale : Nat) : Nat := (dyadicDegreeRoot D scale)^(scale-100)

def denseInitiallyModerateLoss (D J : Nat) : Nat := D/(D.log2+1)^(8*J+3)

theorem partition_size_scaled (partition : DenseDecomposition G D scale 400) (b : partition.Index) :
    D+1 ≤ (partition.blocks b).card+denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400) ∧
    (partition.blocks b).card ≤ D+1+denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400) := by
  have compare : 32*partition.radius ≤ denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400) := by
    have coeff : 32*2^(scale+1) ≤ denseBoundaryConstant scale := by
      unfold denseBoundaryConstant
      calc
        _ ≤ 66*2^(scale+1) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ _ := by
          simpa using Nat.mul_le_mul_left (66*2^(scale+1)) (Nat.one_le_pow scale 2 (by decide))
    calc
      _ ≤ 32*(2^(scale+1)*(dyadicDegreeRoot D scale)^(scale-400)) := Nat.mul_le_mul_left _ partition.radiusDyadic
      _ = (32*2^(scale+1))*(dyadicDegreeRoot D scale)^(scale-400) := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ coeff
  obtain ⟨lower,upper⟩ := partition.blocks_size b
  exact ⟨lower.trans (Nat.add_le_add_left compare _),upper.trans (Nat.add_le_add_left compare _)⟩

theorem partition_boundary_scaled (partition : DenseDecomposition G D scale 400)
    (degree : 0 < D) (fit : 400 ≤ scale) (b : partition.Index) :
    (∑ x ∈ partition.blocks b, (neighbors G x \ partition.blocks b).card) ≤
      denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(2*scale-400) := by
  rw [← exteriorWeight_sum_boundary]
  simpa only [denseBoundaryConstant, show (scale-400)+scale=2*scale-400 by omega] using
    partition.boundary_le_dyadic degree (by omega : 0 < scale) b

/-- The complement matching and narrow-column estimates associated with
the actual graph partition and its old edge coloring. -/
structure NarrowPartition (partition : DenseDecomposition G D scale 400)
    (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D) where
  pairs : partition.Index → Finset (Fin n × Fin n)
  legal : ∀ b, ComplementMatching.Valid G (partition.blocks b) (pairs b)
  covered : ∀ b, ComplementMatching.highExterior G (partition.blocks b) (densePairThreshold D scale) ⊆
    ComplementMatching.used (pairs b)
  lowEnd : ∀ b e, e ∈ pairs b →
    e.1 ∉ ComplementMatching.highExterior G (partition.blocks b) (densePairThreshold D scale) ∨
    e.2 ∉ ComplementMatching.highExterior G (partition.blocks b) (densePairThreshold D scale)
  enoughColors : ∀ b, (partition.blocks b).card ≤ (pairs b).card+D+1
  pairCount : ∀ b, (pairs b).card ≤ (dyadicDegreeRoot D scale)^(scale-200)
  narrowCount : ∀ b, (narrowFor (old := old) partition.blocks pairs (denseNarrowWidth D scale)
    (fun {b d} ne => partition.blocks_disjoint ne)).need b ≤ 8*denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-401)
  geometry :
    (narrowFor (old := old) partition.blocks pairs (denseNarrowWidth D scale) (fun {b d} ne => partition.blocks_disjoint ne)).NarrowGeometry
      old partition.sparse (old.missingColor regular) (fun _ => denseNarrowWidth D scale) (D/4)
      (denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400)+(dyadicDegreeRoot D scale)^(scale-200))
      (cutMissingCap 12000016 D)
      (4*denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400)*denseNarrowWidth D scale)
      (4*denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400))

set_option maxRecDepth 2048 in
theorem eventually_prepare_partition_narrow (scale : Nat) (fit : 401 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff, ∀ {n : Nat} {G : Graph (Fin n)}
      (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1)))
      (regular : G.Regular D),
      (∀ x c, ((neighbors G x).filter (fun y => old.missingColor regular y=c)).card ≤ cutMissingCap 12000016 D) →
      Nonempty (NarrowPartition partition old regular) := by
  obtain ⟨cutoff,positive,choose⟩ := ComplementMatching.eventually_narrow_handoff_geometry.{0} scale 100 1
    (denseBoundaryConstant scale) (by decide) (by decide) (by omega)
  refine ⟨cutoff,positive,?_⟩
  intro D large n G partition old regular missing
  obtain ⟨pairs,legal,covered,low,bounds,count,geometry⟩ :=
    choose D large old partition.blocks (fun {b d} ne => partition.blocks_disjoint ne) partition.sparse (old.missingColor regular)
      (cutMissingCap 12000016 D) regular (fun x hx => (partition.mem_sparse x).mp hx)
      (fun b => (partition_size_scaled partition b).1) (fun b => (partition_size_scaled partition b).2)
      (partition_boundary_scaled partition (positive.trans_le large) (by omega)) missing
  exact ⟨{ pairs := pairs
           legal := legal
           covered := covered
           lowEnd := low
           enoughColors := fun b => (bounds b).1
           pairCount := fun b => (bounds b).2
           narrowCount := count
           geometry := geometry }⟩

def denseSparseRestrictions (partition : DenseDecomposition G D scale 400)
    (old : EdgeColoring G (Fin (D+1))) (J : Nat) : SparseStartup.Restrictions partition.Index n D :=
  SparseStartup.blockRestrictions old partition.blocks partition.sparse
    (denseHeavyThreshold D scale) (denseInitiallyModerateLoss D J)

/-- Actual initial and terminal sparse choices and the selected narrow
cells, with the score bounds consumed by the dense stages. -/
structure CompletedSparsePrefix (partition : DenseDecomposition G D scale 400)
    (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
    (prepared : NarrowPartition partition old regular) (bits : Fin n → Bool) (J : Nat) where
  selection : Selection old
  domain : ∀ x, selection.Domain x ↔ x ∈ partition.sparse
  crosses : selection.Crosses bits
  proper : ∀ x y c, ((denseSparseRestrictions partition old J).sourceGraph G).Adj x y →
    selection.colors.color x=some c → selection.colors.color y=some c → False
  bans : ∀ x c, selection.colors.color x=some c → c ∉ (denseSparseRestrictions partition old J).forbidden x
  narrow : (narrowFor (old := old) partition.blocks prepared.pairs (denseNarrowWidth D scale)
    (fun {b d} ne => partition.blocks_disjoint ne)).Result old selection
  sparseHeads : ∀ b, (DenseAssignments.sparseHeads partition.blocks (sparse := selection) b).card ≤
    finalReplayBudget D scale
  sparseLight : ∀ b c, selectionLightScore selection (partition.blocks b)
    (fun x => exteriorWeight G (partition.blocks b) x ≤ denseHeavyThreshold D scale) c ≤ finalReplayBudget D scale
  sparseMissing : ∀ b, priorExteriorMissingScore (old.missingColor regular) selection (partition.blocks b) ≤
    finalReplayBudget D scale
  narrowLight : ∀ b c, selectionLightScore narrow.selection (partition.blocks b)
    (fun x => exteriorWeight G (partition.blocks b) x ≤ denseHeavyThreshold D scale) c ≤ finalReplayBudget D scale
  narrowMissing : ∀ b, priorExteriorMissingScore (old.missingColor regular) narrow.selection (partition.blocks b) ≤
    finalReplayBudget D scale

end
end WeakTotalColoring

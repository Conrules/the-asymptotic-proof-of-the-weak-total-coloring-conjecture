import WeakTotalColoringMathlib.EntropyMarkSets
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace WeakTotalColoring.EntropyReplay

open EntropyCompression
open scoped Classical BigOperators
noncomputable section

universe u w x y
variable {Variable : Type u} {Mark : Type w} {Test : Type x} {Bin : Type y}
variable [DecidableEq Variable] [DecidableEq Mark] [Fintype Test] [Fintype Bin]
variable (owner : Mark → Variable) (possible : Test → Bin → Finset Mark) (caps : Test → Bin → Nat)

def freshMarks (v : Variable) (key : Test × Bin) : Finset Mark :=
  (possible key.1 key.2).filter (fun m => owner m = v)

def localBins (v : Variable) (j : Nat) : Finset (Test × Bin) :=
  Finset.univ.filter (fun key => caps key.1 key.2 + 1 = j ∧ (freshMarks owner possible v key).Nonempty)

/-- A positive erasure record consists of the overflowing test/bin,
its mark for the newly assigned variable, and the remaining mark set. -/
abbrev MarkRecord (v : Variable) (j : Nat) :=
  Σ key : ↥(localBins owner possible caps v j),
    ↥(freshMarks owner possible v key.1) × ↥((possible key.1.1 key.1.2).powersetCard (j-1))

omit [DecidableEq Mark] in
theorem markRecord_card (v : Variable) (j : Nat) :
    Fintype.card (MarkRecord owner possible caps v j) =
      ∑ key ∈ localBins owner possible caps v j,
        (freshMarks owner possible v key).card * (possible key.1 key.2).card.choose (j-1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard]
  exact Finset.sum_coe_sort (localBins owner possible caps v j) (fun key : Test × Bin =>
    (freshMarks owner possible v key).card * (possible key.1 key.2).card.choose (j-1))

def MarkRecord.event {v : Variable} {j : Nat} (item : MarkRecord owner possible caps v j) :
    Erasures Variable Mark :=
  erasuresFromMarks owner (insert item.2.1.1 item.2.2.1)

def readMarkRecord {R : Nat} (v : Variable) (record : StepRecord R) : Erasures Variable Mark :=
  if record.size = 0 then []
  else if h : record.number.val < Fintype.card (MarkRecord owner possible caps v record.size) then
    let item := (Fintype.equivFin (MarkRecord owner possible caps v record.size)).symm ⟨record.number.val,h⟩
    MarkRecord.event owner possible caps item
  else []

theorem readMarkRecord_zero {R : Nat} (v : Variable) :
    readMarkRecord (R := R) owner possible caps v ⟨0,⟨0,by simp⟩⟩ = [] := by
  simp [readMarkRecord]

theorem readMarkRecord_surjective {R j : Nat} {v : Variable} (positive : 0 < j)
    (bound : Fintype.card (MarkRecord owner possible caps v j) ≤ R^j)
    (item : MarkRecord owner possible caps v j) :
    ∃ code : Fin (R^j), readMarkRecord owner possible caps v ⟨j,code⟩ =
      MarkRecord.event owner possible caps item := by
  let e := Fintype.equivFin (MarkRecord owner possible caps v j)
  let i := e item
  let code : Fin (R^j) := Fin.castLE bound i
  refine ⟨code, ?_⟩
  have h : code.val < Fintype.card (MarkRecord owner possible caps v j) := i.isLt
  unfold readMarkRecord
  simp only [Nat.ne_of_gt positive, if_false, dif_pos h]
  exact congrArg (MarkRecord.event owner possible caps) (e.symm_apply_apply item)

end
end WeakTotalColoring.EntropyReplay

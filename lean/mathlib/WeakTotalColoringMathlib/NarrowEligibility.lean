import WeakTotalColoringMathlib.NarrowCells
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices VirtualColoring

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C]
variable (old : EdgeColoring G C) (L : Layout B V C)

/-- Cells invalidated by a request at a particular head. -/
def cellsWithHead (b : B) (y : V) : Finset (Cell V C) :=
  (L.raw old b).filter (fun e => head old e = some y)

/-- Cells invalidated by a particular proposed color at an outside row. -/
def cellsByNeighborColor (b : B) (x : V) (color : C) : Finset (Cell V C) :=
  (L.raw old b).filter (fun e => e.2 = color ∧ G.Adj x e.1)

theorem cellsWithHead_card_le (b : B) (y : V) :
    (L.cellsWithHead old b y).card ≤ (L.narrowColors b).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    exact ((L.mem_raw old b e).mp (Finset.mem_filter.mp he).1).2.1
  · intro e he f hf color
    have eCell := (head_eq_some old e y).mp (Finset.mem_filter.mp he).2
    have fCell := (head_eq_some old f y).mp (Finset.mem_filter.mp hf).2
    exact Prod.ext (old.headCell_unique_row (color ▸ eCell) fCell) color

theorem cellsByNeighborColor_card_le_column (b : B) (x : V) (c : C) :
    (L.cellsByNeighborColor old b x c).card ≤ ((L.raw old b).filter (fun e => e.2 = c)).card :=
  Finset.card_le_card (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩)

variable {bit : V → Bool} (sparse : Finset V) (proposal : Proposals old bit) (missing : V → C)
    (neutralCoin : V → Bool) (early : Selection old)

def rawHeadLoss (b : B) : ℕ :=
  ∑ x ∈ sparse, (L.cellsWithHead old b (proposal.head x)).card

def rawColorLoss (b : B) : ℕ :=
  ∑ x ∈ sparse, (L.cellsByNeighborColor old b x (proposal.color x)).card

def neutralLoss (b : B) : ℕ :=
  ∑ x ∈ sparse, if neutralCoin x then (L.cellsByNeighborColor old b x (missing x)).card else 0

/-- Actual assignments are supported by one raw request or a neutral
coin. This lets the three loss tests count independent inputs. -/
structure EarlyOrigins : Prop where
  sparse_only : ∀ x, early.Domain x → x ∈ sparse
  head_origin : ∀ x y, early.head x = some y → proposal.head x = y
  color_origin : ∀ x c, early.colors.color x = some c →
    proposal.color x = c ∨ (neutralCoin x = true ∧ missing x = c)

/-- Bounding the three independent potential losses leaves the stated
lower bound on the actual eligible raw cells. -/
theorem raw_le_eligible_add_potential_losses (origins : EarlyOrigins old sparse proposal missing neutralCoin early) (b : B) :
    (L.raw old b).card ≤ (L.eligible old early b).card +
      L.rawHeadLoss old sparse proposal b + L.rawColorLoss old sparse proposal b +
        L.neutralLoss old sparse missing neutralCoin b := by
  let throughHead := sparse.biUnion (fun x => L.cellsWithHead old b (proposal.head x))
  let throughColor := sparse.biUnion (fun x => L.cellsByNeighborColor old b x (proposal.color x))
  let throughNeutral := sparse.biUnion (fun x => if neutralCoin x then L.cellsByNeighborColor old b x (missing x) else ∅)
  let eligible := L.eligible old early b
  have hCovers : L.raw old b ⊆ eligible ∪ throughHead ∪ throughColor ∪ throughNeutral := by
    intro e raw
    by_cases hHead : e ∈ throughHead
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hHead))
    by_cases hColor : e ∈ throughColor
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hColor)
    by_cases hNeutral : e ∈ throughNeutral
    · exact Finset.mem_union_right _ hNeutral
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply (L.mem_eligible old early b e).mpr
    refine ⟨raw, ?_, ?_⟩
    · intro x adjacent before
      have hx := origins.sparse_only x ⟨e.2,before⟩
      rcases origins.color_origin x e.2 before with rawChoice | ⟨coin,neutral⟩
      · exact hColor (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨raw,rawChoice.symm,adjacent⟩⟩)
      · exact hNeutral (Finset.mem_biUnion.mpr ⟨x,hx,by
          simp only [coin,if_true]
          exact Finset.mem_filter.mpr ⟨raw,neutral.symm,adjacent⟩⟩)
    · intro x y h before
      have hx := origins.sparse_only x (early.head_colored before)
      have here := origins.head_origin x y before
      exact hHead (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨raw,here.symm ▸ h⟩⟩)
  have hHeads : throughHead.card ≤ L.rawHeadLoss old sparse proposal b := Finset.card_biUnion_le
  have hColors : throughColor.card ≤ L.rawColorLoss old sparse proposal b := Finset.card_biUnion_le
  have hNeutral : throughNeutral.card ≤ L.neutralLoss old sparse missing neutralCoin b := by
    refine (Finset.card_biUnion_le (s := sparse)).trans_eq ?_
    unfold neutralLoss
    apply Finset.sum_congr rfl
    intro x _
    cases coin : neutralCoin x <;> simp [coin]
  exact (Finset.card_le_card hCovers).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hHeads _)) hColors)) hNeutral))

end
end WeakTotalColoring.NarrowCells.Layout

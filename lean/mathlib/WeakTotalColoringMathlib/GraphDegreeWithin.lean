import WeakTotalColoring.DenseBlocks
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.GraphFinsets

universe u
variable {V : Type u} [DecidableEq V]

theorem degreeWithin_eq_inter_card (G : Graph V) (sites : List V) (distinct : sites.Nodup) (x : V) :
    G.degreeWithin sites x = (neighbors G x ∩ sites.toFinset).card := by
  unfold Graph.degreeWithin
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (distinct.filter _), List.toFinset_filter]
  congr 1
  ext y
  simp [mem_neighbors, Graph.Adj, and_comm]

theorem degreeWithin_finset_toList (G : Graph V) (sites : Finset V) (x : V) :
    G.degreeWithin sites.toList x = (neighbors G x ∩ sites).card := by
  rw [degreeWithin_eq_inter_card G _ (Finset.nodup_toList sites), Finset.toList_toFinset]

end WeakTotalColoring.GraphFinsets

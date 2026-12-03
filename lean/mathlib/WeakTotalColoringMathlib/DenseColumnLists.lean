import WeakTotalColoringMathlib.DensePairLists
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {G : Graph V} [DecidableEq V] {C : Type v} [DecidableEq C]

/-- Uncolored rows forbidden by an already assigned exterior color. -/
def exteriorBlocks (G : Graph V) (T : Finset V) (assigned : V → Option C) (c : C) : Finset V :=
  (G.vertices.toFinset.filter (fun x => x ∉ T ∧ assigned x = some c)).biUnion
    (fun x => neighbors G x ∩ T)

theorem mem_exteriorBlocks (T : Finset V) (assigned : V → Option C) (c : C) (x : V) :
    x ∈ exteriorBlocks G T assigned c ↔ x ∈ T ∧ ∃ y, y ∉ T ∧ assigned y = some c ∧ G.Adj x y := by
  simp only [exteriorBlocks, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, G.mem_vertices,
    true_and, Finset.mem_inter, mem_neighbors]
  constructor
  · rintro ⟨y, ⟨out, label⟩, edge, inside⟩
    exact ⟨inside,y,out,label,G.adj_symm edge⟩
  · rintro ⟨inside,y,out,label,edge⟩
    exact ⟨y,⟨out,label⟩,G.adj_symm edge,inside⟩

theorem exteriorBlocks_card_le (T : Finset V) (assigned : V → Option C) (c : C) :
    (exteriorBlocks G T assigned c).card ≤
      ∑ x ∈ G.vertices.toFinset.filter (fun x => x ∉ T ∧ assigned x = some c),
        (neighbors G x ∩ T).card := by
  exact Finset.card_biUnion_le

/-- The raw cells in one column with an internal old head. -/
def rawColumn (old : EdgeColoring G C) (T rows : Finset V) (c : C) : Finset (V × V) :=
  (rows ×ˢ T).filter fun e => old.HeadCell e.1 c e.2

omit [DecidableEq V] [DecidableEq C] in
theorem rawColumn_injOn_row (old : EdgeColoring G C) (T rows : Finset V) (c : C) :
    Set.InjOn Prod.fst (rawColumn old T rows c : Set (V × V)) := by
  intro a ha b hb same
  have first := (Finset.mem_filter.mp ha).2
  have other := (Finset.mem_filter.mp hb).2
  exact Prod.ext same (old.headCell_unique_head first (same ▸ other))

omit [DecidableEq V] [DecidableEq C] in
theorem rawColumn_injOn_head (old : EdgeColoring G C) (T rows : Finset V) (c : C) :
    Set.InjOn Prod.snd (rawColumn old T rows c : Set (V × V)) := by
  intro a ha b hb same
  have first := (Finset.mem_filter.mp ha).2
  have other := (Finset.mem_filter.mp hb).2
  exact Prod.ext (old.headCell_unique_row first (same ▸ other)) same

private theorem filtered_card_le_of_injOn {A : Type u} {K : Type u} [DecidableEq K]
    (s : Finset A) (f : A → K) (injective : Set.InjOn f (s : Set A)) (avoid : Finset K) :
    (s.filter (fun e => f e ∈ avoid)).card ≤ avoid.card := by
  let subset := s.filter (fun e => f e ∈ avoid)
  have sub : subset ⊆ s := Finset.filter_subset _ _
  have card := Finset.card_image_of_injOn (injective.mono (show (subset : Set A) ⊆ s from sub))
  calc
    subset.card = (subset.image f).card := card.symm
    _ ≤ avoid.card := Finset.card_le_card (Finset.image_subset_iff.mpr (fun x hx => (Finset.mem_filter.mp hx).2))

def legalColumn (old : EdgeColoring G C) (T rows bannedRows bannedHeads : Finset V)
    (assigned : V → Option C) (c : C) : Finset (V × V) :=
  (rawColumn old T rows c).filter (fun e =>
    e.1 ∉ bannedRows ∧ e.2 ∉ bannedHeads ∧ e.1 ∉ exteriorBlocks G T assigned c)

/-- Removing rows, blocked heads, and exterior conflicts loses at most
the sum of their three budgets in a column of actual old edges. -/
theorem legalColumn_card (old : EdgeColoring G C) (T rows bannedRows bannedHeads : Finset V)
    (assigned : V → Option C) (c : C) :
    (rawColumn old T rows c).card ≤ (legalColumn old T rows bannedRows bannedHeads assigned c).card +
      bannedRows.card + bannedHeads.card +
        ∑ x ∈ G.vertices.toFinset.filter (fun x => x ∉ T ∧ assigned x = some c),
          (neighbors G x ∩ T).card := by
  let raw := rawColumn old T rows c
  let extRows := exteriorBlocks G T assigned c
  let legal := legalColumn old T rows bannedRows bannedHeads assigned c
  let removedRows := raw.filter (fun e => e.1 ∈ bannedRows ∪ extRows)
  let removedHeads := raw.filter (fun e => e.2 ∈ bannedHeads)
  have split : raw ⊆ legal ∪ (removedRows ∪ removedHeads) := by
    intro e hr
    by_cases row : e.1 ∈ bannedRows ∪ extRows
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,row⟩))
    · by_cases head : e.2 ∈ bannedHeads
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,head⟩))
      · have okRow : e.1 ∉ bannedRows := fun h => row (Finset.mem_union_left _ h)
        have okExterior : e.1 ∉ extRows := fun h => row (Finset.mem_union_right _ h)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,okRow,head,okExterior⟩)
  have rowLoss := (filtered_card_le_of_injOn raw Prod.fst (rawColumn_injOn_row old T rows c)
    (bannedRows ∪ extRows)).trans (Finset.card_union_le _ _)
  have headLoss := filtered_card_le_of_injOn raw Prod.snd (rawColumn_injOn_head old T rows c) bannedHeads
  have exterior := exteriorBlocks_card_le (G := G) T assigned c
  have total := (Finset.card_le_card split).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add rowLoss headLoss)) _))
  change removedRows.card ≤ bannedRows.card+extRows.card at rowLoss
  change raw.card ≤ legal.card+((bannedRows.card+extRows.card)+bannedHeads.card) at total
  change extRows.card ≤ _ at exterior
  change raw.card ≤ legal.card+_+_+_
  omega

end
end WeakTotalColoring.DenseAssignments

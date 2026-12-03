import WeakTotalColoringMathlib.ComplementMatching
import WeakTotalColoringMathlib.GraphFinsets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [DecidableEq V]
variable (G : Graph V) (T : Finset V) (pairs : Finset (V×V))

def unmatched : Finset V := T \ used pairs

def commonMiss (e : V×V) : Finset V :=
  (unmatched T pairs).filter (fun x => ¬G.Adj x e.1 ∧ ¬G.Adj x e.2)

def exceptionalRows : Finset V := pairs.biUnion (commonMiss G T pairs)

def goodRows : Finset V := unmatched T pairs \ exceptionalRows G T pairs

theorem commonMiss_card_le (best : maximum G T pairs) (e : V×V) (inPairs : e ∈ pairs) :
    (commonMiss G T pairs e).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨xFree, hx, _⟩ := Finset.mem_filter.mp hx
  obtain ⟨yFree, _, hy⟩ := Finset.mem_filter.mp hy
  obtain ⟨xT,xNot⟩ := Finset.mem_sdiff.mp xFree
  obtain ⟨yT,yNot⟩ := Finset.mem_sdiff.mp yFree
  exact no_length_three_augmentation best inPairs xT yT xNot yNot hx hy

theorem exceptionalRows_subset : exceptionalRows G T pairs ⊆ unmatched T pairs := by
  intro x hx
  obtain ⟨e,_,both⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp both).1

theorem exceptionalRows_card_le (best : maximum G T pairs) :
    (exceptionalRows G T pairs).card ≤ pairs.card := by
  calc
    _ ≤ ∑ e ∈ pairs, (commonMiss G T pairs e).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ pairs, 1 := Finset.sum_le_sum fun e inPairs => commonMiss_card_le G T pairs best e inPairs
    _ = _ := by simp

theorem goodRows_card_lb (best : maximum G T pairs) :
    T.card ≤ (goodRows G T pairs).card + 3*pairs.card := by
  have usedSize := Finset.card_sdiff_add_card_eq_card (used_subset best.1)
  have badSize := Finset.card_sdiff_add_card_eq_card (exceptionalRows_subset G T pairs)
  have loss := exceptionalRows_card_le G T pairs best
  rw [used_card best.1] at usedSize
  change (unmatched T pairs).card+2*pairs.card = T.card at usedSize
  change (goodRows G T pairs).card+(exceptionalRows G T pairs).card = (unmatched T pairs).card at badSize
  omega

theorem goodRow_adj_one_end {x : V} (row : x ∈ goodRows G T pairs) {e : V×V} (inPairs : e ∈ pairs) :
    G.Adj x e.1 ∨ G.Adj x e.2 := by
  by_cases first : G.Adj x e.1
  · exact Or.inl first
  · by_cases second : G.Adj x e.2
    · exact Or.inr second
    · apply False.elim
      obtain ⟨free, safe⟩ := Finset.mem_sdiff.mp row
      exact safe (Finset.mem_biUnion.mpr ⟨e,inPairs,Finset.mem_filter.mpr ⟨free,first,second⟩⟩)

def missingNeighbors (x : V) : Finset V :=
  (T.erase x).filter (fun y => ¬G.Adj x y)

theorem goodRow_missing_le (best : maximum G T pairs) {x : V} (row : x ∈ goodRows G T pairs) :
    (missingNeighbors G T x).card ≤ pairs.card := by
  let missed (e : V×V) := ({e.1,e.2} : Finset V).filter (fun y => ¬G.Adj x y)
  have perPair (e : V×V) (inPairs : e ∈ pairs) : (missed e).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨haIn,haNo⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbIn,hbNo⟩ := Finset.mem_filter.mp hb
    have one : a=e.1 ∨ a=e.2 := by simpa using haIn
    have other : b=e.1 ∨ b=e.2 := by simpa using hbIn
    have hits := goodRow_adj_one_end G T pairs row inPairs
    rcases one with rfl | rfl <;> rcases other with rfl | rfl
    · rfl
    · exact False.elim (hits.elim haNo hbNo)
    · exact False.elim (hits.elim hbNo haNo)
    · rfl
  have included : missingNeighbors G T x ⊆ pairs.biUnion missed := by
    intro y hy
    obtain ⟨atBlock, missing⟩ := Finset.mem_filter.mp hy
    obtain ⟨different, yT⟩ := Finset.mem_erase.mp atBlock
    obtain ⟨xT,xFree⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp row).1
    have yUsed : y ∈ used pairs := by
      by_contra free
      exact missing (unmatched_clique best xT yT different.symm xFree free)
    obtain ⟨e,inPairs,endpt⟩ := (mem_used _ _).mp yUsed
    have inside : y ∈ ({e.1,e.2} : Finset V) := by simpa [IsEnd] using endpt
    exact Finset.mem_biUnion.mpr ⟨e,inPairs,Finset.mem_filter.mpr ⟨inside,missing⟩⟩
  calc
    _ ≤ (pairs.biUnion missed).card := Finset.card_le_card included
    _ ≤ ∑ e ∈ pairs, (missed e).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ pairs, 1 := Finset.sum_le_sum perPair
    _ = _ := by simp

theorem missingNeighbors_exterior_sum {D : Nat} (regular : G.Regular D) {x : V} (xT : x ∈ T) :
    (neighbors G x \ T).card + T.card = D+1+(missingNeighbors G T x).card := by
  let inside := neighbors G x ∩ T
  let missed := missingNeighbors G T x
  have union : inside ∪ missed = T.erase x := by
    ext y
    constructor
    · intro member
      rcases Finset.mem_union.mp member with adjacent | outside
      · obtain ⟨edge,inT⟩ := Finset.mem_inter.mp adjacent
        exact Finset.mem_erase.mpr ⟨(G.adj_ne ((mem_neighbors G x y).mp edge)).symm,inT⟩
      · exact (Finset.mem_filter.mp outside).1
    · intro member
      by_cases adj : G.Adj x y
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_neighbors G x y).mpr adj,
          (Finset.mem_erase.mp member).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member,adj⟩)
  have apart : Disjoint inside missed := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact (Finset.mem_filter.mp hz).2 ((mem_neighbors G x y).mp (Finset.mem_inter.mp hy).1)
  have size : (T.erase x).card = inside.card+missed.card := union ▸ Finset.card_union_of_disjoint apart
  have total := Finset.card_erase_add_one xT
  have aside : neighbors G x \ inside = neighbors G x \ T := by
    ext y
    simp [inside,Finset.mem_sdiff]
  have deg := Finset.card_sdiff_add_card_eq_card
    (show inside ⊆ neighbors G x from Finset.inter_subset_left)
  rw [aside,neighbors_card,regular x] at deg
  change (neighbors G x \ T).card + T.card = D+1+missed.card
  omega

/-- A good singleton row has at most the palette size plus the pair
count minus the block size exterior neighbors. -/
theorem goodRow_exterior_le {D : Nat} (regular : G.Regular D) (best : maximum G T pairs)
    {x : V} (row : x ∈ goodRows G T pairs) :
    (neighbors G x \ T).card + T.card ≤ D+1+pairs.card := by
  have xT : x ∈ T := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp row).1).1
  rw [missingNeighbors_exterior_sum G T regular xT]
  exact Nat.add_le_add_left (goodRow_missing_le G T pairs best row) _

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

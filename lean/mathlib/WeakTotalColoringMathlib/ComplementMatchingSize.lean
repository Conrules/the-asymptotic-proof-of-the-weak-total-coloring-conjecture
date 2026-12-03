import WeakTotalColoringMathlib.ComplementGoodRows

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {T : Finset V}
variable {pairs : Finset (V×V)}

private def endpointMisses (G : Graph V) (x : V) (e : V×V) : Finset V :=
  ({e.1,e.2} : Finset V).filter (fun y => ¬ G.Adj x y)

private theorem missing_card_le_pair_sum (best : maximum G T pairs) {x : V}
    (xT : x ∈ T) (xFree : x ∉ used pairs) :
    (missingNeighbors G T x).card ≤ ∑ e ∈ pairs, (endpointMisses G x e).card := by
  apply le_trans _ Finset.card_biUnion_le
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy, absent⟩ := Finset.mem_filter.mp hy
  obtain ⟨different, yT⟩ := Finset.mem_erase.mp hy
  have yUsed : y ∈ used pairs := by
    by_contra yFree
    exact absent (unmatched_clique best xT yT different.symm xFree yFree)
  obtain ⟨e,he,whereAt⟩ := (mem_used _ _).mp yUsed
  have pairMem : y ∈ ({e.1,e.2} : Finset V) := by simpa [IsEnd] using whereAt
  exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨pairMem,absent⟩⟩

private theorem misses_count (x : V) (e : V×V) (pairDistinct : e.1 ≠ e.2) :
    (endpointMisses G x e).card =
      (if G.Adj x e.1 then 0 else 1) + (if G.Adj x e.2 then 0 else 1) := by
  by_cases first : G.Adj x e.1 <;> by_cases other : G.Adj x e.2 <;>
    simp [endpointMisses,Finset.filter_insert,Finset.filter_singleton,first,other,Finset.card_pair pairDistinct]

private theorem total_pair_misses_le (best : maximum G T pairs) {x y : V}
    (xT : x ∈ T) (yT : y ∈ T) (xFree : x ∉ used pairs) (yFree : y ∉ used pairs)
    (distinct : x ≠ y) (e : V×V) (he : e ∈ pairs) :
    (endpointMisses G x e).card + (endpointMisses G y e).card ≤ 2 := by
  have one : G.Adj x e.1 ∨ G.Adj y e.2 := by
    by_cases a : G.Adj x e.1
    · exact .inl a
    · exact .inr (not_not.mp (fun b => distinct (no_length_three_augmentation best he xT yT xFree yFree a b)))
  have two : G.Adj y e.1 ∨ G.Adj x e.2 := by
    by_cases a : G.Adj y e.1
    · exact .inl a
    · exact .inr (not_not.mp (fun b => distinct.symm (no_length_three_augmentation best he yT xT yFree xFree a b)))
  have gap (a b : Prop) [Decidable a] [Decidable b] (hit : a ∨ b) :
      (if a then 0 else 1) + (if b then 0 else 1) ≤ (1:Nat) := by
    rcases hit with ha | hb
    · by_cases yes : b <;> simp [ha,yes]
    · by_cases yes : a <;> simp [hb,yes]
  have bound1 := gap _ _ one
  have bound2 := gap _ _ two
  rw [misses_count x e (best.1.inside e he).2.2.1, misses_count y e (best.1.inside e he).2.2.1]
  omega

/-- At a maximum complement matching of a block of size at most
twice the palette size, the number of vertex units fits the palette. -/
theorem maximum_card_add_palette_ge {D : Nat} (regular : G.Regular D)
    (best : maximum G T pairs) (bounded : T.card ≤ 2*(D+1)) :
    T.card ≤ pairs.card+(D+1) := by
  by_contra short
  have split := Finset.card_sdiff_add_card_eq_card (used_subset best.1)
  rw [used_card best.1] at split
  have freeMany : 1 < (unmatched T pairs).card := by
    change (unmatched T pairs).card+2*pairs.card = T.card at split
    omega
  obtain ⟨x,y,hx,hy,distinct⟩ := Finset.one_lt_card_iff.mp freeMany
  obtain ⟨xT,xFree⟩ := Finset.mem_sdiff.mp (show x ∈ T \ used pairs from hx)
  obtain ⟨yT,yFree⟩ := Finset.mem_sdiff.mp (show y ∈ T \ used pairs from hy)
  have xMany := missingNeighbors_exterior_sum G T regular xT
  have yMany := missingNeighbors_exterior_sum G T regular yT
  have lower : 2*pairs.card < (missingNeighbors G T x).card+(missingNeighbors G T y).card := by omega
  have upper : (missingNeighbors G T x).card+(missingNeighbors G T y).card ≤ 2*pairs.card := by
    calc
      _ ≤ (∑ e ∈ pairs, (endpointMisses G x e).card)+(∑ e ∈ pairs, (endpointMisses G y e).card) :=
        Nat.add_le_add (missing_card_le_pair_sum best xT xFree) (missing_card_le_pair_sum best yT yFree)
      _ = ∑ e ∈ pairs, ((endpointMisses G x e).card+(endpointMisses G y e).card) := by
        rw [Finset.sum_add_distrib]
      _ ≤ ∑ _ ∈ pairs, 2 :=
        Finset.sum_le_sum (total_pair_misses_le best xT yT xFree yFree distinct)
      _ = _ := by simp [Nat.mul_comm]
  omega

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

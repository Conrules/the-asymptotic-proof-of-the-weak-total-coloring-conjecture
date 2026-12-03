import WeakTotalColoringMathlib.ComplementGoodRows

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open scoped Classical
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {T : Finset V} {pairs : Finset (V×V)}

/-- A vertex with more than twice the matching size nonneighbors must
lie on a pair of a maximum complement matching. -/
theorem used_of_many_missing (best : maximum G T pairs) {x : V} (inside : x ∈ T)
    (many : 2*pairs.card < (missingNeighbors G T x).card) :
    x ∈ used pairs := by
  by_contra free
  have subset : missingNeighbors G T x ⊆ used pairs := by
    intro y hy
    obtain ⟨member, absent⟩ := Finset.mem_filter.mp hy
    obtain ⟨different, yT⟩ := Finset.mem_erase.mp member
    by_contra yFree
    exact absent (unmatched_clique best inside yT different.symm free yFree)
  have count := Finset.card_le_card subset
  rw [used_card best.1] at count
  omega

def freeMisses (G : Graph V) (T : Finset V) (pairs : Finset (V×V)) (x : V) : Finset V :=
  missingNeighbors G T x \ used pairs

theorem freeMisses_card_gt_one (valid : Valid G T pairs) (x : V)
    (many : 2*pairs.card+1 < (missingNeighbors G T x).card) :
    1 < (freeMisses G T pairs x).card := by
  have split : missingNeighbors G T x ⊆ freeMisses G T pairs x ∪ used pairs := by
    intro y hy
    by_cases hit : y ∈ used pairs
    · exact Finset.mem_union_right _ hit
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy,hit⟩)
  have bound := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
  rw [used_card valid] at bound
  omega

theorem no_pair_of_two_high (best : maximum G T pairs) {e : V×V} (inPairs : e ∈ pairs)
    (first : 2*pairs.card+1 < (missingNeighbors G T e.1).card)
    (other : 2*pairs.card+1 < (missingNeighbors G T e.2).card) : False := by
  obtain ⟨x, _, hx, _, _⟩ := Finset.one_lt_card_iff.mp (freeMisses_card_gt_one best.1 e.1 first)
  obtain ⟨y, z, hy, hz, yz⟩ := Finset.one_lt_card_iff.mp (freeMisses_card_gt_one best.1 e.2 other)
  have pick : ∃ a ∈ freeMisses G T pairs e.2, x ≠ a := by
    by_cases same : x=y
    · exact ⟨z,hz,same.symm ▸ yz⟩
    · exact ⟨y,hy,same⟩
  obtain ⟨right, hr, different⟩ := pick
  obtain ⟨mx,fx⟩ := Finset.mem_sdiff.mp (show x ∈ missingNeighbors G T e.1 \ used pairs from hx)
  obtain ⟨mr,fr⟩ := Finset.mem_sdiff.mp (show right ∈ missingNeighbors G T e.2 \ used pairs from hr)
  obtain ⟨xLoc,xAbsent⟩ := Finset.mem_filter.mp mx
  obtain ⟨rLoc,rAbsent⟩ := Finset.mem_filter.mp mr
  exact different (no_length_three_augmentation best inPairs
    (Finset.mem_of_mem_erase xLoc) (Finset.mem_of_mem_erase rLoc) fx fr
    (fun edge => xAbsent (G.adj_symm edge)) (fun edge => rAbsent (G.adj_symm edge)))

/-- The high exterior vertices in the small maximum-matching case
are all paired, with at most one high endpoint in any pair. -/
theorem maximum_covers_high (best : maximum G T pairs) (high : Finset V) (inside : high ⊆ T)
    (many : ∀ x ∈ high, 2*pairs.card+1 < (missingNeighbors G T x).card) :
    high ⊆ used pairs ∧ ∀ e ∈ pairs, e.1 ∉ high ∨ e.2 ∉ high := by
  constructor
  · intro x hx
    exact used_of_many_missing best (inside hx) ((Nat.lt_succ_self _).trans (many x hx))
  · intro e he
    by_cases first : e.1 ∈ high
    · exact Or.inr (fun second => no_pair_of_two_high best he (many _ first) (many _ second))
    · exact Or.inl first

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

import WeakTotalColoringMathlib.NarrowProposalLaw

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open VirtualColoring PointChoices GraphFinsets

universe u
variable {B : Type u} {n D : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))

/-- The initial restrictions at sparse vertices. A vertex can be heavy for
several blocks, and each block supplies the colors banned at its heavy sites. -/
structure Restrictions (B : Type u) (n D : ℕ) where
  sparse : Finset (Fin n)
  heavyBlocks : Fin n → Finset B
  blockBans : B → Finset (Fin (D+1))

variable (R : Restrictions B n D)

def Restrictions.forbidden (x : Fin n) : Finset (Fin (D+1)) :=
  (R.heavyBlocks x).biUnion R.blockBans

def Restrictions.Artificial (x y : Fin n) : Prop :=
  x ∈ R.sparse ∧ y ∈ R.sparse ∧ x ≠ y ∧ ¬ G.Adj x y ∧ ∃ b, b ∈ R.heavyBlocks x ∧ b ∈ R.heavyBlocks y

theorem Restrictions.artificial_symm {x y : Fin n} (h : R.Artificial (G := G) x y) :
    R.Artificial (G := G) y x := by
  obtain ⟨hx,hy,ne,notAdj,b,hb,hb'⟩ := h
  exact ⟨hy,hx,ne.symm,fun adj => notAdj (G.adj_symm adj),b,hb',hb⟩

def Restrictions.augmented (G : Graph (Fin n)) : Graph (Fin n) where
  adj x y := G.adj x y || decide (R.Artificial (G := G) x y)
  symm x y := by
    rw [G.symm x y]
    by_cases h : R.Artificial (G := G) x y
    · simp [h,R.artificial_symm h]
    · have h' : ¬ R.Artificial (G := G) y x := fun h' => h (R.artificial_symm h')
      simp [h,h']
  loopless x := by simp [G.loopless,Restrictions.Artificial]
  vertices := G.vertices
  vertices_nodup := G.vertices_nodup
  mem_vertices := G.mem_vertices

theorem Restrictions.augmented_adj_iff (x y : Fin n) :
    (R.augmented G).Adj x y ↔ G.Adj x y ∨ R.Artificial (G := G) x y := by
  simp [Restrictions.augmented,Graph.Adj]

/-- The paper's source conflict graph on sparse vertices. Other vertices
stay as isolated labels so the option arrays can share one vertex type. -/
def Restrictions.sourceGraph (G : Graph (Fin n)) : Graph (Fin n) where
  adj x y := decide (x ∈ R.sparse ∧ y ∈ R.sparse) && (R.augmented G).adj x y
  symm x y := by simp [(R.augmented G).symm x y, and_comm]
  loopless x := by simp [(R.augmented G).loopless x]
  vertices := G.vertices
  vertices_nodup := G.vertices_nodup
  mem_vertices := G.mem_vertices

theorem Restrictions.sourceGraph_adj_iff (x y : Fin n) :
    (R.sourceGraph G).Adj x y ↔ x ∈ R.sparse ∧ y ∈ R.sparse ∧ (R.augmented G).Adj x y := by
  simp [Restrictions.sourceGraph,Graph.Adj,and_assoc]

theorem Restrictions.sourceGraph_contains {x y : Fin n} (hx : x ∈ R.sparse) (hy : y ∈ R.sparse) (h : G.Adj x y) :
    (R.sourceGraph G).Adj x y :=
  (R.sourceGraph_adj_iff x y).mpr ⟨hx,hy,(R.augmented_adj_iff x y).mpr (.inl h)⟩

theorem Restrictions.sourceGraph_degree_le (x : Fin n) :
    (R.sourceGraph G).degree x ≤ (R.augmented G).degree x := by
  rw [← neighbors_card,← neighbors_card (R.augmented G)]
  apply Finset.card_le_card
  intro y hy
  exact (mem_neighbors _ _ _).mpr ((R.sourceGraph_adj_iff x y).mp ((mem_neighbors _ _ _).mp hy)).2.2

theorem Restrictions.forbidden_card_le (x : Fin n) (count : ℕ)
    (bound : ∀ b ∈ R.heavyBlocks x, (R.blockBans b).card ≤ count) :
    (R.forbidden x).card ≤ (R.heavyBlocks x).card * count := by
  calc
    _ ≤ ∑ b ∈ R.heavyBlocks x, (R.blockBans b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ R.heavyBlocks x, count := Finset.sum_le_sum bound
    _ = _ := by simp

def Restrictions.artificialNeighbors (x : Fin n) : Finset (Fin n) :=
  R.sparse.filter (fun y => R.Artificial (G := G) x y)

theorem Restrictions.artificialNeighbors_card_le (x : Fin n) (count : ℕ)
    (bound : ∀ b ∈ R.heavyBlocks x, (R.sparse.filter (fun y => b ∈ R.heavyBlocks y)).card ≤ count) :
    (R.artificialNeighbors (G := G) x).card ≤ (R.heavyBlocks x).card * count := by
  calc
    _ ≤ ((R.heavyBlocks x).biUnion (fun b => R.sparse.filter (fun y => b ∈ R.heavyBlocks y))).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨_,hs,_,_,b,hb,hb'⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hs,hb'⟩⟩
    _ ≤ ∑ b ∈ R.heavyBlocks x, (R.sparse.filter (fun y => b ∈ R.heavyBlocks y)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ R.heavyBlocks x, count := Finset.sum_le_sum bound
    _ = _ := by simp

theorem Restrictions.augmented_degree_le (x : Fin n) :
    (R.augmented G).degree x ≤ G.degree x + (R.artificialNeighbors (G := G) x).card := by
  have eq : neighbors (R.augmented G) x = neighbors G x ∪ R.artificialNeighbors (G := G) x := by
    ext y
    rw [mem_neighbors,R.augmented_adj_iff,Finset.mem_union,mem_neighbors,Restrictions.artificialNeighbors,Finset.mem_filter]
    exact or_congr Iff.rfl ⟨fun h => ⟨h.2.1,h⟩,And.right⟩
  rw [← neighbors_card,eq,← neighbors_card G]
  exact Finset.card_union_le _ _

variable {bit : Fin n → Bool} (proposal : Proposals old bit) (earlier : Fin n → Fin n → Prop)

def Restrictions.KeepRaw (x : Fin n) : Prop :=
  x ∈ R.sparse ∧ proposal.color x ∉ R.forbidden x ∧
    ∀ y, R.Artificial (G := G) x y → proposal.color x ≠ proposal.color y

def Restrictions.KeepVirtual (x : Fin n) : Prop :=
  R.KeepRaw old proposal x ∧ proposal.Retained earlier x

/-- Keep the virtual assignment only at a sparse vertex that passes both
the forbidden-color and the artificial-neighbor veto. -/
def virtualSelection (noTie : proposal.NoConflictingTie earlier) : Selection old where
  colors := proposal.partialColoring earlier noTie (R.KeepRaw old proposal)
  head x := if R.KeepVirtual old proposal earlier x then some (proposal.head x) else none
  head_colored := by
    intro x y h
    by_cases kept : R.KeepVirtual old proposal earlier x
    · exact ⟨proposal.color x,by
        simp only [Proposals.partialColoring,if_pos (show R.KeepRaw old proposal x ∧ proposal.Retained earlier x from kept)]⟩
    · simp [if_neg kept] at h
  head_spec := by
    intro x y c hc
    simp only [Proposals.partialColoring] at hc
    split at hc
    · rename_i kept
      have eq := Option.some.inj hc
      subst c
      rw [if_pos (show R.KeepVirtual old proposal earlier x from kept)]
      exact ⟨fun h => (Option.some.inj h) ▸ proposal.cell x,
        fun h => congrArg some (proposal.eligible_head_unique h).symm⟩
    · contradiction
  incoming_unique := by
    intro x y h hx hy
    split at hx
    · rename_i keptX
      split at hy
      · rename_i keptY
        exact proposal.retains_distinct_heads earlier noTie keptX.2 keptY.2
          ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      · contradiction
    · contradiction

theorem virtualSelection_color_iff (noTie : proposal.NoConflictingTie earlier) (x : Fin n) (c : Fin (D+1)) :
    (virtualSelection old R proposal earlier noTie).colors.color x = some c ↔
      R.KeepVirtual old proposal earlier x ∧ proposal.color x = c := by
  by_cases kept : R.KeepRaw old proposal x ∧ proposal.Retained earlier x <;>
    simp [virtualSelection, Proposals.partialColoring, Restrictions.KeepVirtual,kept]

theorem virtualSelection_head_iff (noTie : proposal.NoConflictingTie earlier) (x y : Fin n) :
    (virtualSelection old R proposal earlier noTie).HasArc x y ↔
      R.KeepVirtual old proposal earlier x ∧ proposal.head x = y := by
  change (if R.KeepVirtual old proposal earlier x then some (proposal.head x) else none) = some y ↔ _
  by_cases kept : R.KeepVirtual old proposal earlier x <;> simp [kept]

theorem virtualSelection_crosses (noTie : proposal.NoConflictingTie earlier) :
    (virtualSelection old R proposal earlier noTie).Crosses bit := by
  intro x y h
  rw [← (virtualSelection_head_iff old R proposal earlier noTie x y).mp h |>.2]
  exact proposal.crosses x

theorem virtualSelection_proper_augmented (noTie : proposal.NoConflictingTie earlier) {x y : Fin n} {c : Fin (D+1)}
    (adj : (R.augmented G).Adj x y)
    (cx : (virtualSelection old R proposal earlier noTie).colors.color x = some c)
    (cy : (virtualSelection old R proposal earlier noTie).colors.color y = some c) : False := by
  rcases (R.augmented_adj_iff x y).mp adj with edge | artificial
  · exact (virtualSelection old R proposal earlier noTie).colors.proper edge cx cy
  · obtain ⟨keepX,eqX⟩ := (virtualSelection_color_iff old R proposal earlier noTie x c).mp cx
    have eqY := ((virtualSelection_color_iff old R proposal earlier noTie y c).mp cy).2
    exact keepX.1.2.2 y artificial (eqX.trans eqY.symm)

end
end WeakTotalColoring.SparseStartup

import WeakTotalColoringMathlib.DensePairCandidates

namespace WeakTotalColoring.DenseAssignments.PairLayout

open PointChoices GraphFinsets
open scoped Classical
noncomputable section

universe u w a
variable {V : Type u} {B : Type w} {U : Type a} [DecidableEq V] [Fintype B] [Fintype U]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable (P : PairLayout G B U (Fin (D+1)))
variable (earlier : Selection old) (lightCap initialLoss : Nat)
variable {s : U → Option (Fin (D+1))}
variable (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s)

structure CandidateFacts (u : U) (c : Fin (D+1)) : Prop where
  own : P.permitted old earlier lightCap initialLoss u c
  headClear : ∀ x ∈ P.sources u, ∀ z, old.HeadCell x c z → z ∉ P.blocked old s u
  neighborClear : ∀ x ∈ P.sources u, ∀ y, G.Adj y x →
    ((P.plan old earlier lightCap initialLoss).merge earlier valid).colors.color y ≠ some c
  separate : ∀ v d, s v = some d → (P.plan old earlier lightCap initialLoss).separate v d u c

theorem candidates_facts (regular : G.Regular D) (u : U) (c : Fin (D+1))
    (earlyUsed : ∀ b x d, x ∈ P.blocks b → earlier.colors.color x = some d → d ∈ P.usedOrOmitted b)
    (listed : c ∈ P.candidates earlier lightCap initialLoss regular s u) :
    P.CandidateFacts earlier lightCap initialLoss valid u c := by
  rw [candidates,dif_pos valid] at listed
  obtain ⟨clean,h,k,hT,kT,hClear,kClear,_,first,other⟩ := pairCandidate_heads old regular _
    (P.blocked old s u) (P.ends u).1 (P.ends u).2 (P.distinct u)
    (P.forbidden earlier lightCap initialLoss valid u) listed
  let plan := P.plan old earlier lightCap initialLoss
  let joined := plan.merge earlier valid
  have excluded : c ∉ P.usedOrOmitted (P.owner u) ∧ c ∉ P.labelsInBlock s (P.owner u) ∧
      c ∉ P.exteriorLabels joined u (P.ends u).1 ∧ c ∉ P.exteriorLabels joined u (P.ends u).2 ∧
      c ∉ P.heavyPairsBan earlier lightCap initialLoss s u := by
    simpa only [forbidden,Finset.mem_union,not_or] using clean
  obtain ⟨base,used,noFirst,noOther,noHeavy⟩ := excluded
  have keptHeads (x : V) (source : x ∈ P.sources u) :
      ∃ z ∈ P.blocks (P.owner u), z ∉ P.blocked old s u ∧ old.HeadCell x c z := by
    have whereAt : x=(P.ends u).1 ∨ x=(P.ends u).2 := by simpa [sources] using source
    rcases whereAt with rfl | rfl
    · exact ⟨h,hT,hClear,first⟩
    · exact ⟨k,kT,kClear,other⟩
  have heavyBan (b : B) (heavy : P.heavyFor lightCap u b) :
      c ∉ (initiallyModerate old (P.blocks b) initialLoss ∪ heavyLabels earlier (P.blocks b) lightCap) ∪
        P.heavyPairLabels lightCap s b := by
    intro bad
    exact noHeavy (Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heavy⟩,bad⟩)
  have admissible : P.permitted old earlier lightCap initialLoss u c := by
    refine ⟨base,?_,fun b heavy h => heavyBan b heavy (Finset.mem_union_left _ h)⟩
    intro x source
    obtain ⟨z,inside,clear,cell⟩ := keptHeads x source
    exact ⟨z,inside,fun h => clear (Finset.mem_union_left _ h),cell⟩
  refine ⟨admissible,?_,?_,?_⟩
  · intro x source z cell
    obtain ⟨q,_,clear,oldCell⟩ := keptHeads x source
    exact old.headCell_unique_head oldCell cell ▸ clear
  · intro x source y edge hit
    change joined.colors.color y = some c at hit
    by_cases inside : y ∈ P.blocks (P.owner u)
    · rcases (plan.merge_color earlier valid y c).mp hit with prior | chosen
      · exact base (earlyUsed (P.owner u) y c inside prior)
      · obtain ⟨v,d,assigned,label⟩ := chosen
        obtain ⟨row,exactColor⟩ := (P.part_color old earlier lightCap initialLoss
          (valid.allowed v d assigned).1 y c).mp label
        have sameBlock : P.owner v = P.owner u := by
          by_contra different
          exact Finset.disjoint_left.mp (P.blocksApart different) (P.sources_inside v row) inside
        exact used ((mem_valuesIn _ _ _).mpr ⟨v,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,sameBlock⟩,exactColor ▸ assigned⟩)
    · have whereAt : x=(P.ends u).1 ∨ x=(P.ends u).2 := by simpa [sources] using source
      have sourceNeighbor : y ∈ neighbors G x \ P.blocks (P.owner u) :=
        Finset.mem_sdiff.mpr ⟨(mem_neighbors G x y).mpr (G.adj_symm edge),inside⟩
      have bad : c ∈ P.exteriorLabels joined u x :=
        (mem_valuesIn _ _ _).mpr ⟨y,sourceNeighbor,hit⟩
      rcases whereAt with rfl | rfl
      · exact noFirst bad
      · exact noOther bad
  · intro v d assigned related equal
    subst d
    rcases related with blockEq | ⟨b,vHeavy,uHeavy⟩
    · exact used ((mem_valuesIn _ _ _).mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,blockEq⟩,assigned⟩)
    · exact heavyBan b uHeavy (Finset.mem_union_right _ ((mem_valuesIn _ _ _).mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,vHeavy⟩,assigned⟩))

end
end WeakTotalColoring.DenseAssignments.PairLayout

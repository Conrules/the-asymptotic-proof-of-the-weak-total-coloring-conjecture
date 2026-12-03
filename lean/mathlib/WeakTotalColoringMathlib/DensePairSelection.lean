import WeakTotalColoringMathlib.DensePairCandidateFacts
import WeakTotalColoringMathlib.DenseUnitCatalogue

namespace WeakTotalColoring.DenseAssignments.PairLayout

open PointChoices EntropyReplay GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w a
variable {V : Type u} {B : Type w} {U : Type a}
variable [DecidableEq V] [DecidableEq U] [Fintype B] [Fintype U]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable (P : PairLayout G B U (Fin (D+1)))
variable (earlier : Selection old) (lightCap initialLoss : Nat)

theorem valid_write_candidate (regular : G.Regular D) (s : U → Option (Fin (D+1))) (u : U) (c : Fin (D+1))
    (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s)
    (sourceFree : ∀ v x, x ∈ P.sources v → ¬earlier.Domain x)
    (earlyUsed : ∀ b x d, x ∈ P.blocks b → earlier.colors.color x = some d → d ∈ P.usedOrOmitted b)
    (headBan : ∀ b z, z ∈ P.blocks b → ∀ x, earlier.HasArc x z → z ∈ P.fixedHeads b)
    (listed : c ∈ P.candidates earlier lightCap initialLoss regular s u) :
    (P.plan old earlier lightCap initialLoss).Valid earlier (setUnitColor s u c) := by
  let plan := P.plan old earlier lightCap initialLoss
  have fact := P.candidates_facts earlier lightCap initialLoss valid regular u c earlyUsed listed
  have ownColor := P.part_color old earlier lightCap initialLoss fact.own
  have ownArc := P.part_arc old earlier lightCap initialLoss fact.own
  have withEarlier : earlier.Compatibility (P.part old u c) := {
    disjoint := fun first ⟨d,other⟩ => sourceFree u _ ((ownColor _ d).mp other).1 first
    adjacent := by
      intro x y d edge prior current
      obtain ⟨source,rfl⟩ := (ownColor y d).mp current
      exact fact.neighborClear y source x edge ((plan.merge_color earlier valid _ _).mpr (.inl prior))
    heads := by
      intro x y z prior current
      obtain ⟨source,head⟩ := (ownArc y z).mp current
      have inside := P.part_head_inside old earlier lightCap initialLoss fact.own current
      exact fact.headClear y source z head (Finset.mem_union_left _ (headBan _ z inside x prior)) }
  apply plan.valid_write earlier valid u c fact.own withEarlier
  intro v d ne assigned
  refine ⟨?_, fact.separate v d assigned⟩
  have prior := (valid.allowed v d assigned).1
  have otherColor := P.part_color old earlier lightCap initialLoss prior
  have otherArc := P.part_arc old earlier lightCap initialLoss prior
  constructor
  · intro x h₁ h₂
    obtain ⟨e,one⟩ := h₁
    obtain ⟨f,two⟩ := h₂
    exact Finset.disjoint_left.mp (P.disjoint ne) ((otherColor x e).mp one).1 ((ownColor x f).mp two).1
  · intro x y e edge oldColor newColor
    obtain ⟨source,rfl⟩ := (ownColor y e).mp newColor
    exact fact.neighborClear y source x edge
      ((plan.merge_color earlier valid _ _).mpr (.inr ⟨v,d,assigned,oldColor⟩))
  · intro x y z oldArc newArc
    obtain ⟨source,cell⟩ := (ownArc y z).mp newArc
    by_cases same : P.owner v = P.owner u
    · have picked := (otherArc x z).mp oldArc
      have used : z ∈ P.localHeads old v d := (mem_valuesIn _ _ _).mpr
        ⟨x,picked.1,(NarrowCells.head_eq_some old (x,d) z).mpr picked.2⟩
      have taken : z ∈ P.usedHeads old s (P.owner u) := Finset.mem_biUnion.mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,by simpa [assigned] using used⟩
      exact fact.headClear y source z cell (Finset.mem_union_right _ taken)
    · exact Finset.disjoint_left.mp (P.blocksApart same)
        (P.part_head_inside old earlier lightCap initialLoss prior oldArc)
        (P.part_head_inside old earlier lightCap initialLoss fact.own newArc)

omit [DecidableEq U] in
/-- Choose the old colors of all nonedge pairs, with the physical
head, exterior, heavy-vertex, and entropy score conditions. -/
theorem exists_pair_assignment {Q W L M R J : Nat} (regular : G.Regular D)
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : 4*D*(D+1) ≤ 2^(J+1))
    (sourceFree : ∀ v x, x ∈ P.sources v → ¬earlier.Domain x)
    (earlyUsed : ∀ b x d, x ∈ P.blocks b → earlier.colors.color x = some d → d ∈ P.usedOrOmitted b)
    (headBan : ∀ b z, z ∈ P.blocks b → ∀ x, earlier.HasArc x z → z ∈ P.fixedHeads b)
    (touchedCap moderateCap heavyCap missingCap : Nat)
    (touched : ∀ u, (Finset.univ.filter (P.heavyFor lightCap u)).card ≤ touchedCap)
    (moderate : ∀ b, (initiallyModerate old (P.blocks b) initialLoss).card ≤ moderateCap)
    (heavy : ∀ b, (heavyVertices G (P.blocks b) lightCap).card ≤ heavyCap)
    (support : ∀ u,
      Q+(P.usedOrOmitted (P.owner u)).card+(P.blockUnits (P.owner u)).card+
      2*((neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card+
        (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card)+
      2*((P.fixedHeads (P.owner u)).card+2*(P.blockUnits (P.owner u)).card+1)+
      touchedCap*(moderateCap+2*heavyCap) ≤ D+1)
    (lightWeight : 2*lightCap ≤ W) (missingWeight : 2*missingCap ≤ W)
    (missingBound : ∀ b x c, (insideMissingRow G (old.missingColor regular) (P.blocks b) x c).card ≤ missingCap)
    (boundary : ∀ b, (∑ x ∈ P.blocks b, (neighbors G x \ P.blocks b).card) ≤ M) :
    ∃ s : U → Option (Fin (D+1)), (∀ u, ∃ c, s u=some c) ∧
      (P.plan old earlier lightCap initialLoss).Valid earlier s ∧ ∀ t,
        unitScore G P.blocks (old.missingColor regular)
          (fun b x => exteriorWeight G (P.blocks b) x ≤ lightCap) P.units s t ≤ L := by
  let plan := P.plan old earlier lightCap initialLoss
  let s₀ : U → Option (Fin (D+1)) := fun _ => none
  have valid₀ : plan.Valid earlier s₀ := plan.valid_empty earlier
  by_cases any : Nonempty U
  · letI := any
    have enough (s : U → Option (Fin (D+1))) (valid : plan.Valid earlier s) (u : U) :
        Q ≤ (P.candidates earlier lightCap initialLoss regular s u).card := by
      have count := P.candidates_card earlier lightCap initialLoss regular valid u
      have heavyBound := P.heavyPairsBan_card_le (s := s) earlier lightCap initialLoss u
        touchedCap moderateCap heavyCap (touched u) moderate heavy
      have budget := support u
      omega
    let first : U := Classical.choice any
    obtain ⟨fallback,_⟩ := exists_paletteEmbedding _ (enough s₀ valid₀ first)
    have cap (t : UnitTest B (Fin (D+1))) (m : UnitMark U (Fin (D+1))) :
        unitWeight G P.blocks (old.missingColor regular)
          (fun b x => exteriorWeight G (P.blocks b) x ≤ lightCap) P.units t m ≤ W := by
      cases t with
      | inl bc => exact (unitWeight_footprint_le G P.blocks (old.missingColor regular) _ P.units
          bc.1 bc.2 m lightCap (fun _ h => h)).trans lightWeight
      | inr b => exact (unitWeight_missing_le G P.blocks (old.missingColor regular) _ P.units
          b m missingCap (fun x => missingBound b x m.2)).trans missingWeight
    apply exists_dense_unit_assignment G P.blocks (old.missingColor regular)
      (fun b x => exteriorWeight G (P.blocks b) x ≤ lightCap) P.units
      W0 R0 budget margin supply low recordSlots (nextUnassigned U) (nextUnassigned_fresh U) fallback
      (plan.Valid earlier) valid₀ (fun h keep => plan.valid_restrict earlier h keep)
      (P.candidates earlier lightCap initialLoss regular) (fun s h _ u _ => enough s h u)
      (fun s u c h _ hit => P.valid_write_candidate earlier lightCap initialLoss regular s u c
        h sourceFree earlyUsed headBan hit) cap
    · intro b
      rw [exteriorWeight_sum_boundary]
      exact boundary b
    · intro u
      simpa only [Fintype.card_fin] using unitCatalogue_local_bound G P.blocks (old.missingColor regular)
        (fun b x => exteriorWeight G (P.blocks b) x ≤ lightCap) P.units W D
        (fun x => (regular x).le) (fun {b d} ne => P.blocksApart ne) u
  · exact ⟨s₀,fun u => False.elim (any ⟨u⟩),valid₀,fun t => by simp [unitScore,optionScore,s₀]⟩

end
end WeakTotalColoring.DenseAssignments.PairLayout

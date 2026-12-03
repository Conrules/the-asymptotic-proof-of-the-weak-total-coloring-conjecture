import WeakTotalColoringMathlib.DensePairStage
import WeakTotalColoringMathlib.NarrowCells

namespace WeakTotalColoring.DenseAssignments.PairLayout

open PointChoices GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w a
variable {V : Type u} {B : Type w} {U : Type a} [DecidableEq V] [Fintype B] [Fintype U]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable (P : PairLayout G B U (Fin (D+1)))
variable (earlier : Selection old) (lightCap initialLoss : Nat)

def valuesIn {S X : Type*} [DecidableEq X] (s : Finset S) (values : S → Option X) : Finset X :=
  s.biUnion (fun u => (values u).toList.toFinset)

theorem mem_valuesIn {S X : Type*} [DecidableEq X] (s : Finset S) (values : S → Option X) (x : X) :
    x ∈ valuesIn s values ↔ ∃ u ∈ s, values u = some x := by
  simp only [valuesIn,Finset.mem_biUnion,List.mem_toFinset,Option.mem_toList]

private theorem valuesIn_card {S X : Type*} [DecidableEq X] (s : Finset S) (values : S → Option X) :
    (valuesIn s values).card ≤ s.card := by
  have cap : (valuesIn s values).card ≤ s.card*1 := by
    apply Finset.card_biUnion_le_card_mul
    intro u _
    cases values u <;> simp
  simpa using cap

def blockUnits (b : B) : Finset U := Finset.univ.filter (fun u => P.owner u=b)

def labelsInBlock (s : U → Option (Fin (D+1))) (b : B) : Finset (Fin (D+1)) :=
  valuesIn (P.blockUnits b) s

def heavyUnits (b : B) : Finset U := Finset.univ.filter (fun u => P.heavyFor lightCap u b)

def heavyPairLabels (s : U → Option (Fin (D+1))) (b : B) : Finset (Fin (D+1)) :=
  valuesIn (P.heavyUnits lightCap b) s

def heavyPairsBan (s : U → Option (Fin (D+1))) (u : U) : Finset (Fin (D+1)) :=
  (Finset.univ.filter (P.heavyFor lightCap u)).biUnion (fun b =>
    (initiallyModerate old (P.blocks b) initialLoss ∪ heavyLabels earlier (P.blocks b) lightCap) ∪
      P.heavyPairLabels lightCap s b)

def localHeads (old : EdgeColoring G (Fin (D+1))) (u : U) (c : Fin (D+1)) : Finset V :=
  valuesIn (P.sources u) (fun x => NarrowCells.head old (x,c))

def usedHeads (old : EdgeColoring G (Fin (D+1))) (s : U → Option (Fin (D+1))) (b : B) : Finset V :=
  (P.blockUnits b).biUnion (fun u => (s u).elim ∅ (P.localHeads old u))

def blocked (old : EdgeColoring G (Fin (D+1))) (s : U → Option (Fin (D+1))) (u : U) : Finset V :=
  P.fixedHeads (P.owner u) ∪ P.usedHeads old s (P.owner u)

def exteriorLabels (joined : Selection old) (u : U) (x : V) : Finset (Fin (D+1)) :=
  valuesIn (neighbors G x \ P.blocks (P.owner u)) joined.colors.color

variable {s : U → Option (Fin (D+1))}

def forbidden (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s) (u : U) :
    Finset (Fin (D+1)) :=
  let joined := (P.plan old earlier lightCap initialLoss).merge earlier valid
  P.usedOrOmitted (P.owner u) ∪ (P.labelsInBlock s (P.owner u) ∪
    (P.exteriorLabels joined u (P.ends u).1 ∪ (P.exteriorLabels joined u (P.ends u).2 ∪
      P.heavyPairsBan earlier lightCap initialLoss s u)))

def candidates (regular : G.Regular D) (s : U → Option (Fin (D+1))) (u : U) : Finset (Fin (D+1)) :=
  if valid : (P.plan old earlier lightCap initialLoss).Valid earlier s then
    pairCandidates old regular (P.blocks (P.owner u)) (P.blocked old s u) (P.ends u).1 (P.ends u).2
      (P.forbidden earlier lightCap initialLoss valid u)
  else ∅

omit [Fintype B] in
theorem heavyUnits_card_le (b : B) :
    (P.heavyUnits lightCap b).card ≤ (heavyVertices G (P.blocks b) lightCap).card := by
  let us := P.heavyUnits lightCap b
  have one (u : ↥us) : ∃ x ∈ P.sources u.val, lightCap < exteriorWeight G (P.blocks b) x :=
    (Finset.mem_filter.mp u.property).2
  let representative (u : ↥us) : V := (one u).choose
  have injective : Function.Injective representative := by
    intro u v same
    apply Subtype.ext
    by_contra ne
    have first : representative u ∈ P.sources u.val := (one u).choose_spec.1
    have other : representative v ∈ P.sources v.val := (one v).choose_spec.1
    rw [same] at first
    exact Finset.disjoint_left.mp (P.disjoint ne) first other
  have inside : us.attach.image representative ⊆ heavyVertices G (P.blocks b) lightCap := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices _),(one u).choose_spec.2⟩
  calc
    _ = (us.attach.image representative).card := by
      rw [Finset.card_image_of_injective _ injective,Finset.card_attach]
    _ ≤ _ := Finset.card_le_card inside

omit [Fintype U] in
theorem heavyFor_card_mul_le (u : U) (degree : ∀ x, G.degree x ≤ D) :
    (Finset.univ.filter (P.heavyFor lightCap u)).card*(lightCap+1) ≤ 2*D := by
  let one := heavyBlocks G P.blocks (P.ends u).1 lightCap
  let two := heavyBlocks G P.blocks (P.ends u).2 lightCap
  have cover : Finset.univ.filter (P.heavyFor lightCap u) ⊆ one ∪ two := by
    intro b hb
    obtain ⟨x,source,heavy⟩ := (Finset.mem_filter.mp hb).2
    have exactSource : x=(P.ends u).1 ∨ x=(P.ends u).2 := by simpa [sources] using source
    rcases exactSource with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heavy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heavy⟩)
  have cap₁ := (heavyBlocks_card_mul_le G P.blocks _ lightCap P.blocksApart).trans (degree (P.ends u).1)
  have cap₂ := (heavyBlocks_card_mul_le G P.blocks _ lightCap P.blocksApart).trans (degree (P.ends u).2)
  calc
    _ ≤ (one.card+two.card)*(lightCap+1) :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card cover).trans (Finset.card_union_le _ _))
    _ = one.card*(lightCap+1)+two.card*(lightCap+1) := Nat.add_mul _ _ _
    _ ≤ D+D := Nat.add_le_add cap₁ cap₂
    _ = 2*D := (two_mul D).symm

theorem heavyPairsBan_card_le (u : U) (touchedCap moderateCap heavyCap : Nat)
    (touched : (Finset.univ.filter (P.heavyFor lightCap u)).card ≤ touchedCap)
    (moderate : ∀ b, (initiallyModerate old (P.blocks b) initialLoss).card ≤ moderateCap)
    (heavy : ∀ b, (heavyVertices G (P.blocks b) lightCap).card ≤ heavyCap) :
    (P.heavyPairsBan earlier lightCap initialLoss s u).card ≤ touchedCap*(moderateCap+2*heavyCap) := by
  refine (Finset.card_biUnion_le_card_mul _ _ (moderateCap+2*heavyCap) (fun b _ => ?_)).trans
    (Nat.mul_le_mul_right _ touched)
  have oldCap := (heavyLabels_card_le old earlier (P.blocks b) lightCap).trans (heavy b)
  have newCap := (valuesIn_card (P.heavyUnits lightCap b) s).trans
    ((P.heavyUnits_card_le lightCap b).trans (heavy b))
  have combine := (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (moderate b) oldCap)) newCap)
  exact combine.trans (by omega)

omit [Fintype B] in
theorem usedHeads_card (old : EdgeColoring G (Fin (D+1))) (b : B) :
    (P.usedHeads old s b).card ≤ 2*(P.blockUnits b).card := by
  unfold usedHeads
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro u _
  cases value : s u with
  | none => simp
  | some c => exact (valuesIn_card _ _).trans (P.units.sourceCap u)

theorem forbidden_card (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s) (u : U) :
    (P.forbidden earlier lightCap initialLoss valid u).card ≤
      (P.usedOrOmitted (P.owner u)).card+(P.blockUnits (P.owner u)).card+
        (neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card+
        (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card+
        (P.heavyPairsBan earlier lightCap initialLoss s u).card := by
  let joined := (P.plan old earlier lightCap initialLoss).merge earlier valid
  let first := P.exteriorLabels joined u (P.ends u).1
  let other := P.exteriorLabels joined u (P.ends u).2
  let labels := P.labelsInBlock s (P.owner u)
  let fixed := P.usedOrOmitted (P.owner u)
  let heavy := P.heavyPairsBan earlier lightCap initialLoss s u
  have row₁ : first.card ≤ (neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card := valuesIn_card _ _
  have row₂ : other.card ≤ (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card := valuesIn_card _ _
  have used : labels.card ≤ (P.blockUnits (P.owner u)).card := valuesIn_card _ _
  have group₁ := Finset.card_union_le other heavy
  have group₂ := Finset.card_union_le first (other ∪ heavy)
  have group₃ := Finset.card_union_le labels (first ∪ (other ∪ heavy))
  have group₄ := Finset.card_union_le fixed (labels ∪ (first ∪ (other ∪ heavy)))
  change (fixed ∪ (labels ∪ (first ∪ (other ∪ heavy)))).card ≤
    fixed.card+(P.blockUnits (P.owner u)).card+
      (neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card+
      (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card+heavy.card
  omega

/-- The old-edge and exterior exclusions each cost at most the
sum of the two endpoints' exterior degrees. -/
theorem candidates_card (regular : G.Regular D)
    (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s) (u : U) :
    D+1 ≤ (P.candidates earlier lightCap initialLoss regular s u).card +
      (P.usedOrOmitted (P.owner u)).card + (P.blockUnits (P.owner u)).card +
      2*((neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card+
        (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card) +
      2*((P.fixedHeads (P.owner u)).card+2*(P.blockUnits (P.owner u)).card+1) +
      (P.heavyPairsBan earlier lightCap initialLoss s u).card := by
  rw [candidates,dif_pos valid]
  have cap := pairCandidate_card old regular (P.blocks (P.owner u)) (P.blocked old s u)
    (P.ends u).1 (P.ends u).2 (P.forbidden earlier lightCap initialLoss valid u)
  have labelsBound := P.forbidden_card earlier lightCap initialLoss valid u
  have headsBound : (P.blocked old s u).card ≤ (P.fixedHeads (P.owner u)).card+
      2*(P.blockUnits (P.owner u)).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (P.usedHeads_card (s := s) old _) _)
  omega

end
end WeakTotalColoring.DenseAssignments.PairLayout

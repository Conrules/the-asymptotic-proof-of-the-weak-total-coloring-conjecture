import WeakTotalColoringMathlib.DenseHeavySetup
import WeakTotalColoringMathlib.DenseAvailabilityScales

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] [Fintype B]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}
variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))

structure PairedStage (regular : G.Regular D) (lightCap initialLoss L : Nat) where
  omitted : B → Finset (Fin (D+1))
  omissions : ∀ b, (omitted b).card = (narrowFor (old := old) blocks pairs width apart).omissionCount b ∧
    omitted b ∩ (narrowFor (old := old) blocks pairs width apart).narrowColors b = narrow.omittedNarrow b ∧
    Disjoint (omitted b) (narrow.chosenColors b)
  assignment : PairLayout.ComplementUnit pairs → Option (Fin (D+1))
  complete : ∀ u, ∃ c, assignment u=some c
  valid : (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).Valid
    (beforePairs blocks pairs width apart narrow) assignment
  scores : ∀ test, unitScore G blocks (old.missingColor regular)
    (fun b x => exteriorWeight G (blocks b) x ≤ lightCap)
    (pairLayout blocks pairs width apart narrow legal omitted).units assignment test ≤ L

theorem exists_pair_placement (regular : G.Regular D) {W L M R J lightCap initialLoss : Nat}
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < L)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (records : 4*D*(D+1) ≤ 2^(J+1))
    (large : 1000*L ≤ D) (close : ∀ b, D+1 ≤ (blocks b).card+L)
    (pairSmall : ∀ b, (pairs b).card ≤ L)
    (narrowSmall : ∀ b, (narrowFor (old := old) blocks pairs width apart).need b ≤ L)
    (headSmall : ∀ b, (sparseHeads blocks (sparse := sparse) b).card ≤ L)
    (interior : ∀ b x, x ∈ blocks b → 4*(neighbors G x \ blocks b).card ≤ D)
    (lowEnd : ∀ b e, e ∈ pairs b →
      (neighbors G e.1 \ blocks b).card ≤ L ∨ (neighbors G e.2 \ blocks b).card ≤ L)
    (lightWeight : 2*lightCap ≤ W) (missingWeight : 2*K ≤ W)
    (missingBound : ∀ b x c, (insideMissingRow G (old.missingColor regular) (blocks b) x c).card ≤ K)
    (touchedCap moderateCap heavyCap : Nat)
    (touchedBound : 2*D ≤ touchedCap*(lightCap+1))
    (moderateBound : ∀ b, (initiallyModerate old (blocks b) initialLoss).card ≤ moderateCap)
    (heavyBound : ∀ b, (heavyVertices G (blocks b) lightCap).card ≤ heavyCap)
    (heavyCost : touchedCap*(moderateCap+2*heavyCap) ≤ L)
    (boundary : ∀ b, (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤ M) :
    Nonempty (PairedStage narrow legal regular lightCap initialLoss L) := by
  obtain ⟨omitted,omissions⟩ := exists_omission_palettes blocks pairs width apart narrow
  let P := pairLayout blocks pairs width apart narrow legal omitted
  let earlier := beforePairs blocks pairs width apart narrow
  have blockUnits (b : B) : (P.blockUnits b).card = (pairs b).card :=
    PairLayout.ofComplementMatching_blockUnits_card blocks pairs legal apart
      (pairFixed blocks pairs width apart narrow) (pairUnavailable blocks pairs width apart narrow omitted) b
  have unavailable (b : B) : (P.usedOrOmitted b).card ≤ 3*L := by
    have omits := (omissions b).1
    change (omitted b).card = D+1-((blocks b).card-(pairs b).card) at omits
    have narrowCount := narrow.chosenColors_card b
    have loss : (P.usedOrOmitted b).card ≤ (omitted b).card+(narrow.chosenColors b).card :=
      Finset.card_union_le _ _
    have closeBlock := close b
    have pairsBlock := pairSmall b
    have needBlock := narrowSmall b
    omega
  have fixed (b : B) : (P.fixedHeads b).card ≤ 5*L := by
    have h := pairFixed_card_le blocks pairs width apart narrow legal b
    change (P.fixedHeads b).card ≤ _ at h
    have np := pairSmall b
    have nn := narrowSmall b
    have nh := headSmall b
    omega
  have touched (u : PairLayout.ComplementUnit pairs) : (Finset.univ.filter (P.heavyFor lightCap u)).card ≤ touchedCap :=
    Nat.le_of_mul_le_mul_right
      ((P.heavyFor_card_mul_le lightCap u (fun x => (regular x).le)).trans touchedBound)
      (Nat.succ_pos lightCap)
  have support (u : PairLayout.ComplementUnit pairs) :
      L+(P.usedOrOmitted (P.owner u)).card+(P.blockUnits (P.owner u)).card+
      2*((neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card+
        (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card)+
      2*((P.fixedHeads (P.owner u)).card+2*(P.blockUnits (P.owner u)).card+1)+
      touchedCap*(moderateCap+2*heavyCap) ≤ D+1 := by
    have first := interior (P.owner u) (P.ends u).1 (P.first_in u)
    have other := interior (P.owner u) (P.ends u).2 (P.other_in u)
    have low := lowEnd u.1 u.2.val u.2.property
    change (neighbors G (P.ends u).1 \ blocks (P.owner u)).card ≤ L ∨
      (neighbors G (P.ends u).2 \ blocks (P.owner u)).card ≤ L at low
    change 4*(neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card ≤ D at first
    change 4*(neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card ≤ D at other
    change (neighbors G (P.ends u).1 \ P.blocks (P.owner u)).card ≤ L ∨
      (neighbors G (P.ends u).2 \ P.blocks (P.owner u)).card ≤ L at low
    have used := unavailable (P.owner u)
    have units := (blockUnits (P.owner u)).trans_le (pairSmall (P.owner u))
    have heads := fixed (P.owner u)
    have Lpos : 0 < L := by omega
    rcases low with low | low <;> omega
  obtain ⟨assignment,complete,valid,scores⟩ := P.exists_pair_assignment earlier lightCap initialLoss regular
    W0 R0 budget margin supply low records
    (pairLayout_sourceFree blocks pairs width apart narrow legal omitted)
    (beforePairs_color_mem blocks pairs width apart narrow omitted)
    (beforePairs_head_mem blocks pairs width apart narrow)
    touchedCap moderateCap heavyCap K touched moderateBound heavyBound support lightWeight missingWeight missingBound boundary
  exact ⟨⟨omitted,omissions,assignment,complete,valid,scores⟩⟩

end
end WeakTotalColoring.DenseAssignments

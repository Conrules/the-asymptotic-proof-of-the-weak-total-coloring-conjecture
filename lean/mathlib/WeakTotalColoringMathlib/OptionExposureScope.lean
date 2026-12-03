import WeakTotalColoringMathlib.OptionExposureBudget
import WeakTotalColoringMathlib.OptionNarrowingLocalLemma

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
open Nibble
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

def exposureScope (layout : A.ExposureDesign) : Finset (Fin ((A.coinCount+n)+(A.coinCount+n))) :=
  (((A.acceptanceRead J layout.primary).image A.proposalSite ∪
    layout.primary.image A.acceptSite) ∪ layout.heads.image A.headSite) ∪
      layout.colors.image A.colorSite

theorem exposureScope_agrees (layout : A.ExposureDesign) (a b : A.RoundCoordinates)
    (agree : ∀ i ∈ A.exposureScope J layout, a i = b i) :
    (∀ e ∈ layout.primary, A.accepted J e (A.readNarrowingDraw a).proposals =
      A.accepted J e (A.readNarrowingDraw b).proposals) ∧
    (∀ y ∈ layout.heads, (A.readNarrowingDraw a).headCoins y = (A.readNarrowingDraw b).headCoins y) ∧
    (∀ e ∈ layout.colors, (A.readNarrowingDraw a).colorCoins e = (A.readNarrowingDraw b).colorCoins e) := by
  constructor
  · intro e em
    apply A.acceptance_agrees_of_reads J layout.primary _ _ _ _ e em
    · intro x mem
      have h : A.proposalSite x ∈ A.exposureScope J layout := Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,mem,rfl⟩)))
      rw [A.read_proposal, A.read_proposal, agree _ h]
    · intro f mem
      have h : A.acceptSite f ∈ A.exposureScope J layout := Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,mem,rfl⟩)))
      rw [A.read_acceptance, A.read_acceptance, agree _ h]
  · constructor
    · intro y mem
      have h : A.headSite y ∈ A.exposureScope J layout :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,mem,rfl⟩))
      rw [A.read_head, A.read_head, agree _ h]
    · intro e mem
      have h : A.colorSite e ∈ A.exposureScope J layout :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,mem,rfl⟩)
      rw [A.read_color, A.read_color, agree _ h]

theorem exposureScope_card_le (layout : A.ExposureDesign) :
    (A.exposureScope J layout).card ≤
      2*layout.primary.card + (A.touchedCompetitors J layout.primary).card +
        layout.heads.card + layout.colors.card := by
  let P := (A.acceptanceRead J layout.primary).image A.proposalSite
  let B := layout.primary.image A.acceptSite
  let H := layout.heads.image A.headSite
  let C := layout.colors.image A.colorSite
  have pCard : P.card ≤ layout.primary.card + (A.touchedCompetitors J layout.primary).card := by
    dsimp [P, acceptanceRead, touchedCompetitors]
    calc
      _ ≤ (Finset.image A.source (layout.primary ∪ layout.primary.biUnion (A.competitors J))).card :=
        Finset.card_image_le
      _ ≤ (layout.primary ∪ layout.primary.biUnion (A.competitors J)).card := Finset.card_image_le
      _ ≤ _ := Finset.card_union_le _ _
  have bCard : B.card ≤ layout.primary.card := Finset.card_image_le
  have hCard : H.card ≤ layout.heads.card := Finset.card_image_le
  have cCard : C.card ≤ layout.colors.card := Finset.card_image_le
  change (((P ∪ B) ∪ H) ∪ C).card ≤ _
  calc
    _ ≤ ((P ∪ B) ∪ H).card+C.card := Finset.card_union_le _ _
    _ ≤ ((P ∪ B).card+H.card)+C.card :=
      Nat.add_le_add (Finset.card_union_le _ _) le_rfl
    _ ≤ ((P.card+B.card)+H.card)+C.card :=
      Nat.add_le_add (Nat.add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl
    _ ≤ _ := by omega

theorem narrowingScope_card_le (test : NarrowingTest n q) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) :
    (A.narrowingScope J test).card ≤ 10*(D+1)^3 := by
  let desc := A.narrowingDesign J test
  have inequality := A.exposureScope_card_le J desc
  change (A.narrowingScope J test).card ≤ 2*desc.primary.card+(A.touchedCompetitors J desc.primary).card+
    desc.heads.card+desc.colors.card at inequality
  have hN := A.testedOptions_card_le_degrees J test dG dJ
  have hH : desc.heads.card ≤ D := (A.testedHeads_card_le J test).trans hN
  have hC : desc.colors.card ≤ D := (A.testedColors_card_le J test).trans hN
  have cap (e : A.Id) : (A.termAcceptances J test e).card ≤ 2*D := by
    have t := (A.sourceOptions_card_le_degree (A.source e)).trans (dG _)
    have h := (A.headOptions_card_le_degree (A.head e)).trans (dG _)
    have c := (A.colorNeighbors_card_le_degree J (A.source e) (A.color e)).trans (dJ _)
    cases test
    · exact (Finset.card_union_le _ _).trans (by omega)
    · exact (Finset.card_union_le _ _).trans (by omega)
    · exact (Finset.card_union_le _ _).trans (by omega)
  have hP : desc.primary.card ≤ D*(2*D) := by
    have h : desc.primary.card ≤ (A.testedOptions J test).card*(2*D) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => cap e)
    exact h.trans (Nat.mul_le_mul_right (2*D) hN)
  have hT := A.touchedCompetitors_card_le J test dG dJ
  refine inequality.trans ?_
  calc
    _ ≤ 2*(D*(2*D))+D*(2*D)^2+D+D := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hP) hT) hH) hC
    _ ≤ _ := by
      have a : D^3 ≤ (D+1)^3 := Nat.pow_le_pow_left (by omega) 3
      have b : D^2 ≤ (D+1)^3 := (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
      have c : D ≤ (D+1)^3 := (by omega : D ≤ D+1).trans (by
        calc
          _ = (D+1)^1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 3))
      nlinarith only [a,b,c]

theorem narrowingScope_column_le {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (i : Fin ((A.coinCount+n)+(A.coinCount+n))) :
    ((allNarrowingTests n q).filter (fun t => i ∈ A.narrowingScope J t)).card ≤
      (2*D+1)^5*(q+2) := by
  let atVertex := ballList (optionNeighborList G J) 5 (A.coordinateVertex i)
  let tests := (allNarrowingTests n q).filter (fun t => i ∈ A.narrowingScope J t)
  let all := atVertex.flatMap (narrowingTestsAt (q := q))
  have cover : tests ⊆ all.toFinset := by
    intro t tm
    have within := (optionRelations G J).within_symm
      (A.narrowingScope_near J t i (Finset.mem_filter.mp tm).2)
    have near : t.root ∈ atVertex := (mem_ballList_iff _ _ (optionNeighborList_iff G J) _ _ _).mpr within
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t.root,near,narrowingTest_mem_root t⟩)
  calc
    _ ≤ all.toFinset.card := Finset.card_le_card cover
    _ ≤ all.length := List.toFinset_card_le all
    _ ≤ atVertex.length*(q+2) := Nibble.flatMap_length_le _ _ _ (fun x _ =>
      (narrowingTestsAt_length (q := q) x).le)
    _ ≤ _ := Nat.mul_le_mul_right _ (ballList_length_le (optionNeighborList G J) (2*D+1)
      (fun x => optionNeighborList_length_le G J x dG dJ) 5 (A.coordinateVertex i))

end

end WeakTotalColoring.OptionTable


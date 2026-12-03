import WeakTotalColoringMathlib.OptionExposureConcentration
import WeakTotalColoringMathlib.OptionProposalReadCaps
import WeakTotalColoringMathlib.OptionScopeGeometry

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- A part of a weighted test in which sources and heads are distinct. -/
structure WeightedPiece where
  options : Finset A.Id
  sourceInj : ∀ e ∈ options, ∀ f ∈ options, A.source e = A.source f → e = f
  headInj : ∀ e ∈ options, ∀ f ∈ options, A.head e = A.head f → e = f

def weightedPieceReads (e : A.Id) : Finset A.Id :=
  A.sourceOptions (A.source e) ∪ A.headOptions (A.head e)

def weightedPieceLayout (piece : A.WeightedPiece) : A.ExposureDesign :=
  ⟨piece.options.biUnion A.weightedPieceReads, piece.options.image A.head, ∅⟩

variable (J : Graph (Fin n)) (piece : A.WeightedPiece)

def weightedKeptFlag (ω : A.NarrowingDraw) (e : A.Id) : Bool :=
  !(A.sourceTaken J (A.source e) ω.proposals) && A.headSurvives J ω (A.head e)

def weightedPieceStat (coeff : A.Id → ℚ) (ω : A.NarrowingDraw) : ℚ :=
  ∑ e ∈ piece.options, if A.weightedKeptFlag J ω e then coeff e else 0

theorem weightedFlag_agrees (a b : A.NarrowingDraw) (e : A.Id)
    (accept : ∀ f ∈ A.weightedPieceReads e, A.accepted J f a.proposals = A.accepted J f b.proposals)
    (head : a.headCoins (A.head e) = b.headCoins (A.head e)) :
    A.weightedKeptFlag J a e = A.weightedKeptFlag J b e := by
  unfold weightedKeptFlag
  rw [A.sourceTaken_agrees J a b (A.source e) (fun f h => accept f (Finset.mem_union_left _ h)),
    A.headSurvives_agrees J a b (A.head e) (fun f h => accept f (Finset.mem_union_right _ h)) head]

theorem weightedPiece_agrees (coeff : A.Id → ℚ) (a b : A.NarrowingDraw)
    (accept : ∀ g ∈ (A.weightedPieceLayout piece).primary,
      A.accepted J g a.proposals = A.accepted J g b.proposals)
    (heads : ∀ y ∈ (A.weightedPieceLayout piece).heads, a.headCoins y = b.headCoins y) :
    A.weightedPieceStat J piece coeff a = A.weightedPieceStat J piece coeff b := by
  unfold weightedPieceStat
  apply Finset.sum_congr rfl
  intro e em
  have flag := A.weightedFlag_agrees J a b e
    (fun f fm => accept f (Finset.mem_biUnion.mpr ⟨e,em,fm⟩))
    (heads _ (Finset.mem_image.mpr ⟨e,em,rfl⟩))
  rw [flag]

theorem weightedPiece_term_weight_le (headBound : ∀ y, A.headLoad y ≤ 1) (e : A.Id) :
    (∑ f ∈ A.weightedPieceReads e, A.weight f) ≤ 2 := by
  let S := A.sourceOptions (A.source e)
  let T := A.headOptions (A.head e)
  have exactSum := Finset.sum_union_inter (f := A.weight) (s₁ := S) (s₂ := T)
  have nonnegative : 0 ≤ ∑ f ∈ S ∩ T, A.weight f :=
    Finset.sum_nonneg fun f _ => by unfold weight; positivity
  have a := A.source_weight_sum_le_one (A.source e)
  have b : (∑ f ∈ T, A.weight f) ≤ 1 := headBound (A.head e)
  change (∑ f ∈ S ∪ T, A.weight f) ≤ 2
  change (∑ f ∈ S, A.weight f) ≤ 1 at a
  linarith only [exactSum, nonnegative, a, b]

theorem weightedPiece_term_card_le {D : Nat} (dG : ∀ x, G.degree x ≤ D) (e : A.Id) :
    (A.weightedPieceReads e).card ≤ 2*D := by
  unfold weightedPieceReads
  have s := (A.sourceOptions_card_le_degree (A.source e)).trans (dG _)
  have h := (A.headOptions_card_le_degree (A.head e)).trans (dG _)
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add s h).trans_eq (by omega))

theorem weightedPiece_competitor_count_le {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) :
    (A.touchedCompetitors J (A.weightedPieceLayout piece).primary).card ≤ piece.options.card*(2*D)^2 := by
  let S := piece.options
  let T := (A.weightedPieceLayout piece).primary
  let U := A.touchedCompetitors J T
  have tBound : T.card ≤ S.card*(2*D) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => A.weightedPiece_term_card_le dG e)
  have uBound : U.card ≤ T.card*(2*D) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => A.competitors_card_le_degrees J e dG dJ)
  exact uBound.trans ((Nat.mul_le_mul_right _ tBound).trans_eq (by ring))

private theorem weightedPiece_terms_per_acceptance (g : A.Id) :
    (piece.options.filter (fun e => g ∈ A.weightedPieceReads e)).card ≤ 2 := by
  let S := piece.options
  let row := S.filter (fun e => A.source e = A.source g)
  let col := S.filter (fun e => A.head e = A.head g)
  have sub : S.filter (fun e => g ∈ A.weightedPieceReads e) ⊆ row ∪ col := by
    intro e mem
    obtain ⟨em,cover⟩ := Finset.mem_filter.mp mem
    rcases Finset.mem_union.mp cover with a | b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨em,(A.mem_sourceOptions.mp a).symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨em,(A.mem_headOptions.mp b).symm⟩)
  have rowOne : row.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e em f fm
    obtain ⟨a,b⟩ := Finset.mem_filter.mp em
    obtain ⟨c,d⟩ := Finset.mem_filter.mp fm
    exact piece.sourceInj e a f c (b.trans d.symm)
  have colOne : col.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e em f fm
    obtain ⟨a,b⟩ := Finset.mem_filter.mp em
    obtain ⟨c,d⟩ := Finset.mem_filter.mp fm
    exact piece.headInj e a f c (b.trans d.symm)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add rowOne colOne))

def weightedPieceChanged (a b : A.NarrowingDraw) : Finset A.Id :=
  piece.options.filter (fun e => A.weightedKeptFlag J a e ≠ A.weightedKeptFlag J b e)

theorem weightedPieceChanged_card_le (a b : A.NarrowingDraw) :
    (A.weightedPieceChanged J piece a b).card ≤
      2*(A.changedAcceptances J (A.weightedPieceLayout piece).primary a.proposals b.proposals).card +
        (A.changedHeadCoins a b).card := by
  let S := piece.options
  let T := (A.weightedPieceLayout piece).primary
  let X := A.changedAcceptances J T a.proposals b.proposals
  let Y := A.changedHeadCoins a b
  let F := fun g => S.filter (fun e => g ∈ A.weightedPieceReads e)
  let H := fun y => S.filter (fun e => A.head e = y)
  have included : A.weightedPieceChanged J piece a b ⊆ X.biUnion F ∪ Y.biUnion H := by
    intro e em
    obtain ⟨em, diff⟩ := Finset.mem_filter.mp em
    by_contra absent
    apply diff
    apply A.weightedFlag_agrees J a b e
    · intro g gm
      by_contra changed
      have x : g ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,em,gm⟩, changed⟩
      exact absent (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g,x,Finset.mem_filter.mpr ⟨em,gm⟩⟩))
    · by_contra changed
      have y : A.head e ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,changed⟩
      exact absent (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨A.head e,y,Finset.mem_filter.mpr ⟨em,rfl⟩⟩))
  have h (y : Fin n) : (H y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e em f fm
    obtain ⟨es,eh⟩ := Finset.mem_filter.mp em
    obtain ⟨fs,fh⟩ := Finset.mem_filter.mp fm
    exact piece.headInj e es f fs (eh.trans fh.symm)
  calc
    _ ≤ (X.biUnion F ∪ Y.biUnion H).card := Finset.card_le_card included
    _ ≤ (X.biUnion F).card+(Y.biUnion H).card := Finset.card_union_le _ _
    _ ≤ X.card*2+Y.card*1 :=
      Nat.add_le_add (Finset.card_biUnion_le_card_mul _ _ _ (fun g _ => A.weightedPiece_terms_per_acceptance piece g))
        (Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => h y))
    _ = _ := by simp only [Nat.mul_one, Nat.mul_comm _ 2, X, Y, T]

end

end WeakTotalColoring.OptionTable


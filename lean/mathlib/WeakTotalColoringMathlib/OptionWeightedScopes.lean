import WeakTotalColoringMathlib.OptionWeightedPieceConcentration
import WeakTotalColoringMathlib.OptionExposureScope

namespace WeakTotalColoring.OptionTable

open FiniteProbability Nibble
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

abbrev weightedPieceScope (piece : A.WeightedPiece) :=
  A.exposureScope J (A.weightedPieceLayout piece)

theorem weightedPiece_scope_agrees (piece : A.WeightedPiece) (b : A.Id → ℚ) (ω v : A.RoundCoordinates)
    (agrees : ∀ i ∈ A.weightedPieceScope J piece, ω i = v i) :
    A.weightedPieceStat J piece b (A.readNarrowingDraw ω) =
      A.weightedPieceStat J piece b (A.readNarrowingDraw v) := by
  obtain ⟨accept,head,_⟩ := A.exposureScope_agrees J (A.weightedPieceLayout piece) ω v agrees
  exact A.weightedPiece_agrees J piece b _ _ accept head

theorem weightedPiece_scope_card_le (piece : A.WeightedPiece) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) (card : piece.options.card ≤ D) :
    (A.weightedPieceScope J piece).card ≤ 10*(D+1)^3 := by
  let desc := A.weightedPieceLayout piece
  have h := A.exposureScope_card_le J desc
  have hT : desc.primary.card ≤ D*(2*D) :=
    (Finset.card_biUnion_le_card_mul piece.options A.weightedPieceReads (2*D)
      (fun e _ => A.weightedPiece_term_card_le dG e)).trans (Nat.mul_le_mul_right _ card)
  have hU : (A.touchedCompetitors J desc.primary).card ≤ D*(2*D)^2 :=
    (A.weightedPiece_competitor_count_le J piece dG dJ).trans (Nat.mul_le_mul_right _ card)
  have hH : desc.heads.card ≤ D := Finset.card_image_le.trans card
  have hC : desc.colors.card = 0 := rfl
  refine h.trans ?_
  rw [hC, Nat.add_zero]
  calc
    _ ≤ 2*(D*(2*D))+D*(2*D)^2+D := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hT) hU) hH
    _ ≤ _ := by
      have a : D^3 ≤ (D+1)^3 := Nat.pow_le_pow_left (by omega) 3
      have b : D^2 ≤ (D+1)^3 := (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
      have c : D ≤ (D+1)^3 := (by omega : D ≤ D+1).trans (by
        calc
          _ = (D+1)^1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 3))
      nlinarith only [a,b,c]

/-- Every coordinate read by a weighted piece is within four steps of
the source of one of its tested options. -/
theorem weightedPiece_scope_near (piece : A.WeightedPiece)
    (i : Fin ((A.coinCount+n)+(A.coinCount+n))) (mem : i ∈ A.weightedPieceScope J piece) :
    ∃ e ∈ piece.options, (optionRelations G J).Within 4 (A.source e) (A.coordinateVertex i) := by
  let R := optionRelations G J
  let T := (A.weightedPieceLayout piece).primary
  have fromPrimary (g : A.Id) (gm : g ∈ T) :
      ∃ e ∈ piece.options, R.Within 2 (A.source e) (A.source g) := by
    obtain ⟨e,em,near⟩ := Finset.mem_biUnion.mp gm
    refine ⟨e,em,?_⟩
    rcases Finset.mem_union.mp near with h | h
    · have eq := A.mem_sourceOptions.mp h
      rw [eq]
      exact R.within_self 2 _
    · exact A.sameHead_within_two J e g (A.mem_headOptions.mp h).symm
  rcases Finset.mem_union.mp mem with first | no
  · rcases Finset.mem_union.mp first with primary | heads
    · rcases Finset.mem_union.mp primary with rows | accept
      · obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp rows
        obtain ⟨g,gm,rfl⟩ := Finset.mem_image.mp xm
        rw [A.coordinateVertex_proposal]
        rcases Finset.mem_union.mp gm with gT | gComp
        · obtain ⟨e,em,near⟩ := fromPrimary g gT
          exact ⟨e,em,R.within_join near (R.within_self 2 _)⟩
        · obtain ⟨h,hm,hit⟩ := Finset.mem_biUnion.mp gComp
          obtain ⟨e,em,near⟩ := fromPrimary h hm
          exact ⟨e,em,R.within_join near (A.near_competitor J h g hit)⟩
      · obtain ⟨g,gm,rfl⟩ := Finset.mem_image.mp accept
        rw [A.coordinateVertex_accept]
        obtain ⟨e,em,near⟩ := fromPrimary g gm
        exact ⟨e,em,R.within_join near (R.within_self 2 _)⟩
    · obtain ⟨y,ym,rfl⟩ := Finset.mem_image.mp heads
      obtain ⟨e,em,rfl⟩ := Finset.mem_image.mp ym
      rw [A.coordinateVertex_head]
      have path : R.Within 1 (A.source e) (A.head e) :=
        ⟨A.head e,A.headOfOption_neighbor J e,rfl⟩
      exact ⟨e,em,R.within_join path (R.within_self 3 _)⟩
  · obtain ⟨e,em,_⟩ := Finset.mem_image.mp no
    exact False.elim (Finset.notMem_empty _ em)

/-- A polynomial incidence bound for matching pieces yields a
polynomial bound on the dependency at each independent coordinate. -/
theorem weightedPiece_scope_column_le {I : Type*} (tests : Finset I) (pieces : I → A.WeightedPiece)
    {D multiplicity : Nat} (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (uses : ∀ e, (tests.filter (fun t => e ∈ (pieces t).options)).card ≤ multiplicity)
    (i : Fin ((A.coinCount+n)+(A.coinCount+n))) :
    (tests.filter (fun t => i ∈ A.weightedPieceScope J (pieces t))).card ≤
      (2*D+1)^4*D*multiplicity := by
  let around := ballList (optionNeighborList G J) 4 (A.coordinateVertex i)
  let roots := around.toFinset
  let options := roots.biUnion A.sourceOptions
  let cover := options.biUnion (fun e => tests.filter (fun t => e ∈ (pieces t).options))
  have sub : tests.filter (fun t => i ∈ A.weightedPieceScope J (pieces t)) ⊆ cover := by
    intro t tm
    obtain ⟨mem,reads⟩ := Finset.mem_filter.mp tm
    obtain ⟨e,em,near⟩ := A.weightedPiece_scope_near J (pieces t) i reads
    have path := (optionRelations G J).within_symm near
    have closer : A.source e ∈ around := (mem_ballList_iff _ _ (optionNeighborList_iff G J) _ _ _).mpr path
    have opts : e ∈ options := Finset.mem_biUnion.mpr ⟨A.source e,List.mem_toFinset.mpr closer,A.mem_sourceOptions.mpr rfl⟩
    exact Finset.mem_biUnion.mpr ⟨e,opts,Finset.mem_filter.mpr ⟨mem,em⟩⟩
  have rootsBound : roots.card ≤ (2*D+1)^4 := (List.toFinset_card_le _).trans
    (ballList_length_le (optionNeighborList G J) (2*D+1) (fun x => optionNeighborList_length_le G J x dG dJ) 4 _)
  have optsBound : options.card ≤ roots.card*D :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => (A.sourceOptions_card_le_degree x).trans (dG x))
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => uses e)).trans
    (Nat.mul_le_mul_right _ (optsBound.trans (Nat.mul_le_mul_right _ rootsBound))))

end

end WeakTotalColoring.OptionTable


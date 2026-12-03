import WeakTotalColoringMathlib.OptionNarrowingLaw
import WeakTotalColoringMathlib.ConcatenatedTrials

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

abbrev rowDomain (x : Fin n) := Option (Fin (A.row x).length)
abbrev coinCount := Fintype.card A.Id
abbrev coinDomain (_ : Fin A.coinCount) := Bool
abbrev headDomain (_ : Fin n) := Bool
abbrev proposalBlock := concatenatedDomain A.rowDomain A.coinDomain
abbrev retentionBlock := concatenatedDomain (headDomain (n := n)) A.coinDomain

abbrev roundDomain := concatenatedDomain A.proposalBlock A.retentionBlock
abbrev RoundCoordinates := ∀ i, A.roundDomain i

def coinIndex : A.Id ≃ Fin A.coinCount := Fintype.equivFin A.Id

def narrowCoordinateTrials {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) :
    ∀ i, FiniteProbability (A.roundDomain i) :=
  concatenatedTrials
    (concatenatedTrials (fun j => colors (A.coinIndex.symm j)) heads)
    (concatenatedTrials (fun j => acceptance (A.coinIndex.symm j)) (A.rowTrials p p0 p1))

def readNarrowingDraw (ω : A.RoundCoordinates) : A.NarrowingDraw :=
  let left : (i : Fin (A.coinCount+n)) → A.proposalBlock i := concatenatedLeft ω
  let right : (i : Fin (A.coinCount+n)) → A.retentionBlock i := concatenatedRight ω
  ⟨(concatenatedLeft left, fun f => concatenatedRight left (A.coinIndex f)),
    concatenatedLeft right, fun f => concatenatedRight right (A.coinIndex f)⟩

def decodedOffers (ω : A.RoundCoordinates) : A.Outcome := (A.readNarrowingDraw ω).proposals.1

theorem expectation_coordinate_narrowing {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) (f : A.NarrowingDraw → ℚ) :
    (independentTrials (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).expectation
      (fun ω => f (A.readNarrowingDraw ω)) =
    (A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors).expectation f := by
  let R := A.rowTrials p p0 p1
  let C := fun j => acceptance (A.coinIndex.symm j)
  let S := fun j => colors (A.coinIndex.symm j)
  let P := concatenatedTrials C R
  let Q := concatenatedTrials S heads
  let h := fun (left : ∀ i, A.proposalBlock i) (right : ∀ i, A.retentionBlock i) =>
    f ⟨(concatenatedLeft left, fun e => concatenatedRight left (A.coinIndex e)),
      concatenatedLeft right, fun e => concatenatedRight right (A.coinIndex e)⟩
  change (independentTrials (concatenatedTrials Q P)).expectation
      (fun ω => h (concatenatedLeft ω) (concatenatedRight ω)) = _
  rw [expectation_concatenatedTrials P Q h]
  have right (left : ∀ i, A.proposalBlock i) :
      (independentTrials Q).expectation (h left) =
        (independentTrials heads).expectation (fun head =>
          (independentTrials S).expectation (fun coin =>
            f ⟨(concatenatedLeft left, fun e => concatenatedRight left (A.coinIndex e)),
              head, fun e => coin (A.coinIndex e)⟩)) :=
    expectation_concatenatedTrials heads S (fun head coin =>
      f ⟨(concatenatedLeft left, fun e => concatenatedRight left (A.coinIndex e)),
        head, fun e => coin (A.coinIndex e)⟩)
  simp_rw [right]
  let g := fun (row : A.Outcome) (coin : Fin A.coinCount → Bool) =>
    (independentTrials heads).expectation (fun head =>
      (independentTrials S).expectation (fun other =>
        f ⟨(row, fun e => coin (A.coinIndex e)), head, fun e => other (A.coinIndex e)⟩))
  change (independentTrials P).expectation (fun left => g (concatenatedLeft left) (concatenatedRight left)) = _
  rw [expectation_concatenatedTrials R C g]
  unfold narrowingLaw acceptanceRound coinField
  simp only [expectation_map, expectation_product, g]
  rfl

def proposalSite (x : Fin n) :=
  concatenatedLeftIndex (A.coinCount+n) (concatenatedLeftIndex A.coinCount x)

def acceptSite (e : A.Id) :=
  concatenatedLeftIndex (A.coinCount+n) (concatenatedRightIndex (A.coinIndex e) n)

def headSite (y : Fin n) :=
  concatenatedRightIndex (concatenatedLeftIndex A.coinCount y) (A.coinCount+n)

def colorSite (e : A.Id) :=
  concatenatedRightIndex (concatenatedRightIndex (A.coinIndex e) n) (A.coinCount+n)

def coordinateVertex (i : Fin ((A.coinCount+n)+(A.coinCount+n))) : Fin n :=
  let side := @splitConcatenatedIndex (A.coinCount+n) (A.coinCount+n) i
  let read := fun j : Fin (A.coinCount+n) =>
    match @splitConcatenatedIndex A.coinCount n j with
    | .inl x => x
    | .inr e => A.source (A.coinIndex.symm e)
  side.elim read read

@[simp] theorem coordinateVertex_proposal (x : Fin n) :
    A.coordinateVertex (A.proposalSite x) = x := by
  simp [coordinateVertex, proposalSite]

@[simp] theorem coordinateVertex_accept (e : A.Id) :
    A.coordinateVertex (A.acceptSite e) = A.source e := by
  simp [coordinateVertex, acceptSite]

@[simp] theorem coordinateVertex_head (y : Fin n) :
    A.coordinateVertex (A.headSite y) = y := by
  simp [coordinateVertex, headSite]

@[simp] theorem coordinateVertex_color (e : A.Id) :
    A.coordinateVertex (A.colorSite e) = A.source e := by
  simp [coordinateVertex, colorSite]

theorem proposalSite_type (x : Fin n) : A.roundDomain (A.proposalSite x) = A.rowDomain x :=
  (concatenatedLeft_type A.proposalBlock A.retentionBlock (concatenatedLeftIndex A.coinCount x)).trans
    (concatenatedLeft_type A.rowDomain A.coinDomain x)

theorem acceptSite_type (e : A.Id) : A.roundDomain (A.acceptSite e) = Bool :=
  (concatenatedLeft_type A.proposalBlock A.retentionBlock (concatenatedRightIndex (A.coinIndex e) n)).trans
    (concatenatedRight_type A.rowDomain A.coinDomain (A.coinIndex e))

theorem headSite_type (y : Fin n) : A.roundDomain (A.headSite y) = Bool :=
  (concatenatedRight_type A.proposalBlock A.retentionBlock (concatenatedLeftIndex A.coinCount y)).trans
    (concatenatedLeft_type (headDomain (n := n)) A.coinDomain y)

theorem colorSite_type (e : A.Id) : A.roundDomain (A.colorSite e) = Bool :=
  (concatenatedRight_type A.proposalBlock A.retentionBlock (concatenatedRightIndex (A.coinIndex e) n)).trans
    (concatenatedRight_type (headDomain (n := n)) A.coinDomain (A.coinIndex e))

theorem read_proposal (ω : A.RoundCoordinates) (x : Fin n) :
    (A.readNarrowingDraw ω).proposals.1 x = cast (A.proposalSite_type x) (ω (A.proposalSite x)) := by
  change concatenatedLeft (concatenatedLeft ω) x = _
  rw [concatenatedLeft_val, concatenatedLeft_val, cast_cast]
  rfl

theorem read_acceptance (ω : A.RoundCoordinates) (e : A.Id) :
    (A.readNarrowingDraw ω).proposals.2 e = cast (A.acceptSite_type e) (ω (A.acceptSite e)) := by
  change concatenatedRight (concatenatedLeft ω) (A.coinIndex e) = _
  rw [concatenatedRight_val, concatenatedLeft_val, cast_cast]
  rfl

theorem read_head (ω : A.RoundCoordinates) (y : Fin n) :
    (A.readNarrowingDraw ω).headCoins y = cast (A.headSite_type y) (ω (A.headSite y)) := by
  change concatenatedLeft (concatenatedRight ω) y = _
  rw [concatenatedLeft_val, concatenatedRight_val, cast_cast]
  rfl

theorem read_color (ω : A.RoundCoordinates) (e : A.Id) :
    (A.readNarrowingDraw ω).colorCoins e = cast (A.colorSite_type e) (ω (A.colorSite e)) := by
  change concatenatedRight (concatenatedRight ω) (A.coinIndex e) = _
  rw [concatenatedRight_val, concatenatedRight_val, cast_cast]
  rfl

theorem coordinate_proposal_mass {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) (x : Fin n) (test : A.rowDomain x → Bool) :
    (A.narrowCoordinateTrials p0 p1 acceptance heads colors (A.proposalSite x)).mass
      (fun z => test (cast (A.proposalSite_type x) z)) = (A.rowTrials p p0 p1 x).mass test := by
  let R := A.rowTrials p p0 p1
  let C := fun j => acceptance (A.coinIndex.symm j)
  let S := fun j => colors (A.coinIndex.symm j)
  let P := concatenatedTrials C R
  let Q := concatenatedTrials S heads
  have first := mass_concatenatedLeft P Q (concatenatedLeftIndex A.coinCount x)
    (fun z => test (cast (concatenatedLeft_type A.rowDomain A.coinDomain x) z))
  simp only [cast_cast] at first
  change _ = (R x).mass test
  exact first.trans (mass_concatenatedLeft R C x test)

theorem proposalSite_inj : Function.Injective A.proposalSite :=
  (concatenatedLeftIndex_injective _ _).comp (concatenatedLeftIndex_injective _ _)

theorem acceptSite_inj : Function.Injective A.acceptSite :=
  (concatenatedLeftIndex_injective _ _).comp ((concatenatedRightIndex_injective _ _).comp A.coinIndex.injective)

theorem headSite_inj : Function.Injective A.headSite :=
  (concatenatedRightIndex_injective _ _).comp (concatenatedLeftIndex_injective _ _)

theorem colorSite_inj : Function.Injective A.colorSite :=
  (concatenatedRightIndex_injective _ _).comp ((concatenatedRightIndex_injective _ _).comp A.coinIndex.injective)

end

end WeakTotalColoring.OptionTable


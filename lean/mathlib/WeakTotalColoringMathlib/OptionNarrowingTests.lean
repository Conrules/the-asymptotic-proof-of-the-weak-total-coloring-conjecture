import WeakTotalColoringMathlib.OptionNarrowing
import WeakTotalColoringMathlib.OptionAcceptanceLocality

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- Index the three sums used in a narrowing round. -/
inductive NarrowingTest (n q : Nat) where
  | source (x : Fin n)
  | head (y : Fin n)
  | color (x : Fin n) (c : Fin q)

variable (J : Graph (Fin n))

def testedOptions : NarrowingTest n q → Finset A.Id
  | .source x => A.sourceOptions x
  | .head y => A.headOptions y
  | .color x c => A.colorNeighbors J x c

def testWeight (test : NarrowingTest n q) (e : A.Id) : ℚ :=
  match test with
  | .source _ => 1
  | .head _ | .color _ _ => A.weight e

def testFlag (sample : A.NarrowingDraw) (test : NarrowingTest n q) (e : A.Id) : Bool :=
  match test with
  | .source _ => A.headSurvives J sample (A.head e) && A.colorSurvives J sample e
  | .head _ => !(A.sourceTaken J (A.source e) sample.proposals) && A.colorSurvives J sample e
  | .color _ _ => !(A.sourceTaken J (A.source e) sample.proposals) && A.headSurvives J sample (A.head e)

def statistic (sample : A.NarrowingDraw) (test : NarrowingTest n q) : ℚ :=
  ∑ e ∈ A.testedOptions J test, if A.testFlag J sample test e then A.testWeight test e else 0

def termAcceptances (test : NarrowingTest n q) (e : A.Id) : Finset A.Id :=
  match test with
  | .source _ => A.headOptions (A.head e) ∪ A.colorNeighbors J (A.source e) (A.color e)
  | .head _ => A.sourceOptions (A.source e) ∪ A.colorNeighbors J (A.source e) (A.color e)
  | .color _ _ => A.sourceOptions (A.source e) ∪ A.headOptions (A.head e)

def termHeadCoins (test : NarrowingTest n q) (e : A.Id) : Finset (Fin n) :=
  match test with
  | .source _ | .color _ _ => {A.head e}
  | .head _ => ∅

def termColorCoins (test : NarrowingTest n q) (e : A.Id) : Finset A.Id :=
  match test with
  | .source _ | .head _ => {e}
  | .color _ _ => ∅

def testedAcceptances (test : NarrowingTest n q) : Finset A.Id :=
  (A.testedOptions J test).biUnion (A.termAcceptances J test)

def testedHeads (test : NarrowingTest n q) : Finset (Fin n) :=
  (A.testedOptions J test).biUnion (A.termHeadCoins test)

def testedColors (test : NarrowingTest n q) : Finset A.Id :=
  (A.testedOptions J test).biUnion (A.termColorCoins test)

def acceptanceRead (S : Finset A.Id) : Finset (Fin n) :=
  (S ∪ S.biUnion (A.competitors J)).image A.source

private theorem same_exists_acceptance (a b : A.NarrowingDraw) (S : Finset A.Id)
    (h : ∀ f ∈ S, A.accepted J f a.proposals = A.accepted J f b.proposals) :
    decide (∃ f ∈ S, A.accepted J f a.proposals = true) =
      decide (∃ f ∈ S, A.accepted J f b.proposals = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨f,m,hf⟩
    exact ⟨f,m,(h f m).symm.trans hf⟩
  · rintro ⟨f,m,hf⟩
    exact ⟨f,m,(h f m).trans hf⟩

theorem headSurvives_agrees (a b : A.NarrowingDraw) (y : Fin n)
    (h : ∀ f ∈ A.headOptions y, A.accepted J f a.proposals = A.accepted J f b.proposals)
    (c : a.headCoins y = b.headCoins y) :
    A.headSurvives J a y = A.headSurvives J b y := by
  unfold headSurvives headTaken
  rw [c]
  exact congrArg (fun v => !v && b.headCoins y) (A.same_exists_acceptance J a b _ h)

theorem sourceTaken_agrees (a b : A.NarrowingDraw) (x : Fin n)
    (h : ∀ f ∈ A.sourceOptions x, A.accepted J f a.proposals = A.accepted J f b.proposals) :
    A.sourceTaken J x a.proposals = A.sourceTaken J x b.proposals :=
  A.same_exists_acceptance J a b _ h

private theorem colorSurvives_agrees (a b : A.NarrowingDraw) (e : A.Id)
    (h : ∀ f ∈ A.colorNeighbors J (A.source e) (A.color e),
      A.accepted J f a.proposals = A.accepted J f b.proposals)
    (c : a.colorCoins e = b.colorCoins e) :
    A.colorSurvives J a e = A.colorSurvives J b e := by
  unfold colorSurvives
  rw [c]
  exact congrArg (fun v => !v && b.colorCoins e) (A.same_exists_acceptance J a b _ h)

theorem testFlag_agrees (test : NarrowingTest n q) (e : A.Id) (a b : A.NarrowingDraw)
    (acceptance : ∀ f ∈ A.termAcceptances J test e, A.accepted J f a.proposals = A.accepted J f b.proposals)
    (heads : ∀ y ∈ A.termHeadCoins test e, a.headCoins y = b.headCoins y)
    (colors : ∀ f ∈ A.termColorCoins test e, a.colorCoins f = b.colorCoins f) :
    A.testFlag J a test e = A.testFlag J b test e := by
  cases test
  · unfold testFlag
    rw [A.headSurvives_agrees J a b _ (fun f hf => acceptance f (Finset.mem_union_left _ hf))
      (heads _ (Finset.mem_singleton_self _)),
      A.colorSurvives_agrees J a b e (fun f hf => acceptance f (Finset.mem_union_right _ hf))
        (colors _ (Finset.mem_singleton_self _))]
  · unfold testFlag sourceTaken
    rw [A.colorSurvives_agrees J a b e (fun f hf => acceptance f (Finset.mem_union_right _ hf))
      (colors _ (Finset.mem_singleton_self _))]
    exact congrArg (fun v => !v && A.colorSurvives J b e)
      (A.same_exists_acceptance J a b _ (fun f hf => acceptance f (Finset.mem_union_left _ hf)))
  · unfold testFlag sourceTaken
    rw [A.headSurvives_agrees J a b _ (fun f hf => acceptance f (Finset.mem_union_right _ hf))
      (heads _ (Finset.mem_singleton_self _))]
    exact congrArg (fun v => !v && A.headSurvives J b (A.head e))
      (A.same_exists_acceptance J a b _ (fun f hf => acceptance f (Finset.mem_union_left _ hf)))

theorem acceptance_agrees_of_reads (S : Finset A.Id) (a b : A.NarrowingDraw)
    (rows : ∀ x ∈ A.acceptanceRead J S, a.proposals.1 x = b.proposals.1 x)
    (coins : ∀ e ∈ S, a.proposals.2 e = b.proposals.2 e) (g : A.Id) (hg : g ∈ S) :
    A.accepted J g a.proposals = A.accepted J g b.proposals := by
  have original : ∀ e ∈ S ∪ S.biUnion (A.competitors J), A.proposed e a.proposals.1 = A.proposed e b.proposals.1 := by
    intro e he
    have h := rows (A.source e) (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    unfold proposed
    rw [h]
  have iso : A.isolated J g a.proposals.1 = A.isolated J g b.proposals.1 := by
    unfold isolated
    apply congrArg Bool.not
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Finset.mem_toList]
    constructor
    · rintro ⟨f,hf,proposed⟩
      exact ⟨f,hf,(original f (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg,hf⟩))).symm.trans proposed⟩
    · rintro ⟨f,hf,proposed⟩
      exact ⟨f,hf,(original f (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg,hf⟩))).trans proposed⟩
  unfold accepted
  rw [original g (Finset.mem_union_left _ hg), iso, coins g hg]

/-- Each statistic is determined by the indicated proposal rows and
the three independent sets of coin coordinates. -/
theorem statistic_agrees (test : NarrowingTest n q) (a b : A.NarrowingDraw)
    (rows : ∀ x ∈ A.acceptanceRead J (A.testedAcceptances J test), a.proposals.1 x = b.proposals.1 x)
    (acceptanceCoins : ∀ e ∈ A.testedAcceptances J test, a.proposals.2 e = b.proposals.2 e)
    (heads : ∀ y ∈ A.testedHeads J test, a.headCoins y = b.headCoins y)
    (colors : ∀ e ∈ A.testedColors J test, a.colorCoins e = b.colorCoins e) :
    A.statistic J a test = A.statistic J b test := by
  unfold statistic
  apply Finset.sum_congr rfl
  intro e he
  have flag := A.testFlag_agrees J test e a b
    (fun g hg => A.acceptance_agrees_of_reads J _ a b rows acceptanceCoins g (Finset.mem_biUnion.mpr ⟨e,he,hg⟩))
    (fun y hy => heads y (Finset.mem_biUnion.mpr ⟨e,he,hy⟩))
    (fun g hg => colors g (Finset.mem_biUnion.mpr ⟨e,he,hg⟩))
  rw [flag]

end

end WeakTotalColoring.OptionTable


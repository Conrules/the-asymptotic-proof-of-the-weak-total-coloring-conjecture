import WeakTotalColoringMathlib.OptionNarrowing
import WeakTotalColoringMathlib.OptionTerminalSelection
import WeakTotalColoringMathlib.OptionChangeCases

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n)) (sample : A.NarrowingDraw) (factor : ℚ)

def narrowedEmbedding : (A.narrowed J sample factor).Id ↪ A.Id :=
  A.trimEmbedding (A.survives J sample) (A.roundQuota J sample factor)

theorem narrowedEmbedding_survives (e : (A.narrowed J sample factor).Id) :
    A.survives J sample (A.narrowedEmbedding J sample factor e) = true :=
  A.liftTrim_survives (A.survives J sample) (A.roundQuota J sample factor) e

theorem narrowedEmbedding_not_sourceTaken (e : (A.narrowed J sample factor).Id) :
    A.sourceTaken J (A.source (A.narrowedEmbedding J sample factor e)) sample.proposals = false := by
  have h := A.narrowedEmbedding_survives J sample factor e
  unfold survives at h
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simpa only [Bool.not_eq_true'] using a

theorem accepted_not_competes_narrowed {e : A.Id} (chosen : A.accepted J e sample.proposals = true)
    (f : (A.narrowed J sample factor).Id) :
    ¬ A.Competes J e (A.narrowedEmbedding J sample factor f) := by
  let g := A.narrowedEmbedding J sample factor f
  have h := A.narrowedEmbedding_survives J sample factor f
  change A.survives J sample g = true at h
  unfold survives at h
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have second := (Bool.and_eq_true_iff.mp h).2
  rintro ⟨_, same | ⟨adj, color⟩⟩
  · have member : e ∈ A.headOptions (A.head g) := A.mem_headOptions.mpr same
    have taken : A.headTaken J (A.head g) sample.proposals = true :=
      decide_eq_true ⟨e, member, chosen⟩
    simp [headSurvives, taken] at first
  · have member : e ∈ A.colorNeighbors J (A.source g) (A.color g) :=
      A.mem_colorNeighbors.mpr ⟨J.adj_symm adj, color⟩
    have taken : (∃ a ∈ A.colorNeighbors J (A.source g) (A.color g),
        A.accepted J a sample.proposals = true) := ⟨e, member, chosen⟩
    unfold colorSurvives at second
    have rejected := (Bool.and_eq_true_iff.mp second).1
    have no : decide (∃ a ∈ A.colorNeighbors J (A.source g) (A.color g),
        A.accepted J a sample.proposals = true) = false := by
      simpa only [Bool.not_eq_true'] using rejected
    exact (Bool.eq_false_iff.mp no) (decide_eq_true taken)

/-- Lift the final choice in a narrowed row, while retaining the
actual accepted proposal at every source already selected in the round. -/
def extendNarrowedChoice (later : (A.narrowed J sample factor).Outcome) : A.Outcome :=
  fun x => if A.sourceTaken J x sample.proposals then sample.proposals.1 x else
    (later x).map fun i => (A.narrowedEmbedding J sample factor ⟨x,i⟩).2

theorem laterIndex_exists (later : (A.narrowed J sample factor).Outcome)
    {e : A.Id} (sel : A.Selects (A.extendNarrowedChoice J sample factor later) e) :
    A.accepted J e sample.proposals = true ∨
      ∃ f : (A.narrowed J sample factor).Id,
        (A.narrowed J sample factor).Selects later f ∧ A.narrowedEmbedding J sample factor f = e := by
  obtain ⟨x,i⟩ := e
  change (if A.sourceTaken J x sample.proposals then sample.proposals.1 x else
    (later x).map (fun j => (A.narrowedEmbedding J sample factor ⟨x,j⟩).2)) = some i at sel
  cases taken : A.sourceTaken J x sample.proposals
  · rw [if_neg (by simp [taken])] at sel
    obtain ⟨j, hj, eq⟩ := Option.map_eq_some_iff.mp sel
    exact Or.inr ⟨⟨x,j⟩, hj, congrArg (Sigma.mk x) eq⟩
  · rw [if_pos taken] at sel
    obtain ⟨f, mem, accept⟩ := of_decide_eq_true taken
    have fsource := A.mem_sourceOptions.mp mem
    have fproposed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accept).1).1
    have same : f = (⟨x,i⟩ : A.Id) :=
      A.offered_at_same_source_eq fproposed (decide_eq_true sel) fsource
    exact Or.inl (same ▸ accept)

/-- A completed choice on any successfully narrowed table extends to
a completed compatible selection on the original table. -/
theorem extend_narrowed_selection (later : (A.narrowed J sample factor).Outcome)
    (compatible : (A.narrowed J sample factor).CompatibleSelection J later)
    {minSize : Nat} (Lpositive : 0 < minSize)
    (sizes : ∀ x, 0 < (A.row x).length → minSize ≤ (A.row x).length)
    (factorPositive : 0 < factor - 1 / (minSize : ℚ))
    (enough : ∀ x, A.sourceTaken J x sample.proposals = false →
      ⌊((A.row x).length : ℚ) * factor⌋₊ ≤ (A.twoTestIndices J sample x).length) :
    A.CompatibleSelection J (A.extendNarrowedChoice J sample factor later) := by
  let B := A.narrowed J sample factor
  let lift := A.narrowedEmbedding J sample factor
  constructor
  · intro x nonempty
    cases h : A.sourceTaken J x sample.proposals
    · have length := A.narrowed_size J sample factor enough x
      unfold roundQuota at length
      rw [if_neg (by simp [h])] at length
      have pos : 0 < (B.row x).length :=
        length.symm ▸ (trim_weight_upper Lpositive (sizes x nonempty) factorPositive).1
      obtain ⟨i, hi⟩ := compatible.complete x pos
      refine ⟨(lift ⟨x,i⟩).2, ?_⟩
      simp only [extendNarrowedChoice, h, Bool.false_eq_true, if_false, hi, lift]
      rfl
    · obtain ⟨e, member, accepted⟩ := of_decide_eq_true h
      have same : e.1 = x := A.mem_sourceOptions.mp member
      obtain ⟨y,i⟩ := e
      change y = x at same
      subst y
      have raw : sample.proposals.1 x = some i :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
      exact ⟨i, by simp [extendNarrowedChoice, h, raw]⟩
  · intro e f he hf comp
    rcases A.laterIndex_exists J sample factor later he with ae | ⟨a, la, rfl⟩
    · rcases A.laterIndex_exists J sample factor later hf with af | ⟨b, lb, rfl⟩
      · exact A.accepted_not_competitors ae af comp
      · exact A.accepted_not_competes_narrowed J sample factor ae b comp
    · rcases A.laterIndex_exists J sample factor later hf with af | ⟨b, lb, rfl⟩
      · exact A.accepted_not_competes_narrowed J sample factor af a (A.competes_symm J comp)
      · apply compatible.noncompeting la lb
        have hs (e : B.Id) : A.source (lift e) = B.source e :=
          A.trimEmbedding_source _ _ e
        have hh (e : B.Id) : A.head (lift e) = B.head e :=
          A.trimEmbedding_head _ _ e
        have hc (e : B.Id) : A.color (lift e) = B.color e :=
          A.trimEmbedding_color _ _ e
        change A.Competes J (lift a) (lift b) at comp
        unfold Competes at comp ⊢
        simpa only [hs, hh, hc] using comp

end

end WeakTotalColoring.OptionTable


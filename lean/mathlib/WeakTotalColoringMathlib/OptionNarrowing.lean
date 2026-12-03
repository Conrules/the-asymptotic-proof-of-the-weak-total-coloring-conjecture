import WeakTotalColoringMathlib.OptionRetention
import WeakTotalColoringMathlib.OptionTrimming

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- All draws of one narrowing round, including both survival coin fields. -/
structure NarrowingDraw where
  proposals : A.Outcome × (A.Id → Bool)
  headCoins : Fin n → Bool
  colorCoins : A.Id → Bool

variable (J : Graph (Fin n)) (sample : A.NarrowingDraw)

def headSurvives (y : Fin n) : Bool :=
  !(A.headTaken J y sample.proposals) && sample.headCoins y

def colorSurvives (e : A.Id) : Bool :=
  !(decide (∃ f ∈ A.colorNeighbors J (A.source e) (A.color e), A.accepted J f sample.proposals = true)) &&
    sample.colorCoins e

def survives (e : A.Id) : Bool :=
  (!(A.sourceTaken J (A.source e) sample.proposals) && A.headSurvives J sample (A.head e)) &&
    A.colorSurvives J sample e

/-- The head-load statistic omits the survival indicator common to all
options at that head. -/
def headNumerator (y : Fin n) : ℚ :=
  ∑ e ∈ (A.headOptions y).filter (fun e =>
    A.sourceTaken J (A.source e) sample.proposals = false ∧ A.colorSurvives J sample e = true), A.weight e

/-- The color-conflict statistic omits the second test for its upper bound. -/
def colorNumerator (x : Fin n) (c : Fin q) : ℚ :=
  ∑ e ∈ (A.colorNeighbors J x c).filter (fun e =>
    A.sourceTaken J (A.source e) sample.proposals = false ∧ A.headSurvives J sample (A.head e) = true), A.weight e

def twoTestIndices (x : Fin n) : List (Fin (A.row x).length) :=
  (List.finRange _).filter (fun i =>
    A.headSurvives J sample (A.head ⟨x,i⟩) && A.colorSurvives J sample ⟨x,i⟩)

private theorem survivingIndices_eq_twoTest {x : Fin n} (no : A.sourceTaken J x sample.proposals = false) :
    A.survivingIndices (A.survives J sample) x = A.twoTestIndices J sample x := by
  unfold survivingIndices twoTestIndices
  apply List.filter_congr
  intro i _
  unfold survives
  simp [no]

/-- The integer target list size of the narrowing round. -/
def roundQuota (factor : ℚ) (x : Fin n) : Nat :=
  if A.sourceTaken J x sample.proposals then 0 else ⌊((A.row x).length : ℚ) * factor⌋₊

theorem quota_le_survivors (factor : ℚ)
    (enough : ∀ x, A.sourceTaken J x sample.proposals = false →
      ⌊((A.row x).length : ℚ) * factor⌋₊ ≤ (A.twoTestIndices J sample x).length) (x : Fin n) :
    A.roundQuota J sample factor x ≤ (A.survivingIndices (A.survives J sample) x).length := by
  unfold roundQuota
  cases chosen : A.sourceTaken J x sample.proposals
  · rw [if_neg (by simp), A.survivingIndices_eq_twoTest J sample chosen]
    exact enough x chosen
  · simp

theorem quota_formula {factor : ℚ} {x : Fin n} (positive : 0 < A.roundQuota J sample factor x) :
    A.roundQuota J sample factor x = ⌊((A.row x).length : ℚ) * factor⌋₊ := by
  unfold roundQuota at *
  cases h : A.sourceTaken J x sample.proposals <;> simp [h] at positive ⊢

def narrowed (factor : ℚ) : OptionTable old :=
  A.trim (A.survives J sample) (A.roundQuota J sample factor)

/-- A narrowed row has exactly the prescribed new length. -/
theorem narrowed_size (factor : ℚ)
    (enough : ∀ x, A.sourceTaken J x sample.proposals = false →
      ⌊((A.row x).length : ℚ) * factor⌋₊ ≤ (A.twoTestIndices J sample x).length) (x : Fin n) :
    ((A.narrowed J sample factor).row x).length = A.roundQuota J sample factor x :=
  A.trim_size _ _ x (A.quota_le_survivors J sample factor enough x)

private theorem weight_nonneg (e : A.Id) : 0 ≤ A.weight e := by unfold weight; positivity

variable {factor : ℚ} {minSize : Nat}
variable (minPositive : 0 < minSize)
variable (priorSize : ∀ x, 0 < A.roundQuota J sample factor x → minSize ≤ (A.row x).length)
variable (enough : ∀ x, A.sourceTaken J x sample.proposals = false →
      ⌊((A.row x).length : ℚ) * factor⌋₊ ≤ (A.twoTestIndices J sample x).length)
variable (positive : 0 < factor - 1 / (minSize : ℚ))

include minPositive priorSize enough positive in
theorem narrowed_headLoad_le (y : Fin n) :
    (A.narrowed J sample factor).headLoad y ≤ A.headNumerator J sample y / (factor - 1 / (minSize : ℚ)) := by
  have bound := A.trim_headLoad_upper (A.survives J sample) (A.roundQuota J sample factor)
    minPositive priorSize (A.quota_le_survivors J sample factor enough)
    (fun _ => A.quota_formula J sample) positive y
  apply bound.trans
  apply div_le_div_of_nonneg_right _ positive.le
  unfold headNumerator
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun e _ _ => A.weight_nonneg e
  intro e mem
  obtain ⟨head, ok⟩ := Finset.mem_filter.mp mem
  have flags := Bool.and_eq_true_iff.mp ok
  have noHead := Bool.and_eq_true_iff.mp flags.1
  exact Finset.mem_filter.mpr ⟨head, by simpa only [Bool.not_eq_true'] using noHead.1, flags.2⟩

include minPositive priorSize enough positive in
theorem narrowed_colorLoad_le (x : Fin n) (c : Fin q) :
    (A.narrowed J sample factor).conflictLoad J x c ≤
      A.colorNumerator J sample x c / (factor - 1 / (minSize : ℚ)) := by
  have bound := A.trim_conflictLoad_upper (A.survives J sample) (A.roundQuota J sample factor)
    minPositive priorSize (A.quota_le_survivors J sample factor enough)
    (fun _ => A.quota_formula J sample) positive J x c
  apply bound.trans
  apply div_le_div_of_nonneg_right _ positive.le
  unfold colorNumerator
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun e _ _ => A.weight_nonneg e
  intro e mem
  obtain ⟨comp, ok⟩ := Finset.mem_filter.mp mem
  have first := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  exact Finset.mem_filter.mpr ⟨comp, by simpa only [Bool.not_eq_true'] using first.1, first.2⟩

/-- If the head is rejected, every incoming option is removed. This
permits bounding the head numerator only on retained heads. -/
theorem narrowed_rejected_head_zero (y : Fin n) (rejected : A.headSurvives J sample y = false) :
    (A.narrowed J sample factor).headLoad y = 0 := by
  let B := A.narrowed J sample factor
  have no (e : B.Id) : e ∉ B.headOptions y := by
    intro mem
    have h := B.mem_headOptions.mp mem
    have lift := A.trimEmbedding_head (A.survives J sample) (A.roundQuota J sample factor) e
    let oldOption := A.trimEmbedding (A.survives J sample) (A.roundQuota J sample factor) e
    have through : A.survives J sample oldOption = true :=
      A.liftTrim_survives (A.survives J sample) (A.roundQuota J sample factor) e
    have oldHead : A.head oldOption = y := lift.trans h
    have kept := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp through).1).2
    rw [oldHead, rejected] at kept
    contradiction
  have empty : B.headOptions y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr no
  unfold headLoad
  change (∑ e ∈ B.headOptions y, B.weight e) = 0
  rw [empty, Finset.sum_empty]

end

end WeakTotalColoring.OptionTable


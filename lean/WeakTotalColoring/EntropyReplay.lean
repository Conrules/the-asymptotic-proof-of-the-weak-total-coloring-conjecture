import WeakTotalColoring.EntropyCompression

namespace WeakTotalColoring.EntropyReplay

universe u v w z

/-- An assigned value and the marks which identify it at the moment it was chosen. -/
structure Entry (Value : Type v) (Mark : Type w) where
  value : Value
  identifiedBy : Mark → Prop

abbrev Assignment (Variable : Type u) (Value : Type v) (Mark : Type w) :=
  Variable → Option (Entry Value Mark)

/-- For a fixed partial assignment, both a chosen value and any of its admissible marks
    determine the input index in the ordered family of choices. -/
structure ReplayRule (Variable : Type u) (Value : Type v) (Mark : Type w) (Symbol : Type z) where
  next : Assignment Variable Value Mark → Variable
  entry : Assignment Variable Value Mark → Variable → Symbol → Entry Value Mark
  value_identifies : ∀ state var a b, (entry state var a).value = (entry state var b).value → a = b
  mark_identifies : ∀ state var a b mark,
    (entry state var a).identifiedBy mark → (entry state var b).identifiedBy mark → a = b

abbrev Erasures (Variable : Type u) (Mark : Type w) := List (Variable × Mark)

variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Symbol : Type z}
variable [DecidableEq Variable]

def eventMark (var : Variable) : Erasures Variable Mark → Option Mark
  | [] => none
  | (other, mark) :: tail => if var = other then some mark else eventMark var tail

private def firstMark (var : Variable) : List (Erasures Variable Mark) → Option Mark
  | [] => none
  | event :: tail => (eventMark var event).orElse fun _ => firstMark var tail

private def put (state : Assignment Variable Value Mark) (var : Variable) (entry : Entry Value Mark) :
    Assignment Variable Value Mark := fun v => if v = var then some entry else state v

def clear (state : Assignment Variable Value Mark) (event : Erasures Variable Mark) :
    Assignment Variable Value Mark := fun v => if (eventMark v event).isSome then none else state v

def LawfulErasures (state : Assignment Variable Value Mark) (event : Erasures Variable Mark) : Prop :=
  ∀ v mark, eventMark v event = some mark →
    ∃ entry, state v = some entry ∧ entry.identifiedBy mark

def written (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol) : Assignment Variable Value Mark :=
  put state (rule.next state) (rule.entry state (rule.next state) input)

theorem written_at_next (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol) :
    written rule state input (rule.next state) = some (rule.entry state (rule.next state) input) := by
  simp [written, put]

theorem written_at_other (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol)
    {v : Variable} (different : v ≠ rule.next state) :
    written rule state input v = state v := by
  simp [written, put, different]

/-- A valid execution assigns the next free variable and then records marks of erased
    assignments. The legality check ties each erased mark to its live assignment. -/
inductive LoggedRun (rule : ReplayRule Variable Value Mark Symbol) :
    Assignment Variable Value Mark → List Symbol → List (Erasures Variable Mark) →
      Assignment Variable Value Mark → Prop where
  | done (state : Assignment Variable Value Mark) : LoggedRun rule state [] [] state
  | step {state final : Assignment Variable Value Mark} {inputs : List Symbol}
      {events : List (Erasures Variable Mark)} (input : Symbol) (event : Erasures Variable Mark)
      (fresh : state (rule.next state) = none)
      (legal : LawfulErasures (written rule state input) event)
      (tail : LoggedRun rule (clear (written rule state input) event) inputs events final) :
      LoggedRun rule state (input :: inputs) (event :: events) final

private def Observed (v : Variable) (entry : Entry Value Mark) (events : List (Erasures Variable Mark))
    (final : Assignment Variable Value Mark) : Prop :=
  match firstMark v events with
  | none => final v = some entry
  | some mark => entry.identifiedBy mark

private theorem observed_after_event {state final : Assignment Variable Value Mark}
    {event : Erasures Variable Mark} {events : List (Erasures Variable Mark)} {v : Variable}
    {entry : Entry Value Mark} (there : state v = some entry) (legal : LawfulErasures state event)
    (later : clear state event v = some entry → Observed v entry events final) :
    Observed v entry (event :: events) final := by
  cases hmark : eventMark v event with
  | none =>
    have hstate : clear state event v = some entry := by simp [clear, hmark, there]
    exact (show _ from by simpa only [Observed, firstMark, hmark, Option.orElse_none] using later hstate)
  | some mark =>
    obtain ⟨e, he, hident⟩ := legal v mark hmark
    have heq := Option.some.inj (he.symm.trans there)
    subst e
    simpa only [Observed, firstMark, hmark, Option.orElse_some] using hident

private theorem observed_existing {rule : ReplayRule Variable Value Mark Symbol}
    {state final : Assignment Variable Value Mark} {inputs : List Symbol}
    {events : List (Erasures Variable Mark)} (run : LoggedRun rule state inputs events final)
    (v : Variable) (entry : Entry Value Mark) (there : state v = some entry) :
    Observed v entry events final := by
  induction run with
  | done => exact there
  | @step state final _ _ input event fresh legal _ ih =>
    have hne : v ≠ rule.next state := by
      intro heq
      rw [heq, fresh] at there
      contradiction
    have hwrite : written rule state input v = some entry := by simp [written, put, hne, there]
    exact observed_after_event hwrite legal ih

private theorem observed_new {rule : ReplayRule Variable Value Mark Symbol}
    {state final : Assignment Variable Value Mark} {inputs : List Symbol}
    {events : List (Erasures Variable Mark)} (input : Symbol) (event : Erasures Variable Mark)
    (legal : LawfulErasures (written rule state input) event)
    (tail : LoggedRun rule (clear (written rule state input) event) inputs events final) :
    Observed (rule.next state) (rule.entry state (rule.next state) input) (event :: events) final := by
  have hwrite : written rule state input (rule.next state) =
      some (rule.entry state (rule.next state) input) := by simp [written, put]
  exact observed_after_event hwrite legal (observed_existing tail _ _)

/-- Replaying the erasures recovers the inputs from the logs and the surviving values.
    At each step a value's first future erasure gives its mark, or its surviving value
    determines the input when that assignment is never erased. -/
theorem inputs_eq_of_same_logs_and_final_values {rule : ReplayRule Variable Value Mark Symbol}
    {initial final₁ final₂ : Assignment Variable Value Mark} {inputs₁ inputs₂ : List Symbol}
    {events : List (Erasures Variable Mark)} (run₁ : LoggedRun rule initial inputs₁ events final₁)
    (run₂ : LoggedRun rule initial inputs₂ events final₂)
    (finalValues : ∀ v, (final₁ v).map Entry.value = (final₂ v).map Entry.value) : inputs₁ = inputs₂ := by
  induction run₁ generalizing inputs₂ final₂ with
  | done state =>
    cases run₂
    rfl
  | @step state final₁ inputs₁ events a event _ legal₁ tail₁ ih =>
    cases run₂ with
    | @step _ _ inputs₂ _ b _ _ legal₂ tail₂ =>
      have obs₁ := observed_new a event legal₁ tail₁
      have obs₂ := observed_new b event legal₂ tail₂
      have hinput : a = b := by
        cases hmark : firstMark (rule.next state) (event :: events) with
        | none =>
          have hfinal₁ : final₁ (rule.next state) = some (rule.entry state (rule.next state) a) := by
            simpa only [Observed, hmark] using obs₁
          have hfinal₂ : final₂ (rule.next state) = some (rule.entry state (rule.next state) b) := by
            simpa only [Observed, hmark] using obs₂
          have hval := finalValues (rule.next state)
          rw [hfinal₁, hfinal₂] at hval
          exact rule.value_identifies _ _ _ _ (Option.some.inj hval)
        | some mark =>
          apply rule.mark_identifies _ _ _ _ mark
          · simpa only [Observed, hmark] using obs₁
          · simpa only [Observed, hmark] using obs₂
      subst b
      simp only [List.cons.injEq, true_and]
      exact ih tail₂ finalValues

/-- A failing run together with finite records for its erasure events and its surviving values. -/
structure EncodedRun {Q R F t : Nat} (rule : ReplayRule Variable Value Mark (Fin Q))
    (initial : Assignment Variable Value Mark) (input : EntropyCompression.Input Q t)
    (decodeEvents : EntropyCompression.NumberedLog t R → List (Erasures Variable Mark))
    (decodeValues : Fin F → Variable → Option Value) where
  log : EntropyCompression.NumberedLog t R
  finalCode : Fin F
  final : Assignment Variable Value Mark
  trace : LoggedRun rule initial input.val (decodeEvents log) final
  correctFinal : ∀ v, (final v).map Entry.value = decodeValues finalCode v

/-- A deterministic assignment procedure succeeds on some input when each failing run
    has the numbered-erasure records and final-state code of the compression argument. -/
theorem exists_success_of_numbered_replay {Q R F : Nat} (hR : 0 < R) (choices : 4 * R < Q)
    (rule : ReplayRule Variable Value Mark (Fin Q)) (initial : Assignment Variable Value Mark)
    (decodeEvents : ∀ t, EntropyCompression.NumberedLog t R → List (Erasures Variable Mark))
    (decodeValues : Fin F → Variable → Option Value)
    (failed : (t : Nat) → EntropyCompression.Input Q t → Prop)
    (encoding : ∀ t input, failed t input → EncodedRun rule initial input (decodeEvents t) decodeValues) :
    ∃ t, ∃ input : EntropyCompression.Input Q t, ¬failed t input := by
  let record (t : Nat) (input : EntropyCompression.Input Q t) (h : failed t input) :=
    let f := encoding t input h
    (f.log, f.finalCode)
  apply EntropyCompression.exists_success_of_numbered_logs hR choices failed record
  intro t a b ha hb heq
  let fa := encoding t a ha
  let fb := encoding t b hb
  have events : decodeEvents t fa.log = decodeEvents t fb.log := congrArg (decodeEvents t ∘ Prod.fst) heq
  have final : fa.finalCode = fb.finalCode := congrArg Prod.snd heq
  have htrace : LoggedRun rule initial b.val (decodeEvents t fa.log) fb.final := events.symm ▸ fb.trace
  have values (v : Variable) : (fa.final v).map Entry.value = (fb.final v).map Entry.value := by
    rw [fa.correctFinal v, fb.correctFinal v, final]
  exact Subtype.ext (inputs_eq_of_same_logs_and_final_values fa.trace htrace values)

end WeakTotalColoring.EntropyReplay

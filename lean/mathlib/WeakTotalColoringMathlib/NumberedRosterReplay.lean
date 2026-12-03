import WeakTotalColoringMathlib.EntropyRosters
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

namespace WeakTotalColoring.EntropyReplay

open EntropyCompression

universe u v w
variable {Variable : Type u} {Value : Type v} {Mark : Type w}
variable [DecidableEq Variable] [Fintype Variable]

/-- Decode each record relative to the next variable. The roster, so
also the next variable, is determined by earlier records alone. -/
def decodeUsingRoster {R : Nat} (choose : Finset Variable → Variable)
    (read : Variable → StepRecord R → Erasures Variable Mark) :
    Finset Variable → List (StepRecord R) → List (Erasures Variable Mark)
  | _, [] => []
  | assigned, record::rest =>
    let v := choose assigned
    let event := read v record
    event :: decodeUsingRoster choose read (insert v assigned \ erasedRoster event) rest

private theorem realizable_roster_run {Q R : Nat} (rule : ReplayRule Variable Value Mark (Fin Q))
    (choose : Finset Variable → Variable) (read : Variable → StepRecord R → Erasures Variable Mark)
    (feasible : Assignment Variable Value Mark → Prop)
    (next_eq : ∀ s, feasible s → rule.next s = choose (roster s))
    (step : ∀ s, feasible s → ∀ input : Fin Q,
      s (rule.next s) = none ∧ ∃ record : StepRecord R,
        let event := read (rule.next s) record
        LawfulErasures (written rule s input) event ∧ (event.map Prod.fst).Nodup ∧
        record.size = event.length ∧ feasible (clear (written rule s input) event)) :
    ∀ inputs : List (Fin Q), ∀ initial, feasible initial →
      ∃ (final : Assignment Variable Value Mark) (records : List (StepRecord R)),
        let events := decodeUsingRoster choose read (roster initial) records
        LoggedRun rule initial inputs events final ∧
        records.length = inputs.length ∧ (records.map StepRecord.size).sum = (events.map List.length).sum ∧
        (∀ e ∈ events, (e.map Prod.fst).Nodup) ∧ feasible final := by
  intro inputs
  induction inputs with
  | nil =>
    intro initial holds
    refine ⟨initial, [], LoggedRun.done initial, rfl, rfl, ?_, holds⟩
    intro e listed
    cases listed
  | cons value rest ih =>
    intro initial holds
    obtain ⟨fresh, record, lawful, distinct, size, preserve⟩ := step initial holds value
    let v := rule.next initial
    let event := read v record
    let middle := clear (written rule initial value) event
    obtain ⟨final, records, trace, length, count, nodup, last⟩ := ih middle preserve
    have assigned : roster middle = insert v (roster initial) \ erasedRoster event := by
      unfold middle
      rw [clear_roster, written_roster]
    refine ⟨final, record::records, ?_⟩
    change LoggedRun rule initial (value::rest) (decodeUsingRoster choose read (roster initial) (record::records))
      final ∧ _
    simp only [decodeUsingRoster, ← next_eq initial holds]
    change LoggedRun rule initial (value::rest)
      (event::decodeUsingRoster choose read (insert v (roster initial) \ erasedRoster event) records) final ∧ _
    rw [← assigned]
    refine ⟨LoggedRun.step value event fresh lawful trace, ?_, ?_, ?_, last⟩
    · simp [length]
    · simp only [List.map_cons, List.sum_cons, size, count]
    · intro e listed
      rcases List.mem_cons.mp listed with first | later
      · exact first.symm ▸ distinct
      · exact nodup e later

/-- A finite assignment procedure cannot keep making erasable steps
under these record budgets without reaching a complete feasible state. -/
theorem exists_complete_of_local_records [Fintype Value] {Q R : Nat}
    (R0 : 0 < R) (number : 4*R < Q)
    (rule : ReplayRule Variable Value Mark (Fin Q))
    (choose : Finset Variable → Variable) (read : Variable → StepRecord R → Erasures Variable Mark)
    (feasible : Assignment Variable Value Mark → Prop)
    (empty : feasible fun _ => none)
    (next_eq : ∀ s, feasible s → rule.next s = choose (roster s))
    (step : ∀ s, feasible s → roster s ≠ Finset.univ → ∀ input : Fin Q,
      s (rule.next s) = none ∧ ∃ record : StepRecord R,
        let event := read (rule.next s) record
        LawfulErasures (written rule s input) event ∧ (event.map Prod.fst).Nodup ∧
        record.size = event.length ∧ feasible (clear (written rule s input) event)) :
    ∃ s, feasible s ∧ roster s = Finset.univ := by
  classical
  by_contra no
  let initial : Assignment Variable Value Mark := fun _ => none
  have contract (s : Assignment Variable Value Mark) (h : feasible s) := step s h (fun full => no ⟨s,h,full⟩)
  let F := Fintype.card (Variable → Option Value)
  let values := Fintype.equivFin (Variable → Option Value)
  let decodeEvents := fun t (log : NumberedLog t R) => decodeUsingRoster choose read (roster initial) log.records
  let failed := fun (t : Nat) (_ : Input Q t) => True
  have encoding (t : Nat) (inputs : Input Q t) :
      Nonempty (EncodedRun rule initial inputs (decodeEvents t) values.symm) := by
    obtain ⟨final, records, trace, length, count, nodup, _⟩ := realizable_roster_run rule choose read feasible
      next_eq contract inputs.val initial empty
    have cost := logged_run_roster_tally trace nodup
    have first : roster initial = ∅ := by ext v; simp [roster, initial]
    rw [← count, first, Finset.card_empty, Nat.zero_add, inputs.property] at cost
    let log : NumberedLog t R := ⟨records, length.trans inputs.property, by omega⟩
    let finalValues : Variable → Option Value := fun v => (final v).map Entry.value
    exact ⟨⟨log, values finalValues, final, trace,
      fun v => (congrFun (values.symm_apply_apply finalValues) v).symm⟩⟩
  obtain ⟨_, _, contradiction⟩ := exists_success_of_numbered_replay (F := F) R0 number
    rule initial decodeEvents values.symm failed (fun t inputs _ => Classical.choice (encoding t inputs))
  exact contradiction trivial

end WeakTotalColoring.EntropyReplay

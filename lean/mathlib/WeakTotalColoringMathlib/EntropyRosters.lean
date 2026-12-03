import WeakTotalColoring.EntropyReplay
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace WeakTotalColoring.EntropyReplay

universe u v w z
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Symbol : Type z}
variable [DecidableEq Variable] [Fintype Variable]

def roster (state : Assignment Variable Value Mark) : Finset Variable :=
  Finset.univ.filter (fun v => (state v).isSome = true)

def erasedRoster (event : Erasures Variable Mark) : Finset Variable :=
  (event.map Prod.fst).toFinset

omit [DecidableEq Variable] in
theorem mem_roster (state : Assignment Variable Value Mark) (v : Variable) :
    v ∈ roster state ↔ (state v).isSome = true := by simp [roster]

omit [Fintype Variable] in
theorem eventMark_present_iff (v : Variable) (event : Erasures Variable Mark) :
    (eventMark v event).isSome = true ↔ v ∈ erasedRoster event := by
  induction event with
  | nil => simp [eventMark, erasedRoster]
  | cons step events ih =>
    obtain ⟨u, mark⟩ := step
    by_cases eq : v = u
    · subst u
      simp [eventMark, erasedRoster]
    · simp only [eventMark, if_neg eq]
      rw [ih]
      simp [erasedRoster, eq]

theorem written_roster (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol) :
    roster (written rule state input) = insert (rule.next state) (roster state) := by
  ext v
  rw [mem_roster, Finset.mem_insert]
  by_cases next : v = rule.next state
  · subst v
    simp [written_at_next]
  · rw [written_at_other rule state input next, mem_roster]
    simp [next]

theorem clear_roster (state : Assignment Variable Value Mark) (event : Erasures Variable Mark) :
    roster (clear state event) = roster state \ erasedRoster event := by
  ext v
  rw [mem_roster, Finset.mem_sdiff, mem_roster, ← eventMark_present_iff]
  unfold clear
  split <;> simp_all

theorem lawful_roster_subset {state : Assignment Variable Value Mark} {event : Erasures Variable Mark}
    (lawful : LawfulErasures state event) : erasedRoster event ⊆ roster state := by
  intro v listed
  have marked := (eventMark_present_iff v event).mpr listed
  cases h : eventMark v event with
  | none => simp [h] at marked
  | some mark =>
    obtain ⟨entry, there, _⟩ := lawful v mark h
    exact (mem_roster state v).mpr (by simp [there])

/-- A round adds one live assignment and erases each listed variable once. -/
theorem step_roster_tally (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol) (event : Erasures Variable Mark)
    (fresh : state (rule.next state) = none)
    (lawful : LawfulErasures (written rule state input) event) (distinct : (event.map Prod.fst).Nodup) :
    (roster (clear (written rule state input) event)).card + event.length = (roster state).card+1 := by
  have subset := lawful_roster_subset lawful
  have erased : (erasedRoster event).card = event.length := by
    rw [erasedRoster, List.toFinset_card_of_nodup distinct, List.length_map]
  have countLe := Finset.card_le_card subset
  rw [clear_roster, Finset.card_sdiff_of_subset subset, ← erased]
  rw [Nat.sub_add_cancel countLe, written_roster, Finset.card_insert_of_notMem]
  simp [mem_roster, fresh]

theorem logged_run_roster_tally {rule : ReplayRule Variable Value Mark Symbol}
    {initial final : Assignment Variable Value Mark} {input : List Symbol}
    {logs : List (Erasures Variable Mark)}
    (run : LoggedRun rule initial input logs final)
    (distinct : ∀ event ∈ logs, (event.map Prod.fst).Nodup) :
    (roster final).card + (logs.map List.length).sum = (roster initial).card + input.length := by
  induction run with
  | done => simp
  | @step state final input events symbol event fresh lawful tail ih =>
    have one := step_roster_tally rule state symbol event fresh lawful (distinct event List.mem_cons_self)
    have rest := ih (fun e he => distinct e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end WeakTotalColoring.EntropyReplay

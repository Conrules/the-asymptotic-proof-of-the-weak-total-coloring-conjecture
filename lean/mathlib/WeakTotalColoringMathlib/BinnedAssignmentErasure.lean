import WeakTotalColoringMathlib.BinnedAssignmentCounts

namespace WeakTotalColoring.EntropyReplay

universe u v w x y z
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Test : Type x} {Bin : Type y} {Symbol : Type z}
variable [DecidableEq Variable] [Fintype Variable]

noncomputable section
open scoped Classical

variable (contributes : Test → Variable → Entry Value Mark → Option Mark) (bin : Test → Mark → Bin)

omit [DecidableEq Variable] in
private theorem contributor_record {state : Assignment Variable Value Mark} {test : Test} {bucket : Bin}
    {v : Variable} (included : v ∈ contributors contributes bin state test bucket) :
    ∃ mark, ∃ entry, state v=some entry ∧ contributes test v entry=some mark ∧ bin test mark=bucket := by
  obtain ⟨entry,mark,there,chosen,binned⟩ := (mem_contributors contributes bin state test bucket v).mp included
  exact ⟨mark,entry,there,chosen,binned⟩

/-- Record one identifying mark for every variable in an overflowing
bin. The list order is the canonical order of the contributor set. -/
def eraseBin (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin) : Erasures Variable Mark :=
  (contributors contributes bin state test bucket).toList.attach.map fun v =>
    (v.val, (contributor_record contributes bin (Finset.mem_toList.mp v.property)).choose)

omit [DecidableEq Variable] in
theorem eraseBin_variables (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin) :
    (eraseBin contributes bin state test bucket).map Prod.fst = (contributors contributes bin state test bucket).toList := by
  simp [eraseBin, List.map_map, Function.comp_def]

omit [DecidableEq Variable] in
theorem eraseBin_length (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin) :
    (eraseBin contributes bin state test bucket).length = (contributors contributes bin state test bucket).card := by
  rw [← Finset.length_toList, ← eraseBin_variables, List.length_map]

theorem eraseBin_erasedRoster (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin) :
    erasedRoster (eraseBin contributes bin state test bucket) = contributors contributes bin state test bucket := by
  simp [erasedRoster, eraseBin_variables]

omit [Fintype Variable] in
theorem eventMark_some_mem {v : Variable} {event : Erasures Variable Mark} {m : Mark}
    (occurs : eventMark v event = some m) : (v,m) ∈ event := by
  induction event with
  | nil => simp [eventMark] at occurs
  | cons e rest ih =>
    obtain ⟨x,mark⟩ := e
    by_cases same : v=x
    · subst x
      have exactMark : mark=m := by simpa [eventMark] using occurs
      simp [exactMark]
    · simp only [eventMark, if_neg same] at occurs
      exact List.mem_cons_of_mem _ (ih occurs)

omit [DecidableEq Variable] in
theorem eraseBin_member {state : Assignment Variable Value Mark} {test : Test} {bucket : Bin}
    {v : Variable} {m : Mark} (listed : (v,m) ∈ eraseBin contributes bin state test bucket) :
    ∃ entry, state v = some entry ∧ contributes test v entry = some m ∧ bin test m = bucket := by
  unfold eraseBin at listed
  obtain ⟨item, _, eq⟩ := List.mem_map.mp listed
  have chosen := (contributor_record contributes bin (Finset.mem_toList.mp item.property)).choose_spec
  obtain ⟨entry, written, atMark, inBucket⟩ := chosen
  have first : item.val=v := congrArg Prod.fst eq
  have second : (contributor_record contributes bin (Finset.mem_toList.mp item.property)).choose = m :=
    congrArg Prod.snd eq
  exact ⟨entry, first ▸ written, first ▸ atMark.trans (congrArg some second), second ▸ inBucket⟩

theorem eraseBin_lawful (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin)
    (identified : ∀ t v entry mark, contributes t v entry = some mark → entry.identifiedBy mark) :
    LawfulErasures state (eraseBin contributes bin state test bucket) := by
  intro v m h
  obtain ⟨entry, written, atMark, _⟩ := eraseBin_member contributes bin (eventMark_some_mem h)
  exact ⟨entry, written, identified test v entry m atMark⟩

theorem clear_written_bin_restricts (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol)
    (test : Test) (bucket : Bin)
    (hit : rule.next state ∈ contributors contributes bin (written rule state input) test bucket) :
    ∀ v entry, clear (written rule state input) (eraseBin contributes bin (written rule state input) test bucket) v =
      some entry → state v=some entry := by
  intro v entry survives
  let event := eraseBin contributes bin (written rule state input) test bucket
  change clear (written rule state input) event v=some entry at survives
  have atNew : (eventMark (rule.next state) event).isSome = true := by
    apply (eventMark_present_iff _ _).mpr
    rw [eraseBin_erasedRoster]
    exact hit
  have other : v ≠ rule.next state := by
    intro same
    subst v
    simp [clear, atNew] at survives
  unfold clear at survives
  split at survives
  · cases survives
  · rwa [written_at_other rule state input other] at survives

end
end WeakTotalColoring.EntropyReplay

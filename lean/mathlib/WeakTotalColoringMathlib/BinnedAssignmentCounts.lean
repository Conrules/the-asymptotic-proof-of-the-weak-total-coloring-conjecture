import WeakTotalColoringMathlib.NumberedRosterReplay

namespace WeakTotalColoring.EntropyReplay

universe u v w x y z
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Test : Type x} {Bin : Type y} {Symbol : Type z}
variable [DecidableEq Variable] [Fintype Variable]

noncomputable section
open scoped Classical

variable (contributes : Test → Variable → Entry Value Mark → Option Mark) (bin : Test → Mark → Bin)

def contributors (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin) : Finset Variable :=
  Finset.univ.filter (fun v =>
    ∃ entry mark, state v = some entry ∧ contributes test v entry = some mark ∧ bin test mark = bucket)

omit [DecidableEq Variable] in
theorem mem_contributors (state : Assignment Variable Value Mark) (test : Test) (bucket : Bin) (v : Variable) :
    v ∈ contributors contributes bin state test bucket ↔
      ∃ entry mark, state v=some entry ∧ contributes test v entry=some mark ∧ bin test mark=bucket := by
  simp [contributors]

omit [DecidableEq Variable] in
/-- Deletion can only lower the count in each test bin. -/
theorem contributors_mono {smaller larger : Assignment Variable Value Mark}
    (restrict : ∀ v entry, smaller v=some entry → larger v=some entry) (test : Test) (bucket : Bin) :
    contributors contributes bin smaller test bucket ⊆ contributors contributes bin larger test bucket := by
  intro v selected
  obtain ⟨entry, mark, there, contributes', hasBin⟩ :=
    (mem_contributors contributes bin smaller test bucket v).mp selected
  exact (mem_contributors contributes bin larger test bucket v).mpr
    ⟨entry,mark,restrict v entry there,contributes',hasBin⟩

theorem contributors_written_other (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol) (test : Test) (bucket : Bin)
    {v : Variable} (other : v ≠ rule.next state) :
    v ∈ contributors contributes bin (written rule state input) test bucket ↔
      v ∈ contributors contributes bin state test bucket := by
  rw [mem_contributors, mem_contributors, written_at_other rule state input other]

/-- If one assignment makes a bin exceed its cap, the new variable is
in that bin and the bin has exactly one contributor above the cap. -/
theorem overflowing_bin_after_write (rule : ReplayRule Variable Value Mark Symbol)
    (state : Assignment Variable Value Mark) (input : Symbol) (test : Test) (bucket : Bin) (cap : Nat)
    (wasWithin : (contributors contributes bin state test bucket).card ≤ cap)
    (overflow : cap < (contributors contributes bin (written rule state input) test bucket).card) :
    rule.next state ∈ contributors contributes bin (written rule state input) test bucket ∧
      (contributors contributes bin (written rule state input) test bucket).card = cap+1 := by
  let prior := contributors contributes bin state test bucket
  let after := contributors contributes bin (written rule state input) test bucket
  have extra : rule.next state ∈ after := by
    by_contra absent
    have sub : after ⊆ prior := by
      intro v there
      have notNew : v ≠ rule.next state := fun same => absent (same ▸ there)
      exact (contributors_written_other contributes bin rule state input test bucket notNew).mp there
    exact (not_lt_of_ge ((Finset.card_le_card sub).trans wasWithin)) overflow
  have sub : after ⊆ insert (rule.next state) prior := by
    intro v there
    by_cases new : v=rule.next state
    · exact Finset.mem_insert.mpr (.inl new)
    · exact Finset.mem_insert.mpr (.inr
        ((contributors_written_other contributes bin rule state input test bucket new).mp there))
  have size := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  change prior.card ≤ cap at wasWithin
  change cap < after.card at overflow
  exact ⟨extra, by
    change after.card = cap+1
    omega⟩

end
end WeakTotalColoring.EntropyReplay

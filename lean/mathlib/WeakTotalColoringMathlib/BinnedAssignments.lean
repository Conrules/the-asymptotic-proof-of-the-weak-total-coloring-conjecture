import WeakTotalColoringMathlib.BinnedAssignmentErasure

namespace WeakTotalColoring.EntropyReplay

open EntropyCompression

universe u v w x y
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Test : Type x} {Bin : Type y}
variable [DecidableEq Variable] [Fintype Variable] [Fintype Value]

noncomputable section
open scoped Classical

/-- The contribution caps are enforced separately in each test bin.
The only record bound is local to the variable just assigned. -/
theorem exists_complete_of_binned_records {Q R : Nat}
    (positive : 0 < R) (budget : 4*R < Q)
    (rule : ReplayRule Variable Value Mark (Fin Q))
    (choose : Finset Variable → Variable)
    (read : Variable → StepRecord R → Erasures Variable Mark)
    (contributes : Test → Variable → Entry Value Mark → Option Mark) (bin : Test → Mark → Bin)
    (caps : Test → Bin → Nat) (semantic : Assignment Variable Value Mark → Prop)
    (empty : semantic fun _ => none)
    (restricts : ∀ {less more}, semantic more →
      (∀ v entry, less v=some entry → more v=some entry) → semantic less)
    (identified : ∀ t v e m, contributes t v e = some m → e.identifiedBy m)
    (next_eq : ∀ s, rule.next s = choose (roster s))
    (canWrite : ∀ s, semantic s → roster s ≠ Finset.univ →
      (∀ t b, (contributors contributes bin s t b).card ≤ caps t b) → ∀ i : Fin Q,
      s (rule.next s) = none ∧ semantic (written rule s i))
    (read_zero : ∀ v, read v ⟨0, ⟨0, by simp⟩⟩ = [])
    (read_full : ∀ s t b v, v ∈ contributors contributes bin s t b →
      (contributors contributes bin s t b).card = caps t b+1 →
      ∃ code : Fin (R^(caps t b+1)), read v ⟨caps t b+1,code⟩ = eraseBin contributes bin s t b) :
    ∃ s, roster s = Finset.univ ∧ semantic s ∧ ∀ t b, (contributors contributes bin s t b).card ≤ caps t b := by
  let bounds := fun s => ∀ t b, (contributors contributes bin s t b).card ≤ caps t b
  let feasible := fun s => semantic s ∧ bounds s
  have start : feasible fun _ => none := by
    refine ⟨empty, ?_⟩
    intro t b
    simp [contributors]
  have step (s : Assignment Variable Value Mark) (ok : feasible s) (notFull : roster s ≠ Finset.univ) (i : Fin Q) :
      s (rule.next s) = none ∧ ∃ record : StepRecord R,
        let event := read (rule.next s) record
        LawfulErasures (written rule s i) event ∧ (event.map Prod.fst).Nodup ∧
        record.size = event.length ∧ feasible (clear (written rule s i) event) := by
    obtain ⟨fresh, consistent⟩ := canWrite s ok.1 notFull ok.2 i
    refine ⟨fresh,?_⟩
    by_cases staysWithin : bounds (written rule s i)
    · refine ⟨⟨0,⟨0,by simp⟩⟩, ?_⟩
      dsimp only
      rw [read_zero]
      have clean : clear (written rule s i) [] = written rule s i := by funext v; rfl
      exact ⟨(fun _ _ h => by cases h), List.nodup_nil, rfl, clean.symm ▸ ⟨consistent,staysWithin⟩⟩
    · have h : ¬ ∀ t b, (contributors contributes bin (written rule s i) t b).card ≤ caps t b := staysWithin
      obtain ⟨t, no⟩ := not_forall.mp h
      obtain ⟨b, beyond⟩ := not_forall.mp no
      obtain ⟨included, size⟩ := overflowing_bin_after_write contributes bin rule s i t b (caps t b)
        (ok.2 t b) (lt_of_not_ge beyond)
      obtain ⟨code, readEq⟩ := read_full (written rule s i) t b (rule.next s) included size
      refine ⟨⟨caps t b+1,code⟩,?_⟩
      dsimp only
      rw [readEq, eraseBin_variables, eraseBin_length, size]
      have restriction := clear_written_bin_restricts contributes bin rule s i t b included
      refine ⟨eraseBin_lawful contributes bin _ _ _ identified, Finset.nodup_toList _, rfl,
        restricts ok.1 restriction, ?_⟩
      intro test bucket
      exact (Finset.card_le_card (contributors_mono contributes bin restriction test bucket)).trans (ok.2 test bucket)
  obtain ⟨s, ok, full⟩ := exists_complete_of_local_records positive budget rule choose read feasible start
    (fun s _ => next_eq s) step
  exact ⟨s,full,ok.1,ok.2⟩

end
end WeakTotalColoring.EntropyReplay

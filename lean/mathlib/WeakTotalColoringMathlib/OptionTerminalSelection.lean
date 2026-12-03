import WeakTotalColoringMathlib.OptionTerminalPairs

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

universe u

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def Selects (choice : A.Outcome) (e : A.Id) : Prop := choice e.1 = some e.2

/-- A choice covers all nonempty rows and avoids both kinds of competition. -/
structure CompatibleSelection (J : Graph (Fin n)) (choice : A.Outcome) : Prop where
  complete : ∀ x, 0 < (A.row x).length → ∃ i, choice x = some i
  noncompeting : ∀ {e f : A.Id}, A.Selects choice e → A.Selects choice f → ¬ A.Competes J e f

theorem CompatibleSelection.head_unique {J : Graph (Fin n)} {choice : A.Outcome}
    (valid : A.CompatibleSelection J choice) {e f : A.Id}
    (first : A.Selects choice e) (second : A.Selects choice f) (h : A.head e = A.head f) :
    A.source e = A.source f := by
  by_contra different
  exact valid.noncompeting first second ⟨different,.inl h⟩

theorem CompatibleSelection.color_compatible {J : Graph (Fin n)} {choice : A.Outcome}
    (valid : A.CompatibleSelection J choice) {e f : A.Id}
    (first : A.Selects choice e) (second : A.Selects choice f)
    (adjacent : J.Adj (A.source e) (A.source f)) : A.color e ≠ A.color f := by
  have different : A.source e ≠ A.source f := by
    rintro h
    rw [h] at adjacent
    simp [Graph.Adj, J.loopless] at adjacent
  exact fun same => valid.noncompeting first second ⟨different,.inr ⟨adjacent,same⟩⟩

private theorem noncompeting_of_no_terminal_pair (J : Graph (Fin n)) (choice : A.Outcome)
    (avoids : ∀ p ∈ A.terminalPairs J, A.terminalPairBad p choice = false) :
    ∀ {e f}, A.Selects choice e → A.Selects choice f → ¬ A.Competes J e f := by
  intro e f he hf hComp
  have notChosen (e f : A.Id) (h : (e,f) ∈ A.terminalPairs J)
      (he : A.Selects choice e) (hf : A.Selects choice f) : False := by
    have hBad := avoids (e,f) h
    simp only [terminalPairBad, proposed, Selects] at hBad he hf
    simp [he,hf] at hBad
  rcases lt_or_gt_of_ne hComp.1 with lt | gt
  · exact notChosen e f ((A.mem_terminalPairs J (e,f)).mpr ⟨lt,hComp⟩) he hf
  · exact notChosen f e ((A.mem_terminalPairs J (f,e)).mpr ⟨gt,A.competes_symm J hComp⟩) hf he

/-- Final independent uniform rounding of the option lists in Section 6.
Auxiliary bad events may prescribe further choices with total parameter
weight at most one hundredth at each source. -/
theorem exists_terminal_selection_with_auxiliary (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50)
    {I : Type u} (aux : Finset I) (read : I → Finset (Fin n))
    (bad : I → A.Outcome → Bool) (weight : I → ℚ)
    (nonempty : ∀ i ∈ aux, (read i).Nonempty)
    (locality : ∀ i ∈ aux, FiniteProbability.DependsOn (bad i) (fun j => j ∈ read i))
    (positive : ∀ i ∈ aux, 0 < weight i)
    (budget : ∀ x, ∑ i ∈ aux.filter (fun i => x ∈ read i), weight i ≤ 1/100)
    (mass : ∀ i ∈ aux, (independentTrials A.terminalTrials).mass (bad i) ≤ weight i * (1/2:ℚ)^(read i).card) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧ ∀ i ∈ aux, bad i choice = false := by
  let pairs := A.terminalPairs J
  let trials := independentTrials A.terminalTrials
  let tests := pairs.disjSum aux
  let readAll := Sum.elim A.terminalPairRead read
  let badAll := Sum.elim A.terminalPairBad bad
  let weightAll := Sum.elim A.terminalPairParameter weight
  have hNonempty (i : A.TerminalPair ⊕ I) (hi : i ∈ tests) : (readAll i).Nonempty := by
    cases i with
    | inl p => exact ⟨A.source p.1, by simp [readAll,terminalPairRead]⟩
    | inr j => exact nonempty j (Finset.inr_mem_disjSum.mp hi)
  have hLocal (i : A.TerminalPair ⊕ I) (hi : i ∈ tests) :
      FiniteProbability.DependsOn (badAll i) (fun j => j ∈ readAll i) := by
    cases i with
    | inl p => exact A.terminalPairBad_local p
    | inr j => exact locality j (Finset.inr_mem_disjSum.mp hi)
  have hPositive (i : A.TerminalPair ⊕ I) (hi : i ∈ tests) : 0 < weightAll i := by
    cases i with
    | inl p => exact mul_pos (by norm_num) (mul_pos (A.terminal_weight_pos p.1) (A.terminal_weight_pos p.2))
    | inr j => exact positive j (Finset.inr_mem_disjSum.mp hi)
  have hBudget (x : Fin n) : (∑ i ∈ tests.filter (fun i => x ∈ readAll i), weightAll i) ≤ 1/4 := by
    have eq : tests.filter (fun i => x ∈ readAll i) =
        (pairs.filter (fun p => x ∈ A.terminalPairRead p)).disjSum (aux.filter (fun i => x ∈ read i)) := by
      ext i
      cases i <;> simp [tests,readAll,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum]
    rw [eq,Finset.sum_disjSum]
    exact (add_le_add (A.terminalPairs_parameter_budget J heads colors x) (budget x)).trans (by norm_num)
  have hMass (i : A.TerminalPair ⊕ I) (hi : i ∈ tests) :
      trials.mass (badAll i) ≤ weightAll i * (3/4:ℚ)^(readAll i).card := by
    cases i with
    | inl p =>
      have hp := (A.mem_terminalPairs J p).mp (Finset.inl_mem_disjSum.mp hi)
      have hNe := hp.1.ne
      have hCard : (A.terminalPairRead p).card = 2 := by
        rw [terminalPairRead,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hNe)]
        simp
      change trials.mass (A.terminalPairBad p) ≤ A.terminalPairParameter p * (3/4:ℚ)^(A.terminalPairRead p).card
      dsimp only [trials]
      rw [A.terminalPairBad_mass p hNe, hCard, terminalPairParameter]
      have h := (mul_pos (A.terminal_weight_pos p.1) (A.terminal_weight_pos p.2)).le
      nlinarith only [h]
    | inr j =>
      have hj := Finset.inr_mem_disjSum.mp hi
      exact (mass j hj).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (positive j hj).le)
  obtain ⟨choice,p,hs,hp,good⟩ := exists_supported_avoiding_of_quarter_budget A.terminalTrials tests readAll badAll weightAll
    hNonempty hLocal hPositive hBudget hMass
  refine ⟨choice,⟨A.terminalTrials_complete (choice,p) hs hp, ?_⟩,?_⟩
  · exact A.noncompeting_of_no_terminal_pair J choice
      (fun p hp => good (.inl p) (Finset.inl_mem_disjSum.mpr hp))
  · exact fun i hi => good (.inr i) (Finset.inr_mem_disjSum.mpr hi)

/-- Select one option at each nonempty terminal list using the two
terminal load caps in the manuscript. -/
theorem exists_terminal_selection (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice := by
  obtain ⟨choice, valid, _⟩ := A.exists_terminal_selection_with_auxiliary J heads colors (∅ : Finset (Fin 0))
    (fun _ => ∅) (fun _ _ => false) (fun _ => 0)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  exact ⟨choice,valid⟩

end
end WeakTotalColoring.OptionTable

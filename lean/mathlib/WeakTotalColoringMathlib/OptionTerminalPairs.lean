import WeakTotalColoringMathlib.OptionProposalRound
import WeakTotalColoringMathlib.OptionAtomicAvoidance
import Mathlib.Data.Fintype.Prod

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- Sample uniformly at every nonempty row, and leave empty rows blank. -/
def terminalTrials (x : Fin n) : FiniteProbability (Option (Fin (A.row x).length)) :=
  if h : 0 < (A.row x).length then (uniformFin _ h).map some else point none

theorem terminalTrials_mass (e : A.Id) :
    (A.terminalTrials e.1).mass (fun i => decide (i = some e.2)) = A.weight e := by
  have positive := Nat.zero_lt_of_lt e.2.isLt
  rw [terminalTrials, dif_pos positive, mass_map]
  change (uniformFin _ positive).mass (fun i => decide (some i = some e.2)) = _
  simp only [Option.some.injEq]
  exact uniformFin_mass_eq _ positive _

theorem terminalTrials_complete :
    (independentTrials A.terminalTrials).AlmostSure
      (fun choice => ∀ x, 0 < (A.row x).length → ∃ i, choice x = some i) := by
  apply almostSure_independentTrials A.terminalTrials (fun x choice =>
    0 < (A.row x).length → ∃ i, choice = some i)
  intro x
  rw [terminalTrials]
  split
  · rename_i positive
    apply almostSure_map
    intro row _ _ _
    exact ⟨row.1,rfl⟩
  · rename_i empty
    intro _ _ _ positive
    exact (empty positive).elim

theorem terminal_weight_pos (e : A.Id) : 0 < A.weight e := by
  have h : (0 : ℚ) < (A.row e.1).length := by
    exact_mod_cast Nat.zero_lt_of_lt e.2.isLt
  exact one_div_pos.mpr h

theorem sourceOptions_weight_le_one (x : Fin n) :
    (∑ e ∈ A.sourceOptions x, A.weight e) ≤ 1 := by
  let embed : Fin (A.row x).length ↪ A.Id :=
    ⟨fun i => ⟨x,i⟩, fun i j h => by
      have eq : (⟨x,i⟩ : A.Id) = ⟨x,j⟩ := h
      exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩
  have h : A.sourceOptions x = Finset.univ.map embed := by
    ext e
    rw [A.mem_sourceOptions,Finset.mem_map]
    constructor
    · obtain ⟨y,i⟩ := e
      intro eq
      change y = x at eq
      subst y
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · rintro ⟨i,_,rfl⟩
      rfl
  rw [h, Finset.sum_map]
  change (∑ _ : Fin (A.row x).length, 1/((A.row x).length : ℚ)) ≤ 1
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  by_cases hZero : (A.row x).length = 0
  · simp [hZero]
  · have hRat : ((A.row x).length : ℚ) ≠ 0 := by exact_mod_cast hZero
    rw [mul_one_div_cancel hRat]

abbrev TerminalPair := A.Id × A.Id

/-- Use the source order to list each conflicting pair exactly once. -/
def terminalPairs (J : Graph (Fin n)) : Finset A.TerminalPair :=
  Finset.univ.filter (fun p => A.source p.1 < A.source p.2 ∧ A.Competes J p.1 p.2)

theorem mem_terminalPairs (J : Graph (Fin n)) (p : A.TerminalPair) :
    p ∈ A.terminalPairs J ↔ A.source p.1 < A.source p.2 ∧ A.Competes J p.1 p.2 := by
  simp [terminalPairs]

def terminalPairRead (p : A.TerminalPair) : Finset (Fin n) := {A.source p.1,A.source p.2}

def terminalPairBad (p : A.TerminalPair) (choice : A.Outcome) : Bool :=
  A.proposed p.1 choice && A.proposed p.2 choice

def terminalPairParameter (p : A.TerminalPair) : ℚ := 2 * (A.weight p.1 * A.weight p.2)

theorem terminalPairBad_local (p : A.TerminalPair) :
    FiniteProbability.DependsOn (A.terminalPairBad p) (fun x => x ∈ A.terminalPairRead p) := by
  intro a b agree
  unfold terminalPairBad proposed
  rw [agree p.1.1 (by simp [terminalPairRead]), agree p.2.1 (by simp [terminalPairRead])]

theorem terminalPairBad_mass (p : A.TerminalPair) (different : A.source p.1 ≠ A.source p.2) :
    (independentTrials A.terminalTrials).mass (A.terminalPairBad p) = A.weight p.1 * A.weight p.2 := by
  have h := mass_two_coordinates A.terminalTrials different (fun i => decide (i = some p.1.2))
    (fun i => decide (i = some p.2.2))
  change (independentTrials A.terminalTrials).mass (A.terminalPairBad p) = _ at h
  rw [h, A.terminalTrials_mass p.1, A.terminalTrials_mass p.2]

private theorem sum_terminalPairs_at_eq (J : Graph (Fin n)) (x : Fin n) :
    (∑ p ∈ (A.terminalPairs J).filter (fun p => x ∈ A.terminalPairRead p), A.terminalPairParameter p) =
      ∑ e ∈ A.sourceOptions x, ∑ f ∈ A.competitors J e, A.terminalPairParameter (e,f) := by
  let atSource := (A.terminalPairs J).filter (fun p => x ∈ A.terminalPairRead p)
  let outwards := (A.sourceOptions x ×ˢ (Finset.univ : Finset A.Id)).filter (fun p => A.Competes J p.1 p.2)
  let fromX (p : A.TerminalPair) := if A.source p.1 = x then p else p.swap
  let increasing (p : A.TerminalPair) := if A.source p.1 < A.source p.2 then p else p.swap
  have hAt (p : A.TerminalPair) :
      p ∈ atSource ↔ (A.source p.1 < A.source p.2 ∧ A.Competes J p.1 p.2) ∧
        (x = A.source p.1 ∨ x = A.source p.2) := by
    simp [atSource, A.mem_terminalPairs, terminalPairRead]
  have hOut (p : A.TerminalPair) :
      p ∈ outwards ↔ A.source p.1 = x ∧ A.Competes J p.1 p.2 := by
    simp [outwards, Finset.mem_product]
  calc
    _ = ∑ p ∈ outwards, A.terminalPairParameter p := by
      change (∑ p ∈ atSource, _) = _
      apply Finset.sum_nbij' fromX increasing
      · intro p hp
        obtain ⟨⟨_,hComp⟩,touch⟩ := (hAt p).mp hp
        apply (hOut _).mpr
        by_cases h : A.source p.1 = x
        · simpa only [fromX,if_pos h] using And.intro h hComp
        · have h' : A.source p.2 = x := (touch.resolve_left (fun eq => h eq.symm)).symm
          simpa only [fromX,if_neg h,Prod.fst_swap,Prod.snd_swap] using
            And.intro h' (A.competes_symm J hComp)
      · intro p hp
        obtain ⟨hx,hComp⟩ := (hOut p).mp hp
        by_cases h : A.source p.1 < A.source p.2
        · simp only [increasing, if_pos h]
          exact (hAt p).mpr ⟨⟨h,hComp⟩,.inl hx.symm⟩
        · have h' : A.source p.2 < A.source p.1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hComp.1)
          simp only [increasing, if_neg h]
          exact (hAt p.swap).mpr ⟨⟨h',A.competes_symm J hComp⟩,.inr hx.symm⟩
      · intro p hp
        obtain ⟨⟨hLt,_⟩,_⟩ := (hAt p).mp hp
        by_cases h : A.source p.1 = x
        · simp only [fromX, if_pos h, increasing, if_pos hLt]
        · simp only [fromX, if_neg h, increasing, Prod.fst_swap, Prod.snd_swap, if_neg (not_lt_of_ge hLt.le), Prod.swap_swap]
      · intro p hp
        obtain ⟨hx,hComp⟩ := (hOut p).mp hp
        by_cases h : A.source p.1 < A.source p.2
        · simp only [increasing, if_pos h, fromX, if_pos hx]
        · have h' : A.source p.2 ≠ x := fun h₂ => hComp.1 (hx.trans h₂.symm)
          simp only [increasing, if_neg h, fromX, Prod.fst_swap, if_neg h', Prod.swap_swap]
      · intro p _
        by_cases h : A.source p.1 = x
        · simp [fromX,h]
        · simp [fromX,h,terminalPairParameter,mul_comm (A.weight p.1)]
    _ = _ := by
      unfold outwards
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro e _
      unfold competitors
      rw [Finset.sum_filter]

/-- The probability of a competing-pair event is the product of its two
uniform option weights. Doubling those probabilities costs at most 0.24
at each source when the head and color loads are each at most 0.06. -/
theorem terminalPairs_parameter_budget (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50)
    (x : Fin n) :
    (∑ p ∈ (A.terminalPairs J).filter (fun p => x ∈ A.terminalPairRead p),
      A.terminalPairParameter p) ≤ 6/25 := by
  rw [sum_terminalPairs_at_eq]
  calc
    _ ≤ ∑ e ∈ A.sourceOptions x, (6/25:ℚ) * A.weight e := by
      apply Finset.sum_le_sum
      intro e _
      have hComp := (A.sum_competitors_le J e).trans (add_le_add (heads _) (colors _ _))
      simp only [terminalPairParameter, ← mul_assoc, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hComp
        (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (A.terminal_weight_pos e).le)
      linarith only [h]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (A.sourceOptions_weight_le_one x) (by norm_num)).trans_eq (mul_one _)

end
end WeakTotalColoring.OptionTable

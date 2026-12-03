import WeakTotalColoringMathlib.OptionExposureScope
import WeakTotalColoringMathlib.LocalFinsetAvoidance

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

/-- Apply a single local lemma to the three core tests together with
arbitrary auxiliary tests having bounded independent-coordinate scopes. -/
theorem exists_avoiding_narrowing_with_auxiliary
    (trials : ∀ i, FiniteProbability (A.roundDomain i))
    (coreBad : NarrowingTest n q → ℚ → Bool)
    {I : Type u} (extra : Finset I)
    (extraScope : I → Finset (Fin ((A.coinCount+n)+(A.coinCount+n))))
    (extraBad : I → A.RoundCoordinates → Bool)
    {D rows columns : Nat} {failure : ℚ}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (readBound : ∀ t ∈ extra, (extraScope t).card ≤ rows)
    (columnBound : ∀ i, (extra.filter (fun t => i ∈ extraScope t)).card ≤ columns)
    (depends : ∀ t ∈ extra, FiniteProbability.DependsOn (extraBad t) (fun i => i ∈ extraScope t))
    (small : 4*failure*((((max (10*(D+1)^3) rows)*((2*D+1)^5*(q+2)+columns) : Nat) : ℚ)+1) ≤ 1)
    (coreTail : ∀ t, (independentTrials trials).mass
      (fun ω => coreBad t (A.statistic J (A.readNarrowingDraw ω) t)) ≤ failure)
    (extraTail : ∀ t ∈ extra, (independentTrials trials).mass (extraBad t) ≤ failure) :
    ∃ ω : A.RoundCoordinates,
      (∀ t, coreBad t (A.statistic J (A.readNarrowingDraw ω) t) = false) ∧
      (∀ t ∈ extra, extraBad t ω = false) := by
  let core := allNarrowingTests n q
  let all := core.disjSum extra
  let scopes := Sum.elim (A.narrowingScope J) extraScope
  let bad := Sum.elim (fun t ω => coreBad t (A.statistic J (A.readNarrowingDraw ω) t)) extraBad
  have row (t : NarrowingTest n q ⊕ I) (mem : t ∈ all) :
      (scopes t).card ≤ max (10*(D+1)^3) rows := by
    cases t with
    | inl c => exact (A.narrowingScope_card_le J c dG dJ).trans (le_max_left _ _)
    | inr t => exact (readBound t (Finset.inr_mem_disjSum.mp mem)).trans (le_max_right _ _)
  have col (i : Fin ((A.coinCount+n)+(A.coinCount+n))) :
      (all.filter (fun t => i ∈ scopes t)).card ≤ (2*D+1)^5*(q+2)+columns := by
    have split : all.filter (fun t => i ∈ scopes t) =
        (core.filter (fun t => i ∈ A.narrowingScope J t)).disjSum (extra.filter (fun t => i ∈ extraScope t)) := by
      ext t
      cases t <;> simp [all, scopes, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    rw [split, Finset.card_disjSum]
    exact Nat.add_le_add (A.narrowingScope_column_le J dG dJ i) (columnBound i)
  have read (t : NarrowingTest n q ⊕ I) (mem : t ∈ all) :
      FiniteProbability.DependsOn (bad t) (fun i => i ∈ scopes t) := by
    cases t with
    | inl c => exact fun a b same => congrArg (coreBad c) (A.coordinate_statistic_agrees J c a b same)
    | inr t => exact depends t (Finset.inr_mem_disjSum.mp mem)
  have tail (t : NarrowingTest n q ⊕ I) (mem : t ∈ all) :
      (independentTrials trials).mass (bad t) ≤ failure := by
    cases t with
    | inl t => exact coreTail t
    | inr t => exact extraTail t (Finset.inr_mem_disjSum.mp mem)
  obtain ⟨ω, okay⟩ := exists_avoiding_finset_scopes trials all scopes
    (max (10*(D+1)^3) rows) ((2*D+1)^5*(q+2)+columns) row col bad failure read tail small
  exact ⟨ω,fun t => okay (.inl t) (Finset.inl_mem_disjSum.mpr (narrowingTest_mem_all t)),
    fun t mem => okay (.inr t) (Finset.inr_mem_disjSum.mpr mem)⟩

end

end WeakTotalColoring.OptionTable


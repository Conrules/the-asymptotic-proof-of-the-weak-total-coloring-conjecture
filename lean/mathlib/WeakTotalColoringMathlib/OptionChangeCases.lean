import WeakTotalColoringMathlib.OptionConditioning

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def possibleRemovals (J : Graph (Fin n)) (e g : A.Id) : Finset A.Id :=
  (A.competitors J g).filter (fun f => A.source f = A.source e ∨ A.Competes J e f)

def possibleInsertions (J : Graph (Fin n)) (e g : A.Id) : Finset A.Id :=
  (A.competitors J g).filter (fun f => A.source f ≠ A.source e)

theorem possibleRemovals_card_le_four (J : Graph (Fin n)) {e g : A.Id}
    (heads : A.head e ≠ A.head g) (colors : A.color e ≠ A.color g) :
    (A.possibleRemovals J e g).card ≤ 4 := by
  let row := (A.sourceOptions (A.source e)).filter (A.Competes J g)
  let common := Finset.univ.filter (fun f => A.Competes J e f ∧ A.Competes J g f)
  have subset : A.possibleRemovals J e g ⊆ row ∪ common := by
    intro f h
    obtain ⟨hf, hf2 | hf2⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨A.mem_sourceOptions.mpr hf2, (Finset.mem_filter.mp hf).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hf2, (Finset.mem_filter.mp hf).2⟩)
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (A.competitor_row_card_le_two J g _) (A.common_competitor_card_le_two J heads colors)))

private theorem exists_proposed_competitor {J : Graph (Fin n)} {g : A.Id} {ω : A.Outcome}
    (blocked : A.isolated J g ω = false) :
    ∃ f ∈ A.competitors J g, A.proposed f ω = true := by
  unfold isolated at blocked
  have h : ((A.competitors J g).toList.any (fun f => A.proposed f ω)) = true := by
    cases c : (A.competitors J g).toList.any (fun f => A.proposed f ω) <;> simp_all
  obtain ⟨f, mem, hit⟩ := List.any_eq_true.mp h
  exact ⟨f, Finset.mem_toList.mp mem, hit⟩

theorem offered_at_same_source_eq {f g : A.Id} {ω : A.Outcome}
    (hf : A.proposed f ω = true) (hg : A.proposed g ω = true)
    (same : A.source f = A.source g) : f = g := by
  obtain ⟨x,i⟩ := f
  obtain ⟨y,j⟩ := g
  change x = y at same
  subst y
  have h1 : ω x = some i := of_decide_eq_true hf
  have h2 : ω x = some j := of_decide_eq_true hg
  exact congrArg (Sigma.mk x) (Option.some.inj (h1.symm.trans h2))

/-- The coupled outcome changes the acceptance of a nonexceptional
option only through a newly made proposal or through a change to
an original proposal's set of competitors. -/
theorem acceptance_change_cases (J : Graph (Fin n)) {e g : A.Id}
    (sources : A.source e ≠ A.source g) (heads : A.head e ≠ A.head g) (colors : A.color e ≠ A.color g)
    (a b : A.Outcome) (β : A.Id → Bool)
    (valid : ∀ x, A.offerTest J e x (b x) = true ∧
      (A.offerTest J e x (a x) = true → b x = a x))
    (changeAccept : A.accepted J g (a, β) ≠ A.accepted J g (b, β)) :
    (A.proposed g a = false ∧ A.proposed g b = true) ∨
    (A.proposed g a = true ∧
      ((∃ f ∈ A.possibleRemovals J e g, A.proposed f a = true) ∨
       (∃ f ∈ A.possibleInsertions J e g, A.proposed f a = false ∧ A.proposed f b = true))) := by
  have noCompete : ¬ A.Competes J e g := by
    rintro ⟨_, hd | ⟨_, cl⟩⟩
    · exact heads hd
    · exact colors cl
  have preserves (f : A.Id) (source : A.source f ≠ A.source e) (compat : ¬ A.Competes J e f)
      (hit : A.proposed f a = true) : A.proposed f b = true := by
    have aValue : a f.1 = some f.2 := of_decide_eq_true hit
    have passes : A.offerTest J e f.1 (a f.1) = true := by
      rw [aValue]
      simp [offerTest, source, compat]
    exact decide_eq_true (((valid f.1).2 passes).trans aValue)
  have b_e : A.proposed e b = true := by
    have h := (valid (A.source e)).1
    simpa [offerTest, proposed] using h
  cases ag : A.proposed g a
  · cases bg : A.proposed g b
    · exact False.elim (changeAccept (by simp [accepted, ag, bg]))
    · exact Or.inl ⟨rfl, rfl⟩
  · have bg := preserves g (Ne.symm sources) noCompete ag
    refine Or.inr ⟨rfl, ?_⟩
    cases ia : A.isolated J g a <;> cases ib : A.isolated J g b
    · exact False.elim (changeAccept (by simp [accepted, ag, bg, ia, ib]))
    · left
      obtain ⟨f, comp, hit⟩ := A.exists_proposed_competitor ia
      refine ⟨f, Finset.mem_filter.mpr ⟨comp, ?_⟩, hit⟩
      by_contra! incompatible
      have remains := preserves f incompatible.1 incompatible.2 hit
      have banned := A.isolated_no_competitor ib (Finset.mem_filter.mp comp).2
      simp [remains] at banned
    · right
      obtain ⟨f, comp, hit⟩ := A.exists_proposed_competitor ib
      have away : A.source f ≠ A.source e := by
        intro same
        have eq := A.offered_at_same_source_eq hit b_e same
        rw [eq] at comp
        exact noCompete (A.competes_symm J (Finset.mem_filter.mp comp).2)
      exact ⟨f, Finset.mem_filter.mpr ⟨comp, away⟩,
        A.isolated_no_competitor ia (Finset.mem_filter.mp comp).2, hit⟩
    · exact False.elim (changeAccept (by simp [accepted, ag, bg, ia, ib]))

end

end WeakTotalColoring.OptionTable


import WeakTotalColoringMathlib.OptionChangeCases

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def offersIn (S : Finset A.Id) (a : A.Outcome) : Finset A.Id :=
  S.filter (fun g => A.proposed g a = true)

def changedSources (a b : A.Outcome) : Finset (Fin n) :=
  Finset.univ.filter (fun x => a x ≠ b x)

def changedOffers (a b : A.Outcome) : Finset A.Id :=
  Finset.univ.filter (fun g => A.proposed g a ≠ A.proposed g b)

def changedCoins (a b : A.Id → Bool) : Finset A.Id :=
  Finset.univ.filter (fun g => a g ≠ b g)

theorem offersIn_source_card_le_one (a : A.Outcome) (x : Fin n) :
    (A.offersIn (A.sourceOptions x) a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e em f fm
  obtain ⟨em,h⟩ := Finset.mem_filter.mp em
  obtain ⟨fm,k⟩ := Finset.mem_filter.mp fm
  exact A.offered_at_same_source_eq h k ((A.mem_sourceOptions.mp em).trans (A.mem_sourceOptions.mp fm).symm)

theorem changedOffers_card_le (a b : A.Outcome) :
    (A.changedOffers a b).card ≤ 2 * (A.changedSources a b).card := by
  let S := A.changedSources a b
  let family := fun x => A.offersIn (A.sourceOptions x) a ∪ A.offersIn (A.sourceOptions x) b
  have subset : A.changedOffers a b ⊆ S.biUnion family := by
    intro g gm
    have different := (Finset.mem_filter.mp gm).2
    have src : A.source g ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro eq
      exact different (by unfold proposed; rw [eq])
    refine Finset.mem_biUnion.mpr ⟨A.source g, src, ?_⟩
    have source : g ∈ A.sourceOptions (A.source g) := A.mem_sourceOptions.mpr rfl
    cases ha : A.proposed g a <;> cases hb : A.proposed g b
    · exact False.elim (different (ha.trans hb.symm))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨source, hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨source, ha⟩)
    · exact False.elim (different (ha.trans hb.symm))
  have cap := Finset.card_biUnion_le_card_mul S family 2 (fun x _ =>
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add (A.offersIn_source_card_le_one a x) (A.offersIn_source_card_le_one b x)))
  exact (Finset.card_le_card subset).trans (by simpa only [Nat.mul_comm 2] using cap)

def changedAcceptances (J : Graph (Fin n)) (T : Finset A.Id)
    (a b : A.Outcome × (A.Id → Bool)) : Finset A.Id :=
  T.filter (fun g => A.accepted J g a ≠ A.accepted J g b)

private theorem competitor_change_of_isolation_change (J : Graph (Fin n)) (g : A.Id) (a b : A.Outcome)
    (changed : A.isolated J g a ≠ A.isolated J g b) :
    ∃ f ∈ A.competitors J g, A.proposed f a ≠ A.proposed f b := by
  by_contra! stable
  apply changed
  unfold isolated
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Finset.mem_toList]
  constructor
  · rintro ⟨f, fm, h⟩
    exact ⟨f, fm, (stable f fm).symm.trans h⟩
  · rintro ⟨f, fm, h⟩
    exact ⟨f, fm, (stable f fm).trans h⟩

/-- Under a competitor cap in the first sample, changing a source
changes at most two raw proposals, and each raw change affects at most
the capped number of isolation tests for original proposals. -/
theorem changedAcceptances_card_le (J : Graph (Fin n)) (T : Finset A.Id)
    (a b : A.Outcome × (A.Id → Bool)) (cap : Nat)
    (bounded : ∀ f, (A.offersIn (T ∩ A.competitors J f) a.1).card ≤ cap) :
    (A.changedAcceptances J T a b).card ≤
      2 * (cap + 1) * (A.changedSources a.1 b.1).card + (A.changedCoins a.2 b.2).card := by
  let W := A.changedOffers a.1 b.1
  let C := A.changedCoins a.2 b.2
  let F := fun f => A.offersIn (T ∩ A.competitors J f) a.1
  have subset : A.changedAcceptances J T a b ⊆ (W ∪ C) ∪ W.biUnion F := by
    intro g gm
    obtain ⟨inTest, differs⟩ := Finset.mem_filter.mp gm
    by_cases raw : A.proposed g a.1 = A.proposed g b.1
    · by_cases coin : a.2 g = b.2 g
      · have original : A.proposed g a.1 = true := by
          by_contra! empty
          have absent : A.proposed g a.1 = false := Bool.eq_false_iff.mpr empty
          have absent' : A.proposed g b.1 = false := raw.symm.trans absent
          exact differs (by simp [accepted, absent, absent'])
        have isolation : A.isolated J g a.1 ≠ A.isolated J g b.1 := by
          intro same
          apply differs
          unfold accepted
          rw [raw, same, coin]
        obtain ⟨f, competitor, changed⟩ := A.competitor_change_of_isolation_change J g a.1 b.1 isolation
        have other : g ∈ A.competitors J f := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, A.competes_symm J (Finset.mem_filter.mp competitor).2⟩
        have here : g ∈ F f := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨inTest, other⟩, original⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, changed⟩, here⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, coin⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, raw⟩))
  have closure := Finset.card_biUnion_le_card_mul W F cap (fun f _ => bounded f)
  have rows := A.changedOffers_card_le a.1 b.1
  let k := (A.changedSources a.1 b.1).card
  calc
    _ ≤ ((W ∪ C) ∪ W.biUnion F).card := Finset.card_le_card subset
    _ ≤ (W ∪ C).card + (W.biUnion F).card := Finset.card_union_le _ _
    _ ≤ (W.card + C.card) + W.card * cap := Nat.add_le_add (Finset.card_union_le _ _) closure
    _ ≤ (2 * k + C.card) + (2 * k) * cap :=
      Nat.add_le_add (Nat.add_le_add rows le_rfl) (Nat.mul_le_mul_right cap rows)
    _ = _ := by dsimp [k,C]; ring

end

end WeakTotalColoring.OptionTable


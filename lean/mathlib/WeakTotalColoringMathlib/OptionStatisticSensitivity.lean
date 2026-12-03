import WeakTotalColoringMathlib.OptionNarrowingTests

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

private theorem card_filter_or_le_two {I : Type*} (S : Finset I) (a b : I → Prop)
    (aOne : (S.filter a).card ≤ 1) (bOne : (S.filter b).card ≤ 1) :
    (S.filter (fun x => a x ∨ b x)).card ≤ 2 := by
  have subset : S.filter (fun x => a x ∨ b x) ⊆ S.filter a ∪ S.filter b := by
    intro x hx
    obtain ⟨xs, xa | xb⟩ := Finset.mem_filter.mp hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xs,xa⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xs,xb⟩)
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add aOne bOne))

/-- A changed acceptance indicator affects at most two summands of
each of the three statistics. -/
theorem termAcceptances_degree (test : NarrowingTest n q) (g : A.Id) :
    ((A.testedOptions J test).filter (fun e => g ∈ A.termAcceptances J test e)).card ≤ 2 := by
  let S := A.testedOptions J test
  have geometrical (key₁ key₂ : A.Id → Prop)
      (contained : ∀ e ∈ S, g ∈ A.termAcceptances J test e → key₁ e ∨ key₂ e)
      (uniq₁ : ∀ e ∈ S, ∀ f ∈ S, key₁ e → key₁ f → e = f)
      (uniq₂ : ∀ e ∈ S, ∀ f ∈ S, key₂ e → key₂ f → e = f) :
      (S.filter (fun e => g ∈ A.termAcceptances J test e)).card ≤ 2 := by
    apply (Finset.card_le_card (t := S.filter (fun e => key₁ e ∨ key₂ e)) _).trans
    · apply card_filter_or_le_two
      · apply Finset.card_le_one.mpr
        intro e em f fm
        obtain ⟨em,ek⟩ := Finset.mem_filter.mp em
        obtain ⟨fm,fk⟩ := Finset.mem_filter.mp fm
        exact uniq₁ e em f fm ek fk
      · apply Finset.card_le_one.mpr
        intro e em f fm
        obtain ⟨em,ek⟩ := Finset.mem_filter.mp em
        obtain ⟨fm,fk⟩ := Finset.mem_filter.mp fm
        exact uniq₂ e em f fm ek fk
    · intro e em
      obtain ⟨es,eg⟩ := Finset.mem_filter.mp em
      exact Finset.mem_filter.mpr ⟨es,contained e es eg⟩
  cases test with
  | source x =>
    apply geometrical (fun e => A.head g = A.head e) (fun e => A.color g = A.color e)
    · intro e _ h
      rcases Finset.mem_union.mp h with l | r
      · exact Or.inl (A.mem_headOptions.mp l)
      · exact Or.inr (A.mem_colorNeighbors.mp r).2
    · intro e em f fm eg fg
      exact A.eq_of_source_head ((A.mem_sourceOptions.mp em).trans (A.mem_sourceOptions.mp fm).symm) (eg.symm.trans fg)
    · intro e em f fm eg fg
      exact A.eq_of_source_color ((A.mem_sourceOptions.mp em).trans (A.mem_sourceOptions.mp fm).symm) (eg.symm.trans fg)
  | head y =>
    apply geometrical (fun e => A.source g = A.source e) (fun e => A.color g = A.color e)
    · intro e _ h
      rcases Finset.mem_union.mp h with l | r
      · exact Or.inl (A.mem_sourceOptions.mp l)
      · exact Or.inr (A.mem_colorNeighbors.mp r).2
    · intro e em f fm eg fg
      exact A.eq_of_source_head (eg.symm.trans fg) ((A.mem_headOptions.mp em).trans (A.mem_headOptions.mp fm).symm)
    · intro e em f fm eg fg
      exact A.eq_of_head_color ((A.mem_headOptions.mp em).trans (A.mem_headOptions.mp fm).symm) (eg.symm.trans fg)
  | color x c =>
    apply geometrical (fun e => A.source g = A.source e) (fun e => A.head g = A.head e)
    · intro e _ h
      rcases Finset.mem_union.mp h with l | r
      · exact Or.inl (A.mem_sourceOptions.mp l)
      · exact Or.inr (A.mem_headOptions.mp r)
    · intro e em f fm eg fg
      exact A.eq_of_source_color (eg.symm.trans fg)
        ((A.mem_colorNeighbors.mp em).2.trans (A.mem_colorNeighbors.mp fm).2.symm)
    · intro e em f fm eg fg
      exact A.eq_of_head_color (eg.symm.trans fg)
        ((A.mem_colorNeighbors.mp em).2.trans (A.mem_colorNeighbors.mp fm).2.symm)

theorem termHeadCoins_degree (test : NarrowingTest n q) (y : Fin n) :
    ((A.testedOptions J test).filter (fun e => y ∈ A.termHeadCoins test e)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e em f fm
  obtain ⟨em,eh⟩ := Finset.mem_filter.mp em
  obtain ⟨fm,fh⟩ := Finset.mem_filter.mp fm
  cases test with
  | source x =>
    exact A.eq_of_source_head ((A.mem_sourceOptions.mp em).trans (A.mem_sourceOptions.mp fm).symm)
      ((Finset.mem_singleton.mp eh).symm.trans (Finset.mem_singleton.mp fh))
  | head z => exact False.elim (Finset.notMem_empty y eh)
  | color x c =>
    exact A.eq_of_head_color ((Finset.mem_singleton.mp eh).symm.trans (Finset.mem_singleton.mp fh))
      ((A.mem_colorNeighbors.mp em).2.trans (A.mem_colorNeighbors.mp fm).2.symm)

theorem termColorCoins_degree (test : NarrowingTest n q) (g : A.Id) :
    ((A.testedOptions J test).filter (fun e => g ∈ A.termColorCoins test e)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e em f fm
  have ec := (Finset.mem_filter.mp em).2
  have fc := (Finset.mem_filter.mp fm).2
  cases test with
  | source x => exact (Finset.mem_singleton.mp ec).symm.trans (Finset.mem_singleton.mp fc)
  | head y => exact (Finset.mem_singleton.mp ec).symm.trans (Finset.mem_singleton.mp fc)
  | color x c => exact False.elim (Finset.notMem_empty g ec)

def changedTermFlags (test : NarrowingTest n q) (a b : A.NarrowingDraw) : Finset A.Id :=
  (A.testedOptions J test).filter (fun e => A.testFlag J a test e ≠ A.testFlag J b test e)

def changedHeadCoins (a b : A.NarrowingDraw) : Finset (Fin n) :=
  Finset.univ.filter (fun y => a.headCoins y ≠ b.headCoins y)

theorem changedTermFlags_card_le (test : NarrowingTest n q) (a b : A.NarrowingDraw) :
    (A.changedTermFlags J test a b).card ≤
      2 * (A.changedAcceptances J (A.testedAcceptances J test) a.proposals b.proposals).card +
        (A.changedHeadCoins a b).card + (A.changedCoins a.colorCoins b.colorCoins).card := by
  let U := A.changedAcceptances J (A.testedAcceptances J test) a.proposals b.proposals
  let V := A.changedHeadCoins a b
  let W := A.changedCoins a.colorCoins b.colorCoins
  let S := A.testedOptions J test
  let F := fun g => S.filter (fun e => g ∈ A.termAcceptances J test e)
  let H := fun y => S.filter (fun e => y ∈ A.termHeadCoins test e)
  let C := fun g => S.filter (fun e => g ∈ A.termColorCoins test e)
  have subset : A.changedTermFlags J test a b ⊆ (U.biUnion F ∪ V.biUnion H) ∪ W.biUnion C := by
    intro e mem
    obtain ⟨em,diff⟩ := Finset.mem_filter.mp mem
    by_contra excluded
    apply diff
    apply A.testFlag_agrees J test e a b
    · intro g gm
      by_contra different
      have gu : g ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,em,gm⟩,different⟩
      exact excluded (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨g,gu,Finset.mem_filter.mpr ⟨em,gm⟩⟩)))
    · intro y ym
      by_contra different
      have yv : y ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,different⟩
      exact excluded (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y,yv,Finset.mem_filter.mpr ⟨em,ym⟩⟩)))
    · intro g gm
      by_contra different
      have gw : g ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,different⟩
      exact excluded (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,gw,Finset.mem_filter.mpr ⟨em,gm⟩⟩))
  have aBound := Finset.card_biUnion_le_card_mul U F 2 (fun g _ => A.termAcceptances_degree J test g)
  have hBound := Finset.card_biUnion_le_card_mul V H 1 (fun y _ => A.termHeadCoins_degree J test y)
  have cBound := Finset.card_biUnion_le_card_mul W C 1 (fun g _ => A.termColorCoins_degree J test g)
  calc
    _ ≤ ((U.biUnion F ∪ V.biUnion H) ∪ W.biUnion C).card := Finset.card_le_card subset
    _ ≤ (U.biUnion F ∪ V.biUnion H).card + (W.biUnion C).card := Finset.card_union_le _ _
    _ ≤ ((U.biUnion F).card + (V.biUnion H).card) + (W.biUnion C).card :=
      Nat.add_le_add (Finset.card_union_le _ _) le_rfl
    _ ≤ (U.card * 2 + V.card * 1) + W.card * 1 := Nat.add_le_add (Nat.add_le_add aBound hBound) cBound
    _ = _ := by simp only [Nat.mul_one, Nat.mul_comm _ 2, U, V, W]

theorem weighted_flag_sum_difference_le {E : Type*} (S : Finset E) (coeff : E → ℚ) (a b : E → Bool) {β : ℚ}
    (β0 : 0 ≤ β) (weightBound : ∀ e ∈ S, 0 ≤ coeff e ∧ coeff e ≤ β) :
    (∑ e ∈ S, if a e then coeff e else 0) - (∑ e ∈ S, if b e then coeff e else 0) ≤
      β * ((S.filter (fun e => a e ≠ b e)).card : ℚ) := by
  let M := S.filter (fun e => a e ≠ b e)
  change _ ≤ β * (M.card : ℚ)
  have right : β * (M.card : ℚ) = ∑ e ∈ S, if e ∈ M then β else 0 := by
    rw [← Finset.sum_filter]
    have e : S.filter (fun x => x ∈ M) = M := by ext x; simp [M]
    rw [e]
    simp [mul_comm]
  rw [← Finset.sum_sub_distrib, right]
  apply Finset.sum_le_sum
  intro e mem
  have wb := weightBound e mem
  have included : e ∈ M ↔ a e ≠ b e := by
    unfold M
    rw [Finset.mem_filter]
    exact and_iff_right mem
  cases h : a e <;> cases k : b e <;>
    simp [included, h, k, wb.2]
  linarith only [β0, wb.1]

theorem statistic_difference_le (test : NarrowingTest n q) (a b : A.NarrowingDraw) {β : ℚ}
    (β0 : 0 ≤ β) (weightBound : ∀ e ∈ A.testedOptions J test, 0 ≤ A.testWeight test e ∧ A.testWeight test e ≤ β) :
    A.statistic J a test - A.statistic J b test ≤ β * (A.changedTermFlags J test a b).card :=
  weighted_flag_sum_difference_le (A.testedOptions J test) (A.testWeight test)
    (A.testFlag J a test) (A.testFlag J b test) β0 weightBound

end

end WeakTotalColoring.OptionTable


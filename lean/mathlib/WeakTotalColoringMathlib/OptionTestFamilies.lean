import WeakTotalColoringMathlib.OptionTestComparison
import WeakTotalColoringMathlib.OptionRetention

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def clearHead (J : Graph (Fin n)) (y : Fin n) (ω : A.AcceptanceDraw) : Bool :=
  !(A.headTaken J y ω)

def clearColor (J : Graph (Fin n)) (v : Fin n) (c : Fin q) (ω : A.AcceptanceDraw) : Bool :=
  !(decide (∃ f ∈ A.colorNeighbors J v c, A.accepted J f ω = true))

def clearBoth (J : Graph (Fin n)) (f : A.Id) (ω : A.AcceptanceDraw) : Bool :=
  A.clearHead J (A.head f) ω && A.clearColor J (A.source f) (A.color f) ω

private theorem head_exception_card_le_two (e : A.Id) (y : Fin n) (different : y ≠ A.head e) :
    (((A.headOptions y).filter (A.exceptionalTo e)).card) ≤ 2 := by
  let bySource := A.sourceOptions (A.source e) ∩ A.headOptions y
  let byColor := A.headOptions y ∩ A.colorOptions (A.color e)
  have subset : (A.headOptions y).filter (A.exceptionalTo e) ⊆ bySource ∪ byColor := by
    intro g hg
    obtain ⟨atHead, src | sameHead | sameColor⟩ := Finset.mem_filter.mp hg
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨A.mem_sourceOptions.mpr src, atHead⟩)
    · exact False.elim (different ((A.mem_headOptions.mp atHead).symm.trans sameHead))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨atHead, A.mem_colorOptions.mpr sameColor⟩)
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (A.source_head_card_le_one _ _) (A.head_color_card_le_one _ _)))

private theorem any_acceptance_agrees (J : Graph (Fin n)) (test : Finset A.Id)
    (a b : A.AcceptanceDraw) (same : ∀ g ∈ test, A.accepted J g a = A.accepted J g b) :
    (∃ g ∈ test, A.accepted J g a = true) ↔ (∃ g ∈ test, A.accepted J g b = true) := by
  constructor
  · rintro ⟨g, gm, h⟩
    exact ⟨g, gm, (same g gm).symm.trans h⟩
  · rintro ⟨g, gm, h⟩
    exact ⟨g, gm, (same g gm).trans h⟩

theorem clearHead_depends (J : Graph (Fin n)) (y : Fin n) :
    A.DependsOnAcceptance J (A.headOptions y) (A.clearHead J y) := by
  intro a b same
  unfold clearHead headTaken
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using A.any_acceptance_agrees J _ a b same

theorem clearBoth_depends (J : Graph (Fin n)) (f : A.Id) :
    A.DependsOnAcceptance J
      (A.headOptions (A.head f) ∪ A.colorNeighbors J (A.source f) (A.color f)) (A.clearBoth J f) := by
  intro a b same
  have head := A.clearHead_depends J (A.head f) a b (fun g hg => same g (Finset.mem_union_left _ hg))
  have color := A.any_acceptance_agrees J (A.colorNeighbors J (A.source f) (A.color f)) a b
    (fun g hg => same g (Finset.mem_union_right _ hg))
  unfold clearBoth clearColor
  rw [head]
  apply congrArg (fun bit => A.clearHead J (A.head f) b && !bit)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using color

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (coins : A.Id → FiniteProbability Bool)
variable (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
variable (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
variable (heads : ∀ y, A.headLoad y ≤ 1) (colors : ∀ x c, A.conflictLoad J x c ≤ 1)

include small Lpositive sizes heads colors in
theorem clearHead_acceptance_correlation (e : A.Id) (y : Fin n) (different : y ≠ A.head e)
    (pos : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e)) :
    let R := A.acceptanceRound coins p p0 p1
    let w := R.mass (A.accepted J e)
    |R.mass (fun ω => A.accepted J e ω && A.clearHead J y ω) - w * R.mass (A.clearHead J y)| ≤
      w * (44 / (L : ℚ)) := by
  have avoids : e ∉ A.headOptions y := fun h => different (A.mem_headOptions.mp h).symm
  have h := A.head_exception_card_le_two e y different
  have volume : ∑ g ∈ A.headOptions y, A.weight g ≤ 2 := (heads y).trans (by norm_num)
  exact A.acceptance_test_correlation J p0 p1 e coins pos _ (A.acceptance_test_change J p0 p1 e coins
    pos small Lpositive sizes heads colors _ _ (A.clearHead_depends J y) avoids volume (h.trans (by decide)))

include small Lpositive sizes heads colors in
theorem clearBoth_acceptance_correlation (e f : A.Id)
    (differentHead : A.head f ≠ A.head e) (differentColor : A.color f ≠ A.color e)
    (pos : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e)) :
    let R := A.acceptanceRound coins p p0 p1
    let w := R.mass (A.accepted J e)
    |R.mass (fun ω => A.accepted J e ω && A.clearBoth J f ω) - w * R.mass (A.clearBoth J f)| ≤
      w * (44 / (L : ℚ)) := by
  let S := A.headOptions (A.head f)
  let T := A.colorNeighbors J (A.source f) (A.color f)
  have avoids : e ∉ S ∪ T := by
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact differentHead (A.mem_headOptions.mp h).symm
    · exact differentColor (A.mem_colorNeighbors.mp h).2.symm
  have volume : ∑ g ∈ S ∪ T, A.weight g ≤ 2 := by
    have h1 : ∑ g ∈ S, A.weight g ≤ 1 := heads (A.head f)
    have h2 : ∑ g ∈ T, A.weight g ≤ 1 := colors (A.source f) (A.color f)
    have h3 := Finset.sum_union_inter (f := A.weight) (s₁ := S) (s₂ := T)
    have h4 : 0 ≤ ∑ g ∈ S ∩ T, A.weight g := Finset.sum_nonneg (fun g _ => by unfold weight; positivity)
    linarith only [h1,h2,h3,h4]
  have h := A.exceptional_options_card_le_four J e (A.head f) (A.source f) (A.color f)
    differentHead differentColor
  have cap : ((S ∪ T).filter (A.exceptionalTo e)).card ≤ 4 := by
    have same : (S ∪ T).filter (A.exceptionalTo e) = (S ∪ T).filter (fun g =>
        A.source g = A.source e ∨ A.head g = A.head e ∨ A.color g = A.color e) := by
      ext g
      simp [exceptionalTo]
    rw [same]
    exact h
  exact A.acceptance_test_correlation J p0 p1 e coins pos _ (A.acceptance_test_change J p0 p1 e coins
    pos small Lpositive sizes heads colors _ _ (A.clearBoth_depends J f) avoids volume cap)

end

end WeakTotalColoring.OptionTable


import WeakTotalColoringMathlib.PairModerateSetup
import WeakTotalColoringMathlib.DenseHeavyLabels

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets NeutralSelection
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [DecidableEq V] {G : Graph V}

theorem rawColumn_after_removing (old : EdgeColoring G C)
    (T rows removed : Finset V) (c : C) :
    (ComplementMatching.columnRows old T rows c).card ≤
      (rawColumn old T (rows \ removed) c).card+
        ((rows \ removed).filter (fun x => old.IsMissing x c)).card+removed.card := by
  have incl : ComplementMatching.columnRows old T rows c ⊆
      ComplementMatching.columnRows old T (rows \ removed) c ∪ removed := by
    intro x hx
    by_cases used : x ∈ removed
    · exact Finset.mem_union_right _ used
    · obtain ⟨row,raw⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨row,used⟩,raw⟩)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (raw_column_loses_only_missing old T (rows \ removed) c) _))

variable [Fintype B] {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}
variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
variable (omitted : B → Finset (Fin (D+1))) (lightCap initialLoss : Nat)
variable {s : PairLayout.ComplementUnit pairs → Option (Fin (D+1))}
variable (valid : (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).Valid
  (beforePairs blocks pairs width apart narrow) s)

theorem moderate_raw_support (b : B) (c : Fin (D+1))
    (available : c ∈ unusedModerate narrow legal omitted lightCap initialLoss valid b)
    (omits : omitted b ∩ (narrowFor (old := old) blocks pairs width apart).narrowColors b = narrow.omittedNarrow b) :
    let T := blocks b
    let rows := singletonRows narrow b
    let live := (rawColumn old T rows c).card
    let missing := (rows.filter (fun x => old.IsMissing x c)).card
    width ≤ live+missing+(narrow.chosenRows b).card ∧
    (c ∉ initiallyModerate old T initialLoss → T.card ≤ live+missing+(T \ rows).card+initialLoss) := by
  let T := blocks b
  let rows := singletonRows narrow b
  have noNarrow : c ∉ ComplementMatching.narrowColors old T (pairs b) width := by
    intro tooSmall
    have out := (Finset.mem_sdiff.mp available).2
    exact out (Finset.mem_union_left _ (narrowColors_subset_pairUnavailable blocks pairs width apart narrow omitted b omits tooSmall))
  have widthBound : width ≤ (ComplementMatching.columnRows old T (ComplementMatching.unmatched T (pairs b)) c).card :=
    Nat.le_of_not_gt (fun few => noNarrow (Finset.mem_filter.mpr ⟨Finset.mem_univ _,few⟩))
  refine ⟨widthBound.trans (rawColumn_after_removing old T
    (ComplementMatching.unmatched T (pairs b)) (narrow.chosenRows b) c),?_⟩
  intro notModerate
  have base : T.card ≤ (ComplementMatching.columnRows old T T c).card+initialLoss := by
    have bound : T.card-(ComplementMatching.columnRows old T T c).card ≤ initialLoss :=
      Nat.le_of_not_gt (fun h => notModerate (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    omega
  exact base.trans (Nat.add_le_add_right (raw_column_after_rows old T rows c) _)

theorem moderateLayout_support_of_counts (Q L lightBudget heavySiteCapacity : Nat)
    (policy : HeavyColorPolicy (beforeModerate narrow legal omitted lightCap initialLoss valid) blocks lightCap initialLoss)
    (omits : ∀ b, omitted b ∩ (narrowFor (old := old) blocks pairs width apart).narrowColors b = narrow.omittedNarrow b)
    (site : ∀ b x, exteriorWeight G (blocks b) x ≤ heavySiteCapacity)
    (light : ∀ b c, selectionLightScore (beforeModerate narrow legal omitted lightCap initialLoss valid) (blocks b)
      (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c ≤ lightBudget)
    (b : B) (c : ↥(unusedModerate narrow legal omitted lightCap initialLoss valid b))
    (counts :
      let m := moderateLayout narrow legal omitted lightCap initialLoss valid
      let base := Q+2*((m.fixed b).card+2*(m.blockColumns b).card)+(m.occupied b).card+lightBudget+L+
        ((m.rows b).filter (fun x => old.IsMissing x c.val)).card
      base+(narrow.chosenRows b).card ≤ width ∧
        base+heavySiteCapacity+(blocks b \ m.rows b).card+initialLoss ≤ (blocks b).card) :
    let m := moderateLayout narrow legal omitted lightCap initialLoss valid
    Q+2*((m.fixed b).card+2*(m.blockColumns b).card)+(m.occupied b).card+
      m.exteriorScore (beforeModerate narrow legal omitted lightCap initialLoss valid) b c.val+L ≤
      (rawColumn old (blocks b) (m.rows b) c.val).card := by
  let m := moderateLayout narrow legal omitted lightCap initialLoss valid
  let earlier := beforeModerate narrow legal omitted lightCap initialLoss valid
  let spent := Q+2*((m.fixed b).card+2*(m.blockColumns b).card)+(m.occupied b).card
  let miss := ((m.rows b).filter (fun x => old.IsMissing x c.val)).card
  let raw := (rawColumn old (blocks b) (m.rows b) c.val).card
  let removed := (blocks b \ m.rows b).card
  change spent+m.exteriorScore earlier b c.val+L ≤ raw
  change spent+lightBudget+L+miss+(narrow.chosenRows b).card ≤ width ∧
    spent+lightBudget+L+miss+heavySiteCapacity+removed+initialLoss ≤ (blocks b).card at counts
  have ⟨base,wide⟩ := moderate_raw_support narrow legal omitted lightCap initialLoss valid b c.val c.property (omits b)
  change width ≤ raw+miss+(narrow.chosenRows b).card at base
  have exterior := exteriorScore_le_light_plus_heavy earlier blocks lightCap initialLoss policy b c.val heavySiteCapacity (site b)
  change m.exteriorScore earlier b c.val ≤ _ at exterior
  have lightLe := light b c.val
  change selectionLightScore earlier (blocks b) (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c.val ≤ lightBudget at lightLe
  by_cases initial : c.val ∈ initiallyModerate old (blocks b) initialLoss
  · rw [if_pos initial] at exterior
    have available := counts.1
    omega
  · rw [if_neg initial] at exterior
    have cap := wide initial
    have available := counts.2
    change (blocks b).card ≤ raw+miss+removed+initialLoss at cap
    omega

end
end WeakTotalColoring.DenseAssignments

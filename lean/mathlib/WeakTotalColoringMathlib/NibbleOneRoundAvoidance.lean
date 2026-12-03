import WeakTotalColoringMathlib.NibbleSeededStability
import WeakTotalColoring.MatchingSelection

namespace WeakTotalColoring.Talagrand.NibbleConcentration

open Nibble ConflictCleanup FiniteProbability
open scoped Classical
noncomputable section

universe u v w
variable {n : Nat} {Slot : Type u} {Seed : Type v} {Test : Type w}
variable {R : Nibble.Relations (Fin n)}

private theorem cover_agrees (a b : State R) (incident : Fin n → Slot → Prop) (z : Slot)
    (agrees : ∀ i, incident i z → a.AgreesAt b i) :
    a.CoversSlot incident z ↔ b.CoversSlot incident z := by
  constructor
  · rintro ⟨i, selected, hit⟩
    exact ⟨i, (agrees i hit).1.mp selected, hit⟩
  · rintro ⟨i, selected, hit⟩
    exact ⟨i, (agrees i hit).1.mpr selected, hit⟩

private theorem local_two_le_three {i j : Fin n} (h : R.Within 2 i j) : R.Within 3 i j :=
  R.within_join (R.within_self 1 i) h

def badOneRoundDegree (rule : LocalRule R Seed) (state : State R) (incident : Fin n → Slot → Prop)
    (h γ w : ℝ) (test : DegreeTest n Slot) (seeds : Fin n → Seed) : Bool :=
  decide (¬ test.Passes incident h γ w (rule.applyRound state seeds))

def badOneRoundRow (rule : LocalRule R Seed) (state : State R) (incident : Fin n → Slot → Prop)
    (row : List Slot) (limit : Nat) (seeds : Fin n → Seed) : Bool :=
  decide (limit < (rule.applyRound state seeds).uncoveredCount incident row)

variable (H : MultiHypergraph Slot (Fin n))

def degreeRoots (H : MultiHypergraph Slot (Fin n)) : DegreeTest n Slot → List (Fin n)
  | .item i => [i]
  | .slot z => H.incident z

private theorem bad_degree_local (rule : LocalRule R Seed) (state : State R)
    (h γ w : ℝ) (test : DegreeTest n Slot) :
    FiniteProbability.DependsOn (badOneRoundDegree rule state (fun i z => H.contains i z = true) h γ w test)
      (fun j => ∃ i ∈ degreeRoots H test, R.Within 3 i j) := by
  intro seeds₁ seeds₂ agree
  let a := rule.applyRound state seeds₁
  let b := rule.applyRound state seeds₂
  apply decide_eq_decide.mpr
  apply not_congr
  cases test with
  | item i =>
    have changes (j : Fin n) (near : R.Within 1 i j) : a.AgreesAt b j := by
      apply rule.round_agrees (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
      intro k fromJ
      exact agree k ⟨i, List.mem_singleton_self _, R.within_join near fromJ⟩
    have equivalent : conflictRow a Finset.univ i = conflictRow b Finset.univ i := by
      ext j
      simp only [conflictRow, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases linked : R.conflicts i j
      · have near : R.Within 1 i j := ⟨j, .inr linked, rfl⟩
        simp [linked, (changes j near).2]
      · simp [linked]
    change (¬ a.live i ∨ ((conflictRow a Finset.univ i).card : ℝ) ≤ w * h) ↔
      (¬ b.live i ∨ ((conflictRow b Finset.univ i).card : ℝ) ≤ w * h)
    rw [equivalent]
    exact or_congr (not_congr ((changes i (R.within_self 1 i)).2)) Iff.rfl
  | slot z =>
    let incident := fun i z => H.contains i z = true
    have changes (i : Fin n) (hit : incident i z) : a.AgreesAt b i := by
      apply rule.round_agrees (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
      intro k fromI
      have root : i ∈ H.incident z := List.mem_filter.mpr ⟨H.mem_items i, hit⟩
      exact agree k ⟨i, root, local_two_le_three fromI⟩
    have equivalent : liveThrough a Finset.univ incident z = liveThrough b Finset.univ incident z := by
      ext i
      simp only [liveThrough, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hit : incident i z
      · simp [hit, (changes i hit).2]
      · simp [hit]
    change (a.CoversSlot incident z ∨ _) ↔ (b.CoversSlot incident z ∨ _)
    rw [equivalent]
    exact or_congr (cover_agrees a b incident z changes) Iff.rfl

private theorem bad_row_local (rule : LocalRule R Seed) (state : State R) (row : List Slot) (limit : Nat) :
    FiniteProbability.DependsOn (badOneRoundRow rule state (fun i z => H.contains i z = true) row limit)
      (fun j => ∃ i ∈ rowItems H row, R.Within 3 i j) := by
  intro seeds₁ seeds₂ agree
  unfold badOneRoundRow
  apply congrArg (fun count : Nat => decide (limit < count))
  unfold State.uncoveredCount State.count
  apply congrArg List.length
  apply List.filter_congr
  intro z membership
  apply decide_eq_decide.mpr
  apply not_congr
  apply cover_agrees
  intro i hit
  apply rule.round_agrees (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
  intro j near
  exact agree j ⟨i, (mem_rowItems row i).mpr ⟨z, membership, hit⟩, local_two_le_three near⟩

private def degreeIndices : List (DegreeTest n Slot) :=
  H.items.map DegreeTest.item ++ H.slots.map DegreeTest.slot

private theorem degreeIndices_nodup : (degreeIndices H).Nodup := by
  unfold degreeIndices
  apply List.nodup_append.mpr
  refine ⟨H.items_nodup.map (fun _ _ eq => DegreeTest.item.inj eq),
    H.slots_nodup.map (fun _ _ eq => DegreeTest.slot.inj eq), ?_⟩
  intro t first t' second eq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp first
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp second
  cases eq

/-- Fresh seeds can meet every next-round degree test and all coverage
tests in the same round. The dependency bound has fixed radius three
and therefore does not grow exponentially with the number of rounds. -/
theorem exists_good_one_round [DecidableEq Slot] [DecidableEq Test]
    (state : State R) (rule : LocalRule R Seed) (trial : Fin n → FiniteProbability Seed)
    (slots : Fin n → Finset Slot) (incidentEq : ∀ i z, z ∈ slots i ↔ H.contains i z = true)
    (tests : List Test) (testsDistinct : tests.Nodup) (row : Test → List Slot) (limit : Test → Nat)
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    {cap rowSize slotCap multiplicity k : Nat} (uniform : H.IsUniform k)
    (degree : ∀ i, (neighbors i).length ≤ cap) (slotBound : ∀ s, H.degree s ≤ slotCap)
    (size : ∀ t ∈ tests, (row t).length ≤ rowSize)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (slotCard : ∀ i, (slots i).card ≤ k) (h γ w : ℝ) (p : Rat)
    (degreeMass : ∀ test, (independentTrials trial).mass
      (badOneRoundDegree rule state (fun i z => H.contains i z = true) h γ w test) ≤ p)
    (coverageMass : ∀ t ∈ tests, (independentTrials trial).mass
      (badOneRoundRow rule state (fun i z => H.contains i z = true) (row t) (limit t)) ≤ p)
    (small : 4 * p * (((rowSize + 1) * (slotCap + 1) * (cap ^ 6 * (k + 1 + k * multiplicity)) : Nat) + 1 : Rat) ≤ 1) :
    ∃ seeds, (∀ t : DegreeTest n Slot, t.Passes (fun i z => H.contains i z = true) h γ w (rule.applyRound state seeds)) ∧
      ∀ t ∈ tests, (rule.applyRound state seeds).uncoveredCount (fun i z => H.contains i z = true) (row t) ≤ limit t := by
  let Joint := DegreeTest n Slot ⊕ Test
  let degrees := degreeIndices H
  let all := degrees.map (Sum.inl : DegreeTest n Slot → Joint) ++ tests.map Sum.inr
  let whereRead (t : Joint) : List (Fin n) := t.elim (degreeRoots H)
    (fun j => if j ∈ tests then rowItems H (row j) else [])
  let atItem (i : Fin n) : List Joint :=
    (degreeTestsAt slots i).map Sum.inl ++ (testsAtItem H tests row i).map Sum.inr
  let fails (t : Joint) := t.elim (badOneRoundDegree rule state (fun i z => H.contains i z = true) h γ w)
    (fun t => badOneRoundRow rule state (fun i z => H.contains i z = true) (row t) (limit t))
  have nodup : all.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(degreeIndices_nodup H).map Sum.inl_injective, testsDistinct.map Sum.inr_injective, ?_⟩
    intro s a s' b eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp a
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp b
    cases eq
  have lookup (t : Joint) (i : Fin n) (hit : i ∈ whereRead t) : t ∈ atItem i := by
    cases t with
    | inl d =>
      apply List.mem_append_left
      apply List.mem_map_of_mem
      cases d with
      | item j =>
        have eq : i = j := List.mem_singleton.mp hit
        exact eq ▸ item_mem_degreeTestsAt slots i
      | slot z =>
        have h : i ∈ H.incident z := hit
        exact slot_mem_degreeTestsAt slots ((incidentEq i z).mpr (List.mem_filter.mp h).2)
    | inr t =>
      apply List.mem_append_right
      apply List.mem_map_of_mem
      by_cases present : t ∈ tests
      · exact mem_testsAtItem_of_row tests row present (by simpa [whereRead, present] using hit)
      · simp [whereRead, present] at hit
  have rootBound (t : Joint) (ht : t ∈ all) : (whereRead t).length ≤ (rowSize + 1) * (slotCap + 1) := by
    have pair := Nat.mul_le_mul (Nat.le_succ rowSize) (Nat.le_succ slotCap)
    cases t with
    | inl test =>
      cases test with
      | item i =>
        change 1 ≤ _
        exact Nat.le_trans (by omega : 1 ≤ 1 * (slotCap+1)) (Nat.mul_le_mul_right _ (show 1 ≤ rowSize+1 by omega))
      | slot z =>
        change H.degree z ≤ _
        exact (slotBound z).trans ((Nat.le_succ slotCap).trans (by
          simp))
    | inr t =>
      by_cases ht : t ∈ tests
      · simp only [whereRead, Sum.elim_inr, if_pos ht]
        exact ((rowItems_length_le _ slotCap slotBound).trans (Nat.mul_le_mul_right _ (size t ht))).trans pair
      · simp [whereRead, ht]
  have count (i : Fin n) : (atItem i).length ≤ k + 1 + k * multiplicity := by
    simp only [atItem, List.length_append, List.length_map, degreeTestsAt_length]
    exact Nat.add_le_add (Nat.add_le_add_right (slotCard i) _) (testsAtItem_length_le tests row uniform times i)
  have listedRight (t : Test) (ht : Sum.inr t ∈ all) : t ∈ tests := by
    rcases List.mem_append.mp ht with first | second
    · obtain ⟨_, _, impossible⟩ := List.mem_map.mp first
      cases impossible
    · obtain ⟨j, present, same⟩ := List.mem_map.mp second
      exact (Sum.inr.inj same) ▸ present
  have dependable (t : Joint) (ht : t ∈ all) :
      FiniteProbability.DependsOn (fails t) (fun i => ∃ j ∈ whereRead t, R.Within 3 j i) := by
    cases t with
    | inl test => exact bad_degree_local H rule state h γ w test
    | inr t =>
      have present : t ∈ tests := listedRight t ht
      simpa [fails, whereRead, present] using bad_row_local H rule state (row t) (limit t)
  have probability (t : Joint) (ht : t ∈ all) : (independentTrials trial).mass (fails t) ≤ p := by
    cases t with
    | inl test => exact degreeMass test
    | inr t => exact coverageMass t (listedRight t ht)
  obtain ⟨seeds, avoids⟩ := exists_avoiding_neighborhood_tests trial R neighbors adjacent all nodup whereRead
    atItem lookup 3 cap ((rowSize+1)*(slotCap+1)) (k+1+k*multiplicity) p degree rootBound count fails
    dependable probability small
  refine ⟨seeds, fun t => ?_, fun t ht => ?_⟩
  · have listed : t ∈ degrees := by
      cases t <;> simp [degrees, degreeIndices, H.mem_items, H.mem_slots]
    have none := avoids (.inl t) (List.mem_append_left _ (List.mem_map_of_mem listed))
    exact of_not_not (of_decide_eq_false none)
  · have none := avoids (.inr t) (List.mem_append_right _ (List.mem_map_of_mem ht))
    exact Nat.le_of_not_gt (of_decide_eq_false none)

end
end WeakTotalColoring.Talagrand.NibbleConcentration

import WeakTotalColoringMathlib.DenseColumnLists
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [Fintype C] [Fintype U]

/-- A unit is a pair or a singleton. Different units have disjoint sources. -/
structure UnitLayout (U : Type a) (V : Type u) [DecidableEq V] where
  sources : U → Finset V
  sourceCap : ∀ u, (sources u).card ≤ 2
  disjoint : ∀ {u v}, u ≠ v → Disjoint (sources u) (sources v)

abbrev UnitTest (B : Type w) (C : Type v) := (B × C) ⊕ B
abbrev UnitMark (U : Type a) (C : Type v) := U × C

variable (G : Graph V) (blocks : B → Finset V) (missing : V → C)
variable (light : B → V → Prop) (layout : UnitLayout U V)

def exteriorWeight (T : Finset V) (x : V) : Nat :=
  if x ∉ T then (neighbors G x ∩ T).card else 0

def insideMissingRow (T : Finset V) (x : V) (c : C) : Finset V :=
  (neighbors G x ∩ T).filter (fun y => missing y = c)

theorem sum_insideMissingRow (T : Finset V) (x : V) :
    (∑ c : C, (insideMissingRow G missing T x c).card) = (neighbors G x ∩ T).card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := missing) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)

/-- Both score types depend on the fixed mark and its sources. For a
footprint, only light sources assigned the specified color contribute.
For a missing-color score, each edge is charged to the old missing
color of its endpoint inside the test block. -/
def unitWeight (test : UnitTest B C) (mark : UnitMark U C) : Nat :=
  match test with
  | .inl (b,c) =>
    if mark.2 = c then
      ∑ x ∈ layout.sources mark.1, if light b x then exteriorWeight G (blocks b) x else 0
    else 0
  | .inr b =>
    ∑ x ∈ layout.sources mark.1,
      if x ∉ blocks b then (insideMissingRow G missing (blocks b) x mark.2).card else 0

def allUnitMarks (test : UnitTest B C) : Finset (UnitMark U C) :=
  Finset.univ.filter (fun m => 0 < unitWeight G blocks missing light layout test m)

private theorem sum_sources_le (weight : V → Nat) :
    (∑ v, ∑ x ∈ layout.sources v, weight x) ≤ ∑ x ∈ G.vertices.toFinset, weight x := by
  have disjoint : (↑(Finset.univ : Finset U) : Set U).PairwiseDisjoint layout.sources := by
    intro x _ y _ different
    exact layout.disjoint different
  rw [← Finset.sum_biUnion disjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro x _
  exact List.mem_toFinset.mpr (G.mem_vertices x)

omit [Fintype C] [Fintype U] in
theorem unitWeight_footprint_le (b : B) (c : C) (mark : UnitMark U C) (cap : Nat)
    (bound : ∀ x, light b x → exteriorWeight G (blocks b) x ≤ cap) :
    unitWeight G blocks missing light layout (.inl (b,c)) mark ≤ 2*cap := by
  change (if mark.2 = c then
      ∑ x ∈ layout.sources mark.1, if light b x then exteriorWeight G (blocks b) x else 0 else 0) ≤ 2*cap
  split
  · calc
      _ ≤ ∑ _ ∈ layout.sources mark.1, cap := by
        apply Finset.sum_le_sum
        intro x _
        split
        · exact bound x ‹_›
        · exact Nat.zero_le _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right cap (layout.sourceCap mark.1)
  · exact Nat.zero_le _

omit [Fintype C] [Fintype U] in
theorem unitWeight_missing_le (b : B) (mark : UnitMark U C) (cap : Nat)
    (bound : ∀ x, (insideMissingRow G missing (blocks b) x mark.2).card ≤ cap) :
    unitWeight G blocks missing light layout (.inr b) mark ≤ 2*cap := by
  unfold unitWeight
  calc
    _ ≤ ∑ _ ∈ layout.sources mark.1, cap := by
      apply Finset.sum_le_sum
      intro x _
      split
      · exact bound x
      · exact Nat.zero_le _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right cap (layout.sourceCap mark.1)

theorem total_unitWeight_le_boundary (test : UnitTest B C) :
    (∑ m ∈ allUnitMarks G blocks missing light layout test, unitWeight G blocks missing light layout test m) ≤
      ∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks (test.elim Prod.fst id)) x := by
  have asAll : (∑ m ∈ allUnitMarks G blocks missing light layout test, unitWeight G blocks missing light layout test m) =
      ∑ m, unitWeight G blocks missing light layout test m := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m _ unsupported
    by_contra nonzero
    exact unsupported (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero nonzero⟩)
  rw [asAll, Fintype.sum_prod_type]
  cases test with
  | inl bc =>
    obtain ⟨b,c⟩ := bc
    have unitSum (v : U) :
        (∑ c' : C, unitWeight G blocks missing light layout (.inl (b,c)) (v,c')) =
          ∑ x ∈ layout.sources v, if light b x then exteriorWeight G (blocks b) x else 0 := by
      simp only [unitWeight]
      rw [Finset.sum_ite_eq']
      simp
    simp only [unitSum, Sum.elim_inl]
    refine (sum_sources_le G layout (fun x => if light b x then exteriorWeight G (blocks b) x else 0)).trans ?_
    exact Finset.sum_le_sum fun x _ => by split <;> simp
  | inr b =>
    have unitSum (v : U) :
        (∑ c : C, unitWeight G blocks missing light layout (.inr b) (v,c)) =
          ∑ x ∈ layout.sources v, exteriorWeight G (blocks b) x := by
      simp only [unitWeight]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      by_cases outside : x ∉ blocks b
      · simp only [if_pos outside, exteriorWeight, sum_insideMissingRow]
      · simp [exteriorWeight, outside]
    simp only [unitSum, Sum.elim_inr, id_eq]
    exact sum_sources_le G layout _

end
end WeakTotalColoring.DenseAssignments

import WeakTotalColoringMathlib.DenseUnitAssignment

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V]

/-- The moderate variables have a fixed block and color and choose
their source rows. The old coloring determines the head from the row. -/
structure ColumnLayout (U : Type a) (B : Type w) (C : Type v) where
  owner : U → B
  label : U → C
  unique : Function.Injective (fun u => (owner u, label u))

variable (G : Graph V) (blocks : B → Finset V) (missing : V → C)
variable (light : B → V → Prop) (layout : ColumnLayout U B C)

def columnWeight (test : UnitTest B C) (mark : U×V) : Nat :=
  if mark.2 ∈ blocks (layout.owner mark.1) then
    match test with
    | .inl (b,c) =>
      if layout.label mark.1 = c ∧ light b mark.2 then exteriorWeight G (blocks b) mark.2 else 0
    | .inr b =>
      if mark.2 ∉ blocks b then (insideMissingRow G missing (blocks b) mark.2 (layout.label mark.1)).card else 0
  else 0

theorem columnWeight_le (W : Nat)
    (lightCap : ∀ b x, light b x → exteriorWeight G (blocks b) x ≤ W)
    (missingCap : ∀ b x c, (insideMissingRow G missing (blocks b) x c).card ≤ W)
    (t : UnitTest B C) (m : U×V) : columnWeight G blocks missing light layout t m ≤ W := by
  obtain ⟨u,x⟩ := m
  by_cases included : x ∈ blocks (layout.owner u)
  · rcases t with ⟨b,c⟩ | b
    · by_cases label : layout.label u = c ∧ light b x
      · simpa [columnWeight,included,label] using lightCap b x label.2
      · simp [columnWeight,included,label]
    · by_cases outside : x ∉ blocks b
      · simpa [columnWeight,included,outside] using missingCap b x (layout.label u)
      · simp [columnWeight,included,outside]
  · simp [columnWeight,included]

omit [DecidableEq V] in
private theorem columns_share_label_unique
    (disjoint : ∀ {b c}, b ≠ c → Disjoint (blocks b) (blocks c))
    (x : V) {u v : U} (first : x ∈ blocks (layout.owner u)) (other : x ∈ blocks (layout.owner v))
    (label : layout.label u = layout.label v) : u = v := by
  have same : layout.owner u = layout.owner v := by
    by_contra different
    exact Finset.disjoint_left.mp (disjoint different) first other
  exact layout.unique (Prod.ext same label)

variable [Fintype U]

private theorem columnWeight_sum_footprint
    (disjoint : ∀ {b c}, b ≠ c → Disjoint (blocks b) (blocks c)) (b : B) (c : C) (x : V) :
    (∑ u : U, columnWeight G blocks missing light layout (.inl (b,c)) (u,x)) ≤
      exteriorWeight G (blocks b) x := by
  let hits := Finset.univ.filter (fun u => x ∈ blocks (layout.owner u) ∧ layout.label u = c ∧ light b x)
  have one : hits.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro u v hu hv
    have found := (Finset.mem_filter.mp hu).2
    have found' := (Finset.mem_filter.mp hv).2
    exact columns_share_label_unique blocks layout disjoint x found.1 found'.1 (found.2.1.trans found'.2.1.symm)
  calc
    _ = ∑ u : U, if u ∈ hits then exteriorWeight G (blocks b) x else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases localRow : x ∈ blocks (layout.owner u) <;> simp [columnWeight,hits,localRow]
    _ = hits.card * exteriorWeight G (blocks b) x := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (exteriorWeight G (blocks b) x) one

private theorem columnWeight_sum_missing
    (disjoint : ∀ {b c}, b ≠ c → Disjoint (blocks b) (blocks c)) (b : B) (x : V) :
    (∑ u : U, columnWeight G blocks missing light layout (.inr b) (u,x)) ≤
      exteriorWeight G (blocks b) x := by
  by_cases outside : x ∉ blocks b
  · let bucket (u : U) := if x ∈ blocks (layout.owner u) then
        insideMissingRow G missing (blocks b) x (layout.label u) else ∅
    have subset : Finset.univ.biUnion bucket ⊆ neighbors G x ∩ blocks b := by
      intro y hy
      obtain ⟨u,_,inBucket⟩ := Finset.mem_biUnion.mp hy
      by_cases atU : x ∈ blocks (layout.owner u)
      · rw [show bucket u = _ from if_pos atU] at inBucket
        exact (Finset.mem_filter.mp inBucket).1
      · simp [bucket,atU] at inBucket
    have apart : (↑(Finset.univ : Finset U) : Set U).PairwiseDisjoint bucket := by
      intro u _ v _ different
      apply Finset.disjoint_left.mpr
      intro y hu hv
      have atU : x ∈ blocks (layout.owner u) := by
        by_contra absent
        simp [bucket,absent] at hu
      have atV : x ∈ blocks (layout.owner v) := by
        by_contra absent
        simp [bucket,absent] at hv
      have first := (Finset.mem_filter.mp (show y ∈ insideMissingRow G missing (blocks b) x (layout.label u)
          by simpa [bucket,atU] using hu)).2
      have other := (Finset.mem_filter.mp (show y ∈ insideMissingRow G missing (blocks b) x (layout.label v)
          by simpa [bucket,atV] using hv)).2
      exact different (columns_share_label_unique blocks layout disjoint x atU atV (first.symm.trans other))
    calc
      _ = ∑ u : U, (bucket u).card := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases localRow : x ∈ blocks (layout.owner u) <;> simp [columnWeight,bucket,localRow,outside]
      _ = (Finset.univ.biUnion bucket).card := (Finset.card_biUnion apart).symm
      _ ≤ _ := by simpa [exteriorWeight,outside] using Finset.card_le_card subset
  · have zero (u : U) : columnWeight G blocks missing light layout (.inr b) (u,x) = 0 := by
      by_cases localRow : x ∈ blocks (layout.owner u) <;> simp [columnWeight,localRow,outside]
    simp [zero]

variable [Fintype V]

/-- The total moderate-column footprint or missing-color mark mass
is bounded by the actual block boundary. -/
theorem total_columnWeight_le_boundary
    (disjoint : ∀ {b c}, b ≠ c → Disjoint (blocks b) (blocks c))
    (test : UnitTest B C) :
    (∑ m ∈ optionMarks (columnWeight G blocks missing light layout) test,
      columnWeight G blocks missing light layout test m) ≤
      ∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks (test.elim Prod.fst id)) x := by
  let weight := columnWeight G blocks missing light layout
  have mass : (∑ m ∈ optionMarks weight test, weight test m) = ∑ m, weight test m := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m _ unsupported
    by_contra nonzero
    exact unsupported (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero nonzero⟩)
  change (∑ m ∈ optionMarks weight test, weight test m) ≤ _
  rw [mass, Fintype.sum_prod_type, Finset.sum_comm]
  have all : G.vertices.toFinset = (Finset.univ : Finset V) := by
    ext x
    simp [G.mem_vertices]
  rw [all]
  apply Finset.sum_le_sum
  intro x _
  cases test with
  | inl bc => exact columnWeight_sum_footprint G blocks missing light layout disjoint bc.1 bc.2 x
  | inr b => exact columnWeight_sum_missing G blocks missing light layout disjoint b x

end
end WeakTotalColoring.DenseAssignments

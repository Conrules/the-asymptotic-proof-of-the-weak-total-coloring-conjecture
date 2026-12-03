import WeakTotalColoringMathlib.DensePartialSelection
import WeakTotalColoringMathlib.DenseSelectionHeads
import WeakTotalColoringMathlib.DenseModerationRules

namespace WeakTotalColoring.DenseAssignments

open PointChoices GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w a
variable {V : Type u} {B : Type w} {U : Type a} [DecidableEq V]
variable {G : Graph V}

/-- The nonedge pairs used in a block and the prohibitions already
imposed by earlier stages. -/
structure PairLayout (G : Graph V) (B : Type w) (U : Type a) (C : Type*) where
  blocks : B → Finset V
  owner : U → B
  ends : U → V×V
  first_in : ∀ u, (ends u).1 ∈ blocks (owner u)
  other_in : ∀ u, (ends u).2 ∈ blocks (owner u)
  distinct : ∀ u, (ends u).1 ≠ (ends u).2
  nonedge : ∀ u, ¬G.Adj (ends u).1 (ends u).2
  disjoint : ∀ ⦃u v⦄, u ≠ v → Disjoint ({(ends u).1,(ends u).2}:Finset V) {(ends v).1,(ends v).2}
  blocksApart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)
  usedOrOmitted : B → Finset C
  fixedHeads : B → Finset V

namespace PairLayout

variable {D : Nat}
variable (P : PairLayout G B U (Fin (D+1)))

def sources (u : U) : Finset V := {(P.ends u).1,(P.ends u).2}

def units : UnitLayout U V where
  sources := P.sources
  sourceCap u := (Finset.card_pair (P.distinct u)).le
  disjoint := fun h => P.disjoint h

theorem sources_inside (u : U) : P.sources u ⊆ P.blocks (P.owner u) := by
  intro x hx
  have whereAt : x = (P.ends u).1 ∨ x = (P.ends u).2 := by simpa [sources] using hx
  rcases whereAt with rfl | rfl
  · exact P.first_in u
  · exact P.other_in u

theorem sources_independent (u : U) : ∀ x ∈ P.sources u, ∀ y ∈ P.sources u, ¬G.Adj x y := by
  intro x hx y hy edge
  have first : x = (P.ends u).1 ∨ x = (P.ends u).2 := by simpa [sources] using hx
  have second : y = (P.ends u).1 ∨ y = (P.ends u).2 := by simpa [sources] using hy
  rcases first with rfl | rfl <;> rcases second with rfl | rfl
  · exact G.adj_ne edge rfl
  · exact P.nonedge u edge
  · exact P.nonedge u (G.adj_symm edge)
  · exact G.adj_ne edge rfl

variable (old : EdgeColoring G (Fin (D+1))) (earlier : Selection old)
variable (lightCap initialLoss : Nat)

def heavyFor (u : U) (b : B) : Prop := ∃ x ∈ P.sources u, lightCap < exteriorWeight G (P.blocks b) x

def part (u : U) (c : Fin (D+1)) : Selection old :=
  withOldHeads old (P.sources u) c (P.sources_independent u)

def permitted (u : U) (c : Fin (D+1)) : Prop :=
  c ∉ P.usedOrOmitted (P.owner u) ∧
    (∀ x ∈ P.sources u, ∃ z ∈ P.blocks (P.owner u), z ∉ P.fixedHeads (P.owner u) ∧ old.HeadCell x c z) ∧
    ∀ b, P.heavyFor lightCap u b →
      c ∉ initiallyModerate old (P.blocks b) initialLoss ∪ heavyLabels earlier (P.blocks b) lightCap

def plan : SelectionPlan old U (Fin (D+1)) where
  part := P.part old
  admissible := P.permitted old earlier lightCap initialLoss
  separate u c v d := (P.owner u = P.owner v ∨
    ∃ b, P.heavyFor lightCap u b ∧ P.heavyFor lightCap v b) → c ≠ d
  separate_symm h condition eq := h
    (condition.elim (fun same => .inl same.symm) (fun ⟨b,one,two⟩ => .inr ⟨b,two,one⟩)) eq.symm

theorem permitted_hasHeads {u : U} {c : Fin (D+1)} (ok : P.permitted old earlier lightCap initialLoss u c) :
    hasHeads old (P.sources u) c := by
  intro x hx
  obtain ⟨z,_,_,hr⟩ := ok.2.1 x hx
  exact ⟨z,hr⟩

theorem part_color {u : U} {c : Fin (D+1)} (ok : P.permitted old earlier lightCap initialLoss u c)
    (x : V) (d : Fin (D+1)) :
    (P.part old u c).colors.color x = some d ↔ x ∈ P.sources u ∧ c=d :=
  withOldHeads_color old (P.sources u) c (P.sources_independent u)
    (P.permitted_hasHeads old earlier lightCap initialLoss ok) x d

theorem part_arc {u : U} {c : Fin (D+1)} (ok : P.permitted old earlier lightCap initialLoss u c) (x z : V) :
    (P.part old u c).HasArc x z ↔ x ∈ P.sources u ∧ old.HeadCell x c z :=
  withOldHeads_arc old (P.sources u) c (P.sources_independent u)
    (P.permitted_hasHeads old earlier lightCap initialLoss ok) x z

theorem part_head_inside {u : U} {c : Fin (D+1)} (ok : P.permitted old earlier lightCap initialLoss u c)
    {x z : V} (arc : (P.part old u c).HasArc x z) : z ∈ P.blocks (P.owner u) := by
  obtain ⟨source,actual⟩ := (P.part_arc old earlier lightCap initialLoss ok x z).mp arc
  obtain ⟨h,inside,_,cell⟩ := ok.2.1 x source
  exact old.headCell_unique_head cell actual ▸ inside

end PairLayout
end
end WeakTotalColoring.DenseAssignments

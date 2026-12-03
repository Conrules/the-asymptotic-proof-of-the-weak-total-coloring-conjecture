import WeakTotalColoringMathlib.NeutralMissingCounts
import WeakTotalColoringMathlib.DensePairStage
import WeakTotalColoringMathlib.DenseModerateColumns

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection
open scoped Classical BigOperators
noncomputable section

universe u v w a t
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a} {X : Type t}
variable [DecidableEq V] [Fintype U] {G : Graph V} {old : EdgeColoring G C}

namespace SelectionPlan

/-- Sum a vertex-color score over the disjoint source sets of the
selected local assignments. -/
theorem chosenColorSum_eq (plan : SelectionPlan old U X) (earlier : Selection old)
    {s : U → Option X} (valid : plan.Valid earlier s)
    (sources : U → X → Finset V) (color : U → X → C)
    (labels : ∀ u a, s u = some a → ∀ x c,
      (plan.part u a).colors.color x = some c ↔ x ∈ sources u a ∧ color u a = c)
    (weight : V → C → Nat) :
    (∑ x ∈ G.vertices.toFinset, ((plan.chosen earlier valid).colors.color x).elim 0 (weight x)) =
      ∑ u, (s u).elim 0 (fun a => ∑ x ∈ sources u a, weight x (color u a)) := by
  let sites (u : U) := (s u).elim ∅ (sources u)
  let assigned := plan.chosen earlier valid
  let score (x : V) := (assigned.colors.color x).elim 0 (weight x)
  have active {u : U} {a : X} (choice : s u = some a) : sites u = sources u a := by simp [sites, choice]
  have disjoint : (↑(Finset.univ : Finset U) : Set U).PairwiseDisjoint sites := by
    intro u _ v _ different
    apply Finset.disjoint_left.mpr
    intro x hu hv
    cases eu : s u with
    | none => simp [sites, eu] at hu
    | some a =>
      cases ev : s v with
      | none => simp [sites, ev] at hv
      | some b =>
        rw [active eu] at hu
        rw [active ev] at hv
        have ux := (labels u a eu x (color u a)).mpr ⟨hu,rfl⟩
        have vx := (labels v b ev x (color v b)).mpr ⟨hv,rfl⟩
        exact (valid.pairwise different eu ev).1.disjoint ⟨_,ux⟩ ⟨_,vx⟩
  have cover : Finset.univ.biUnion sites ⊆ G.vertices.toFinset :=
    fun x _ => List.mem_toFinset.mpr (G.mem_vertices x)
  have zero (x : V) (_ : x ∈ G.vertices.toFinset) (notCovered : x ∉ Finset.univ.biUnion sites) : score x = 0 := by
    have noColor : assigned.colors.color x = none := by
      cases label : assigned.colors.color x with
      | none => rfl
      | some c =>
        obtain ⟨u,a,choice,found⟩ := (plan.chosen_color earlier valid x c).mp label
        have hx : x ∈ sites u := (active choice).symm ▸ ((labels u a choice x c).mp found).1
        exact False.elim (notCovered (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hx⟩))
    simp [score, noColor]
  change (∑ x ∈ G.vertices.toFinset, score x) = _
  rw [← Finset.sum_subset cover zero, Finset.sum_biUnion disjoint]
  apply Finset.sum_congr rfl
  intro u _
  cases h : s u with
  | none => simp [sites, h]
  | some a =>
    simp only [active h, Option.elim_some]
    apply Finset.sum_congr rfl
    intro x hx
    have pick := (labels u a h x (color u a)).mpr ⟨hx,rfl⟩
    have assignedColor := (plan.chosen_color earlier valid x (color u a)).mpr ⟨u,a,h,pick⟩
    simp only [score, assigned, assignedColor, Option.elim_some]

/-- A replay score accounts for the actual exterior missing-color
incidences of the union of its selected local assignments. -/
theorem priorMissingScore_eq (plan : SelectionPlan old U X) (earlier : Selection old)
    {s : U → Option X} (valid : plan.Valid earlier s)
    (sources : U → X → Finset V) (color : U → X → C)
    (labels : ∀ u a, s u = some a → ∀ x c,
      (plan.part u a).colors.color x = some c ↔ x ∈ sources u a ∧ color u a = c)
    (missing : V → C) (T : Finset V) :
    priorExteriorMissingScore missing (plan.chosen earlier valid) T =
      ∑ u, (s u).elim 0 (fun a =>
        ∑ x ∈ sources u a, if x ∉ T then (insideMissingRow G missing T x (color u a)).card else 0) := by
  let weight (x : V) (c : C) := if x ∉ T then (insideMissingRow G missing T x c).card else 0
  have sum := plan.chosenColorSum_eq earlier valid sources color labels weight
  rw [← sum]
  unfold priorExteriorMissingScore
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∉ T <;> cases (plan.chosen earlier valid).colors.color x <;>
    simp [weight, h]

end SelectionPlan

namespace PairLayout

variable {D : Nat} (P : PairLayout G B U (Fin (D+1))) (oldD : EdgeColoring G (Fin (D+1)))
variable (earlier : Selection oldD) (lightCap initialLoss : Nat)
variable {s : U → Option (Fin (D+1))}

theorem chosen_priorMissingScore_eq (valid : (P.plan oldD earlier lightCap initialLoss).Valid earlier s)
    (missing : V → Fin (D+1)) (light : B → V → Prop) (b : B) :
    priorExteriorMissingScore missing ((P.plan oldD earlier lightCap initialLoss).chosen earlier valid) (P.blocks b) =
      optionScore (unitWeight G P.blocks missing light P.units) s (.inr b) := by
  have exactScore := (P.plan oldD earlier lightCap initialLoss).priorMissingScore_eq earlier valid
    (fun u _ => P.sources u) (fun _ c => c)
    (fun u c choice => P.part_color oldD earlier lightCap initialLoss (valid.allowed u c choice).1)
    missing (P.blocks b)
  exact exactScore

end PairLayout

namespace ModerateLayout

variable (m : ModerateLayout U B V C) (earlier : Selection old) {s : U → Option V}

theorem chosen_priorMissingScore_eq (valid : (m.plan old).Valid earlier s)
    (missing : V → C) (light : B → V → Prop) (b : B) :
    priorExteriorMissingScore missing ((m.plan old).chosen earlier valid) (m.blocks b) =
      optionScore (columnWeight G m.blocks missing light m.columns) s (.inr b) := by
  rw [(m.plan old).priorMissingScore_eq earlier valid (fun _ x => {x}) (fun u _ => m.color u) (by
    intro u a choice x c
    change (m.part old u a).colors.color x = some c ↔ x ∈ ({a} : Finset V) ∧ m.color u = c
    simpa only [Finset.mem_singleton] using m.part_color (valid.allowed u a choice).1 x c) missing (m.blocks b)]
  unfold optionScore
  apply Finset.sum_congr rfl
  intro u _
  cases choice : s u with
  | none => rfl
  | some x =>
    have atOwner := m.rowsInside (m.owner u) (valid.allowed u x choice).1.1
    simp only [Option.elim_some, Finset.sum_singleton, columnWeight, if_pos atOwner, ModerateLayout.color]

end ModerateLayout
end
end WeakTotalColoring.DenseAssignments

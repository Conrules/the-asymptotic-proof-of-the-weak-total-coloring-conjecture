import WeakTotalColoringMathlib.NeutralReplayScores

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] {G : Graph V} {old : EdgeColoring G C}

/-- The earlier colors' footprint restricted to light exterior
vertices. -/
def selectionLightScore (selection : Selection old) (T : Finset V) (light : V → Prop) (c : C) : Nat :=
  ∑ x ∈ G.vertices.toFinset, (selection.colors.color x).elim 0
    (fun label => if label = c ∧ light x then exteriorWeight G T x else 0)

theorem selectionLightScore_merge {first next : Selection old}
    (ok : first.Compatibility next) (T : Finset V) (light : V → Prop) (c : C) :
    selectionLightScore (first.merge next ok) T light c =
      selectionLightScore first T light c + selectionLightScore next T light c := by
  unfold selectionLightScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change ((first.colors.color x).or (next.colors.color x)).elim _ _ = _
  cases p : first.colors.color x with
  | none => simp only [Option.none_or, Option.elim_none, zero_add]
  | some a =>
    have empty : next.colors.color x = none := by
      cases q : next.colors.color x with
      | none => rfl
      | some b => exact False.elim (ok.disjoint ⟨a,p⟩ ⟨b,q⟩)
    simp only [empty, Option.some_or, Option.elim_some, Option.elim_none, add_zero]

/-- On a surviving column all prior exterior sources of its color are
light, so the light score accounts for its entire exterior loss. -/
theorem exteriorColorSources_score_eq_light [DecidableEq C] (selection : Selection old)
    (T : Finset V) (light : V → Prop) (c : C)
    (allLight : ∀ x, x ∉ T → selection.colors.color x = some c → light x) :
    (∑ x ∈ exteriorColorSources selection T c, (neighbors G x ∩ T).card) =
      selectionLightScore selection T light c := by
  unfold exteriorColorSources selectionLightScore
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases color : selection.colors.color x with
  | none => simp
  | some label =>
    by_cases outside : x ∉ T
    · by_cases same : label = c
      · subst label
        have lit := allLight x outside color
        simp [outside, lit, exteriorWeight]
      · simp [outside, same]
    · simp [outside, exteriorWeight]

theorem lightScore_le_exteriorColorSources [DecidableEq C] (selection : Selection old)
    (T : Finset V) (light : V → Prop) (c : C) :
    selectionLightScore selection T light c ≤
      ∑ x ∈ exteriorColorSources selection T c, (neighbors G x ∩ T).card := by
  unfold exteriorColorSources selectionLightScore
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  cases selection.colors.color x with
  | none => simp
  | some label =>
    by_cases outside : x ∉ T
    · by_cases same : label = c
      · subst label
        by_cases lit : light x <;> simp [outside, lit, exteriorWeight]
      · simp [outside, same]
    · simp [outside, exteriorWeight]

variable [Fintype U]

namespace PairLayout

variable {D : Nat} (P : PairLayout G B U (Fin (D+1))) (oldD : EdgeColoring G (Fin (D+1)))
variable (earlier : Selection oldD) (lightCap initialLoss : Nat)
variable {s : U → Option (Fin (D+1))}

theorem chosen_lightFootprintScore_eq (valid : (P.plan oldD earlier lightCap initialLoss).Valid earlier s)
    (missing : V → Fin (D+1)) (light : B → V → Prop) (b : B) (c : Fin (D+1)) :
    selectionLightScore ((P.plan oldD earlier lightCap initialLoss).chosen earlier valid) (P.blocks b) (light b) c =
      optionScore (unitWeight G P.blocks missing light P.units) s (.inl (b,c)) := by
  unfold selectionLightScore
  rw [(P.plan oldD earlier lightCap initialLoss).chosenColorSum_eq earlier valid
    (fun u _ => P.sources u) (fun _ c => c)
    (fun u c choice => P.part_color oldD earlier lightCap initialLoss (valid.allowed u c choice).1)]
  unfold optionScore
  apply Finset.sum_congr rfl
  intro u _
  cases h : s u with
  | none => rfl
  | some label =>
    by_cases same : label = c
    · simp [unitWeight, PairLayout.units, same]
    · simp [unitWeight, PairLayout.units, same]

end PairLayout

namespace ModerateLayout

variable (m : ModerateLayout U B V C) (earlier : Selection old) {s : U → Option V}

theorem chosen_lightFootprintScore_eq (valid : (m.plan old).Valid earlier s)
    (missing : V → C) (light : B → V → Prop) (b : B) (c : C) :
    selectionLightScore ((m.plan old).chosen earlier valid) (m.blocks b) (light b) c =
      optionScore (columnWeight G m.blocks missing light m.columns) s (.inl (b,c)) := by
  unfold selectionLightScore
  rw [(m.plan old).chosenColorSum_eq earlier valid (fun _ x => {x}) (fun u _ => m.color u) (by
    intro u a choice x c
    change (m.part old u a).colors.color x = some c ↔ x ∈ ({a} : Finset V) ∧ m.color u = c
    simpa only [Finset.mem_singleton] using m.part_color (valid.allowed u a choice).1 x c)]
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

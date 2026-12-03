import WeakTotalColoringMathlib.NeutralEligibility
import WeakTotalColoringMathlib.DenseStageData
import WeakTotalColoringMathlib.DenseBlockMissingColors
import WeakTotalColoringMathlib.GraphDegreeWithin

namespace WeakTotalColoring.NeutralSelection

open GraphFinsets DenseAssignments CoordinateKempeMixing PointChoices
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [DecidableEq V]
variable {G : Graph V} {old : EdgeColoring G C}

theorem degreeWithin_toList_eq (T : Finset V) (x : V) :
    G.degreeWithin T.toList x = (neighbors G x ∩ T).card :=
  degreeWithin_finset_toList G T x

section
variable [DecidableEq C] (chosen : Selection old)

def exteriorColorSources (T : Finset V) (c : C) : Finset V :=
  G.vertices.toFinset.filter (fun x => x ∉ T ∧ chosen.colors.color x = some c)

/-- Each newly forbidden color can be charged to an exterior neighbor
with that color. -/
theorem neutral_forbidden_row_le (T : Finset V) (colors : Finset C) (x : V)
    (interior : ∀ y ∈ T, ∀ c ∈ colors, chosen.colors.color y ≠ some c) :
    (colors.filter (fun c => ¬ allowedBy chosen x c)).card ≤ (neighbors G x \ T).card := by
  let ext := neighbors G x \ T
  let labels := ext.biUnion (fun y => (chosen.colors.color y).toList.toFinset)
  have subset : colors.filter (fun c => ¬ allowedBy chosen x c) ⊆ labels := by
    intro c hc
    obtain ⟨listed, forbidden⟩ := Finset.mem_filter.mp hc
    unfold allowedBy at forbidden
    push Not at forbidden
    obtain ⟨y, edge, label⟩ := forbidden
    have out : y ∉ T := fun hy => interior y hy c listed label
    have atExt : y ∈ ext := Finset.mem_sdiff.mpr ⟨(mem_neighbors G x y).mpr (G.adj_symm edge),out⟩
    exact Finset.mem_biUnion.mpr ⟨y,atExt,by simp [label]⟩
  have count := Finset.card_biUnion_le_card_mul ext (fun y => (chosen.colors.color y).toList.toFinset) 1
    (by intro y _; cases chosen.colors.color y <;> simp)
  exact (Finset.card_le_card subset).trans (by simpa only [Nat.mul_one] using count)

/-- Each newly forbidden row in a column can be charged to an edge
from an exterior source of that color. -/
theorem neutral_forbidden_column_le (T rows : Finset V) (c : C) (inside : rows ⊆ T)
    (interior : ∀ y ∈ T, chosen.colors.color y ≠ some c) :
    (rows.filter (fun x => ¬ allowedBy chosen x c)).card ≤
      ∑ y ∈ exteriorColorSources chosen T c, (neighbors G y ∩ T).card := by
  let affected := (exteriorColorSources chosen T c).biUnion fun y => neighbors G y ∩ T
  have subset : rows.filter (fun x => ¬ allowedBy chosen x c) ⊆ affected := by
    intro x hx
    obtain ⟨row, blocked⟩ := Finset.mem_filter.mp hx
    unfold allowedBy at blocked
    push Not at blocked
    obtain ⟨y, edge, label⟩ := blocked
    have out : y ∉ T := fun hy => interior y hy label
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices y),out,label⟩,
      Finset.mem_inter.mpr ⟨(mem_neighbors G y x).mpr edge,inside row⟩⟩
  exact (Finset.card_le_card subset).trans Finset.card_biUnion_le

end

section
variable {D : Nat} [Fintype V] (oldD : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
variable (owner : V → B) (eligible : Finset V) (bits : Bits V)

local notation "missing" => oldD.missingColor regular
local notation "neutral" => pointSelection oldD missing owner eligible (oldD.missingColor_isMissing regular) bits

theorem neutral_exterior_footprint_le (T : Finset V) (light : Nat) (c : Fin (D+1))
    (lightOfEligible : ∀ y ∈ eligible, y ∉ T → (neighbors G y ∩ T).card < light) :
    (∑ y ∈ exteriorColorSources neutral T c, (neighbors G y ∩ T).card) ≤
      lightMissingFootprint oldD regular T.toList light c := by
  unfold lightMissingFootprint
  rw [← List.sum_toFinset _ G.vertices_nodup]
  rw [exteriorColorSources, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y _
  split
  · rename_i selected
    obtain ⟨kept, color⟩ := (pointSelection_color_iff oldD missing owner eligible
      (oldD.missingColor_isMissing regular) bits y c).mp selected.2
    have avail := ((kept_eq_true G missing owner eligible).mp kept).1
    have lightAt := lightOfEligible y avail selected.1
    have outside : y ∉ T.toList := fun hit => selected.1 (Finset.mem_toList.mp hit)
    have dl := degreeWithin_toList_eq (G := G) T y
    simp [color, lightBoundaryWeight, outside, dl, lightAt]
  · exact Nat.zero_le _

end

variable (blocks : B → Finset V) (owner : V → B) (eligible : Finset V)

/-- The remaining vertices are light for all exterior blocks if their
own-block exterior degree is below the light cutoff. -/
theorem light_for_exterior_blocks (light : Nat)
    (disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (own : ∀ x ∈ eligible, x ∈ blocks (owner x))
    (small : ∀ x ∈ eligible, (neighbors G x \ blocks (owner x)).card < light)
    (b : B) (x : V) (available : x ∈ eligible) (outside : x ∉ blocks b) :
    (neighbors G x ∩ blocks b).card < light := by
  have different : b ≠ owner x := fun eq => outside (eq ▸ own x available)
  have contained : neighbors G x ∩ blocks b ⊆ neighbors G x \ blocks (owner x) := by
    intro y hy
    obtain ⟨neighbor, atBlock⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_sdiff.mpr ⟨neighbor,fun elsewhere =>
      Finset.disjoint_left.mp (disjoint different) atBlock elsewhere⟩
  exact (Finset.card_le_card contained).trans_lt (small x available)

end
end WeakTotalColoring.NeutralSelection

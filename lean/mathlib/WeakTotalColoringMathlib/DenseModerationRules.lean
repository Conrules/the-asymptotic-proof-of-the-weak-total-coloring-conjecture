import WeakTotalColoringMathlib.ComplementNarrowLayout
import WeakTotalColoringMathlib.DenseBoundary
import WeakTotalColoring.PointChoices

namespace WeakTotalColoring.DenseAssignments

open ComplementMatching GraphFinsets PointChoices
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C] {G : Graph V}
variable (old : EdgeColoring G C)

omit [DecidableEq C] in
/-- A raw position has an internal old head whenever its color
is present at the row. -/
theorem raw_column_loses_only_missing (T rows : Finset V) (c : C) :
    (columnRows old T rows c).card ≤ (rawColumn old T rows c).card +
      (rows.filter (fun x => old.IsMissing x c)).card := by
  let allowed := rawColumn old T rows c
  let absent := rows.filter (fun x => old.IsMissing x c)
  have included : columnRows old T rows c ⊆ allowed.image Prod.fst ∪ absent := by
    intro x hx
    obtain ⟨row,raw⟩ := Finset.mem_filter.mp hx
    by_cases missing : old.IsMissing x c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨row,missing⟩)
    · obtain ⟨z,edge,label,_⟩ := old.unique_neighbor_of_not_missing missing
      have cell : old.HeadCell x c z := ⟨edge,label⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(x,z),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨row,raw z cell⟩,cell⟩,rfl⟩)
  exact (Finset.card_le_card included).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

theorem raw_column_after_rows (T rows : Finset V) (c : C) :
    (columnRows old T T c).card ≤ (rawColumn old T rows c).card +
      (rows.filter (fun x => old.IsMissing x c)).card + (T \ rows).card := by
  have included : columnRows old T T c ⊆ columnRows old T rows c ∪ (T \ rows) := by
    intro x hx
    obtain ⟨inBlock,raw⟩ := Finset.mem_filter.mp hx
    by_cases row : x ∈ rows
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨row,raw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inBlock,row⟩)
  exact (Finset.card_le_card included).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (raw_column_loses_only_missing old T rows c) _))

variable [Fintype C]

def initiallyModerate (T : Finset V) (loss : Nat) : Finset C :=
  Finset.univ.filter (fun c => loss < T.card-(columnRows old T T c).card)

theorem initiallyModerate_card_mul_le (T : Finset V) (loss : Nat) :
    (initiallyModerate old T loss).card*(loss+1) ≤ ∑ x ∈ T, (neighbors G x \ T).card := by
  calc
    _ = ∑ _ ∈ initiallyModerate old T loss, (loss+1) := by simp
    _ ≤ ∑ c ∈ initiallyModerate old T loss, (T.card-(columnRows old T T c).card) :=
      Finset.sum_le_sum (fun c h => (Finset.mem_filter.mp h).2)
    _ ≤ _ := column_deficits_sum_le_boundary old T _

def heavyLabels {old : EdgeColoring G C} (selection : Selection old) (T : Finset V) (lightCap : Nat) : Finset C :=
  (heavyVertices G T lightCap).biUnion (fun x => (selection.colors.color x).toList.toFinset)

omit [Fintype C] in
theorem heavyLabels_card_le (selection : Selection old) (T : Finset V) (lightCap : Nat) :
    (heavyLabels selection T lightCap).card ≤ (heavyVertices G T lightCap).card := by
  unfold heavyLabels
  have h := Finset.card_biUnion_le_card_mul (heavyVertices G T lightCap)
    (fun x => (selection.colors.color x).toList.toFinset) 1 (fun x _ => by
      cases label : selection.colors.color x <;> simp [label])
  simpa using h

def moderateColors (selection : Selection old) (T : Finset V) (loss lightCap : Nat) : Finset C :=
  initiallyModerate old T loss ∪ heavyLabels selection T lightCap

theorem wide_of_not_moderate (selection : Selection old) (T : Finset V) (loss lightCap : Nat)
    (c : C) (wide : c ∉ moderateColors old selection T loss lightCap) :
    T.card ≤ (columnRows old T T c).card+loss := by
  have h : ¬ loss < T.card-(columnRows old T T c).card := fun excess =>
    wide (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,excess⟩))
  omega

theorem light_of_not_moderate (selection : Selection old) (T : Finset V) (loss lightCap : Nat)
    (c : C) (wide : c ∉ moderateColors old selection T loss lightCap) {x : V}
    (label : selection.colors.color x = some c) : exteriorWeight G T x ≤ lightCap := by
  apply Nat.le_of_not_gt
  intro heavy
  have atBlock : x ∈ heavyVertices G T lightCap :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices x),heavy⟩
  exact wide (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,atBlock,by simp [label]⟩))

end
end WeakTotalColoring.DenseAssignments

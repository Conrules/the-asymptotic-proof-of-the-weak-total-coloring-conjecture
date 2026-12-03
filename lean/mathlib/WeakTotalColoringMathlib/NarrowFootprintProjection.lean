import WeakTotalColoringMathlib.NarrowFootprintGeometry

namespace WeakTotalColoring.NarrowCells.Layout.Result

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [Fintype B] {old : EdgeColoring G C}
    {L : Layout B V C} {early : Selection old} (result : L.Result old early)

theorem selection_color_at (j : L.Slot) :
    result.selection.colors.color (result.choice j).1 = some (result.choice j).2 :=
  (result.selection_color _ _).mpr ⟨j,rfl,rfl⟩

theorem selection_head_inside (x y : V) (arc : result.selection.HasArc x y) :
    ∃ b, x ∈ L.block b ∧ y ∈ L.block b := by
  obtain ⟨j,hx,hy⟩ := (result.selection_head x y).mp arc
  exact ⟨j.1,hx ▸ result.endpoints_in j (row_mem_endpoints old _),
    result.endpoints_in j ((mem_endpoints old _ _).mpr (.inr hy))⟩

/-- The erased edge of a narrow assignment uses a row that is not
itself the head of any narrow assignment. -/
theorem no_head_at_chosen_row (j : L.Slot) (x : V) :
    ¬ result.selection.HasArc x (result.choice j).1 := by
  intro h
  obtain ⟨k,_,head_k⟩ := (result.selection_head _ _).mp h
  by_cases same : j = k
  · subst k
    have edge := ((head_eq_some old _ _).mp head_k).1
    simp [Graph.Adj,G.loopless] at edge
  · exact Finset.disjoint_left.mp (result.endpoints_disjoint same)
      (row_mem_endpoints old _) ((mem_endpoints old _ _).mpr (.inr head_k))

theorem exists_cut : ∃ bit : V → Bool, result.selection.Crosses bit := by
  let bit (x : V) := decide (∃ y, result.selection.HasArc y x)
  refine ⟨bit,?_⟩
  intro x y arc
  obtain ⟨j,hj,_⟩ := (result.selection_head x y).mp arc
  have no : ¬ ∃ z, result.selection.HasArc z x := by
    rintro ⟨z,hz⟩
    exact result.no_head_at_chosen_row j z (hj.symm ▸ hz)
  have yes : bit y = true := decide_eq_true ⟨x,arc⟩
  have notSource : bit x = false := decide_eq_false no
  rw [yes,notSource]
  decide

/-- The light score from the narrow outcome equals the ordinary exterior
footprint of its actual partial vertex coloring. -/
theorem lightFootprint_eq_selectedScore (missing : V → C) (b : B) (c : C) :
    (∑ x ∈ G.vertices.toFinset.filter (fun x => x ∉ L.block b ∧ result.selection.colors.color x = some c),
      (neighbors G x ∩ L.block b).card) =
      L.selectedScore old early missing (.lightFootprint b c) result := by
  let row (j : L.Slot) := (result.choice j).1
  let kept := (Finset.univ : Finset L.Slot).filter
    (fun j => row j ∉ L.block b ∧ (result.choice j).2 = c)
  have hEq : G.vertices.toFinset.filter (fun x => x ∉ L.block b ∧ result.selection.colors.color x = some c) =
      kept.image row := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,outside,hasColor⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hr,cl⟩ := (result.selection_color x c).mp hasColor
      have hOutside : row j ∉ L.block b := by
        change (result.choice j).1 ∉ L.block b
        rwa [hr]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOutside,cl⟩,hr⟩
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_,outside,cl⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices _),outside,
        (result.selection_color _ _).mpr ⟨j,rfl,cl⟩⟩
  rw [hEq,Finset.sum_image result.row_injective.injOn,Finset.sum_filter]
  unfold selectedScore
  simp only [cellScore]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (result.choice j).1 ∉ L.block b ∧ (result.choice j).2 = c
  · have yes : row j ∉ L.block b ∧ (result.choice j).2 = c := h
    rw [if_pos yes]
  · have no : ¬(row j ∉ L.block b ∧ (result.choice j).2 = c) := h
    rw [if_neg no]

def missingFootprint (missing : V → C) (b : B) : ℕ :=
  ∑ x ∈ G.vertices.toFinset, match result.selection.colors.color x with
    | none => 0
    | some c => if x ∉ L.block b then ((neighbors G x ∩ L.block b).filter (fun y => missing y = c)).card else 0

theorem missingFootprint_eq_selectedScore (missing : V → C) (b : B) :
    result.missingFootprint missing b = L.selectedScore old early missing (.missingFootprint b) result := by
  let row (j : L.Slot) := (result.choice j).1
  let chosen := (Finset.univ : Finset L.Slot).image row
  let score (x : V) := match result.selection.colors.color x with
    | none => 0
    | some c => if x ∉ L.block b then ((neighbors G x ∩ L.block b).filter (fun y => missing y = c)).card else 0
  have hSub : chosen ⊆ G.vertices.toFinset := fun x _ => List.mem_toFinset.mpr (G.mem_vertices x)
  have hZero (x : V) (_ : x ∈ G.vertices.toFinset) (notChosen : x ∉ chosen) : score x = 0 := by
    cases h : result.selection.colors.color x with
    | none => simp [score,h]
    | some c =>
      obtain ⟨j,hj,_⟩ := (result.selection_color x c).mp h
      exact (notChosen (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)).elim
  calc
    _ = ∑ x ∈ chosen, score x := (Finset.sum_subset hSub hZero).symm
    _ = ∑ j : L.Slot, score (row j) := Finset.sum_image result.row_injective.injOn
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [score,row,result.selection_color_at]
      rfl

end
end WeakTotalColoring.NarrowCells.Layout.Result

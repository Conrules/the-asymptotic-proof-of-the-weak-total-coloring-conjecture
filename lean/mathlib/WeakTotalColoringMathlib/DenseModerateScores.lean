import WeakTotalColoringMathlib.DenseModerateCandidates

namespace WeakTotalColoring.DenseAssignments.ModerateLayout

open PointChoices GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [DecidableEq C] [Fintype U]
variable {G : Graph V} {old : EdgeColoring G C}
variable (m : ModerateLayout U B V C)

def exteriorScore (selection : Selection old) (b : B) (c : C) : Nat :=
  ∑ x ∈ G.vertices.toFinset.filter (fun x => x ∉ m.blocks b ∧ selection.colors.color x = some c),
    (neighbors G x ∩ m.blocks b).card

omit [Fintype U] in
theorem exteriorScore_as_indicators (selection : Selection old) (b : B) (c : C) :
    m.exteriorScore selection b c =
      ∑ x ∈ G.vertices.toFinset, if selection.colors.color x = some c then exteriorWeight G (m.blocks b) x else 0 := by
  unfold exteriorScore
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : selection.colors.color x = some c <;> by_cases out : x ∉ m.blocks b <;>
    simp [h,out,exteriorWeight]

variable (earlier : Selection old) {s : U → Option V} (valid : (m.plan old).Valid earlier s)

theorem merge_exteriorScore_le (b : B) (c : C) :
    m.exteriorScore ((m.plan old).merge earlier valid) b c ≤
      m.exteriorScore earlier b c + m.exteriorScore ((m.plan old).chosen earlier valid) b c := by
  simp only [exteriorScore_as_indicators,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have merge := (m.plan old).merge_color earlier valid x c
  have chosen := (m.plan old).chosen_color earlier valid x c
  by_cases first : earlier.colors.color x = some c
  · have hit := merge.mpr (.inl first)
    by_cases other : ((m.plan old).chosen earlier valid).colors.color x = some c <;> simp [hit,first,other]
  · by_cases other : ((m.plan old).chosen earlier valid).colors.color x = some c
    · have hit := merge.mpr (.inr (chosen.mp other))
      simp [hit,first,other]
    · have absent : ((m.plan old).merge earlier valid).colors.color x ≠ some c :=
        fun h => (merge.mp h).elim first (fun h' => other (chosen.mpr h'))
      simp [absent,first,other]

/-- The physical exterior colors installed by the moderate columns
have exactly the footprint used by the entropy replay. -/
theorem chosen_exteriorScore_eq (missing : V → C) (light : B → V → Prop)
    (lots : ∀ u x, x ∈ m.rows (m.owner u) → ∀ b, x ∉ m.blocks b → light b x)
    (b : B) (c : C) :
    m.exteriorScore ((m.plan old).chosen earlier valid) b c =
      optionScore (columnWeight G m.blocks missing light m.columns) s (.inl (b,c)) := by
  let plan := m.plan old
  let picked (u : U) := (s u).toList.toFinset
  let covered := Finset.univ.biUnion picked
  let w (x : V) := if (plan.chosen earlier valid).colors.color x = some c then exteriorWeight G (m.blocks b) x else 0
  have has (u : U) (x : V) : x ∈ picked u ↔ s u = some x := by
    cases e : s u <;> simp [picked,e,eq_comm]
  have separate : (↑(Finset.univ : Finset U) : Set U).PairwiseDisjoint picked := by
    intro u _ v _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have one := (has u x).mp hx
    have other := (has v x).mp hy
    have localOne := (valid.allowed u x one).1
    have localOther := (valid.allowed v x other).1
    exact (valid.pairwise ne one other).1.disjoint
      ⟨m.color u,(m.part_color localOne _ _).mpr ⟨rfl,rfl⟩⟩
      ⟨m.color v,(m.part_color localOther _ _).mpr ⟨rfl,rfl⟩⟩
  have subset : covered ⊆ G.vertices.toFinset := fun x _ => List.mem_toFinset.mpr (G.mem_vertices x)
  have zero (x : V) (_ : x ∈ G.vertices.toFinset) (absent : x ∉ covered) : w x=0 := by
    have noColor : (plan.chosen earlier valid).colors.color x ≠ some c := by
      intro colored
      obtain ⟨u,y,assign,chosen⟩ := (plan.chosen_color earlier valid x c).mp colored
      have row := ((m.part_color (valid.allowed u y assign).1 x c).mp chosen).1
      exact absent (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,(has u x).mpr (row.symm ▸ assign)⟩)
    simp [w,noColor]
  rw [exteriorScore_as_indicators]
  change (∑ x ∈ G.vertices.toFinset, w x) = _
  rw [← Finset.sum_subset subset zero,Finset.sum_biUnion separate]
  unfold optionScore
  apply Finset.sum_congr rfl
  intro u _
  cases assign : s u with
  | none => simp [picked,assign]
  | some x =>
    have localRow := (valid.allowed u x assign).1
    have inBlock := m.rowsInside _ localRow.1
    have chosen : (plan.chosen earlier valid).colors.color x = some (m.color u) :=
      (plan.chosen_color earlier valid x _).mpr
        ⟨u,x,assign,(m.part_color localRow _ _).mpr ⟨rfl,rfl⟩⟩
    have singleton : picked u = {x} := by simp [picked,assign]
    rw [singleton,Finset.sum_singleton]
    by_cases label : m.color u=c
    · by_cases outside : x ∉ m.blocks b
      · have isLight := lots u x localRow.1 b outside
        simp [w,chosen,label,columnWeight,inBlock,isLight,ModerateLayout.color]
      · simp [w,chosen,label,columnWeight,inBlock,exteriorWeight,outside]
    · simp [w,chosen,label,columnWeight,ModerateLayout.color]

end
end WeakTotalColoring.DenseAssignments.ModerateLayout

import WeakTotalColoringMathlib.SelectionFamilies
import WeakTotalColoringMathlib.DenseUnitAssignment

namespace WeakTotalColoring.DenseAssignments

open PointChoices
open scoped Classical
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {U : Type w} {X : Type a}
variable {G : Graph V} {old : EdgeColoring G C}

/-- Pair and moderate-column states consist of certified local
selections, with their additional within-block restrictions. -/
structure SelectionPlan (old : EdgeColoring G C) (U : Type w) (X : Type a) where
  part : U → X → Selection old
  admissible : U → X → Prop
  separate : U → X → U → X → Prop
  separate_symm : ∀ {u x v y}, separate u x v y → separate v y u x

namespace SelectionPlan

variable (plan : SelectionPlan old U X) (earlier : Selection old)

structure Valid (s : U → Option X) : Prop where
  allowed : ∀ u x, s u = some x → plan.admissible u x ∧ earlier.Compatibility (plan.part u x)
  pairwise : ∀ {u v x y}, u ≠ v → s u = some x → s v = some y →
    (plan.part u x).Compatibility (plan.part v y) ∧ plan.separate u x v y

theorem valid_empty : plan.Valid earlier (fun _ => none) where
  allowed := by simp
  pairwise := by simp

theorem valid_restrict {s t : U → Option X} (valid : plan.Valid earlier t)
    (retained : ∀ u x, s u = some x → t u = some x) : plan.Valid earlier s where
  allowed u x h := valid.allowed u x (retained u x h)
  pairwise ne h₁ h₂ := valid.pairwise ne (retained _ _ h₁) (retained _ _ h₂)

def currentPart (s : U → Option X) (u : U) : Selection old :=
  (s u).elim (Selection.empty old) (plan.part u)

variable {s : U → Option X} (valid : plan.Valid earlier s)

include valid

theorem currentPart_compatible {u v : U} (ne : u ≠ v) :
    (plan.currentPart s u).Compatibility (plan.currentPart s v) := by
  cases first : s u with
  | none =>
    simpa only [currentPart,first,Option.elim] using
      Selection.Compatibility.symm ((plan.currentPart s v).compatible_empty)
  | some x =>
    cases other : s v with
    | none =>
      simpa only [currentPart,other,Option.elim] using
        (plan.currentPart s u).compatible_empty
    | some y => simpa only [currentPart,first,other,Option.elim] using (valid.pairwise ne first other).1

def chosen : Selection old :=
  unionSelection (plan.currentPart s) (fun ne => plan.currentPart_compatible earlier valid ne)

theorem chosen_color (x : V) (c : C) :
    (plan.chosen earlier valid).colors.color x = some c ↔
      ∃ u a, s u = some a ∧ (plan.part u a).colors.color x = some c := by
  rw [chosen,unionSelection_color]
  constructor
  · rintro ⟨u,h⟩
    cases eq : s u with
    | none => simp [currentPart,eq,Selection.empty] at h
    | some a => exact ⟨u,a,eq,by simpa [currentPart,eq] using h⟩
  · rintro ⟨u,a,eq,h⟩
    exact ⟨u,by simpa [currentPart,eq] using h⟩

theorem chosen_arc (x z : V) :
    (plan.chosen earlier valid).HasArc x z ↔
      ∃ u a, s u = some a ∧ (plan.part u a).HasArc x z := by
  rw [chosen,unionSelection_arc]
  constructor
  · rintro ⟨u,h⟩
    cases eq : s u with
    | none => simp [currentPart,eq,Selection.empty,Selection.HasArc] at h
    | some a => exact ⟨u,a,eq,by simpa [currentPart,eq] using h⟩
  · rintro ⟨u,a,eq,h⟩
    exact ⟨u,by simpa [currentPart,eq] using h⟩

theorem chosen_compatible : earlier.Compatibility (plan.chosen earlier valid) := by
  apply compatible_union
  intro u
  cases eq : s u with
  | none =>
    rw [currentPart,eq]
    exact earlier.compatible_empty
  | some a => simpa only [currentPart,eq,Option.elim] using (valid.allowed u a eq).2

def merge : Selection old := earlier.merge (plan.chosen earlier valid) (plan.chosen_compatible earlier valid)

theorem merge_color (x : V) (c : C) :
    (plan.merge earlier valid).colors.color x = some c ↔ earlier.colors.color x = some c ∨
      ∃ u a, s u = some a ∧ (plan.part u a).colors.color x = some c := by
  have spec := plan.chosen_color _ valid x c
  constructor
  · intro present
    change (earlier.colors.color x).or ((plan.chosen earlier valid).colors.color x) = some c at present
    cases eq : earlier.colors.color x with
    | none => exact .inr (spec.mp (by simpa [eq] using present))
    | some a => exact .inl (by simpa [eq] using present)
  · rintro (first | other)
    · exact earlier.merge_preserves_earlier_color (plan.chosen_compatible _ valid) first
    · exact earlier.merge_preserves_later_color (plan.chosen_compatible _ valid) (spec.mpr other)

theorem merge_arc (x z : V) :
    (plan.merge earlier valid).HasArc x z ↔ earlier.HasArc x z ∨
      ∃ u a, s u = some a ∧ (plan.part u a).HasArc x z := by
  unfold merge
  rw [Selection.merge_hasArc,chosen_arc]

variable [DecidableEq U]

theorem valid_write (u : U) (x : X) (allowed : plan.admissible u x)
    (fresh : earlier.Compatibility (plan.part u x))
    (compatible : ∀ v y, v ≠ u → s v = some y →
      (plan.part v y).Compatibility (plan.part u x) ∧ plan.separate v y u x) :
    plan.Valid earlier (setUnitColor s u x) := by
  constructor
  · intro v y eq
    by_cases same : v = u
    · subst v
      have label : x = y := by simpa [setUnitColor] using eq
      exact label ▸ ⟨allowed,fresh⟩
    · exact valid.allowed v y (by simpa [setUnitColor,same] using eq)
  · intro v w y z ne first other
    by_cases atV : v = u
    · subst v
      have chosen : x = y := by simpa [setUnitColor] using first
      have previous : s w = some z := by simpa [setUnitColor,ne.symm] using other
      have well := compatible w z ne.symm previous
      exact chosen ▸ ⟨well.1.symm,plan.separate_symm well.2⟩
    · have previous : s v = some y := by simpa [setUnitColor,atV] using first
      by_cases atW : w = u
      · subst w
        have chosen : x = z := by simpa [setUnitColor] using other
        exact chosen ▸ compatible v y atV previous
      · exact valid.pairwise ne previous (by simpa [setUnitColor,atW] using other)

end SelectionPlan

variable (U : Type w) [DecidableEq U] [Fintype U] [Nonempty U]

private theorem exists_unassigned (done : Finset U) (incomplete : done ≠ Finset.univ) :
    ∃ u, u ∉ done := by
  by_contra no
  apply incomplete
  ext u
  have member : u ∈ done := by by_contra absent; exact no ⟨u,absent⟩
  simp [member]

def nextUnassigned (done : Finset U) : U :=
  if h : done ≠ Finset.univ then (exists_unassigned U done h).choose else Classical.choice inferInstance

theorem nextUnassigned_fresh (done : Finset U) (incomplete : done ≠ Finset.univ) :
    nextUnassigned U done ∉ done := by
  simpa [nextUnassigned,incomplete] using (exists_unassigned U done incomplete).choose_spec

end
end WeakTotalColoring.DenseAssignments

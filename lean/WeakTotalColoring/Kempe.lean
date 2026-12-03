import WeakTotalColoring.MissingColor
import WeakTotalColoring.Walk

namespace WeakTotalColoring
namespace Kempe

universe u v

variable {C : Type v} [DecidableEq C]

def swap (a b c : C) : C := if c = a then b else if c = b then a else c

@[simp] theorem swap_left (a b : C) : swap a b a = b := by simp [swap]

@[simp] theorem swap_right (a b : C) : swap a b b = a := by
  by_cases same : b = a <;> simp [swap, same]

theorem swap_other {a b c : C} (nea : c ≠ a) (neb : c ≠ b) : swap a b c = c := by
  simp [swap, nea, neb]

@[simp] theorem swap_twice (a b c : C) : swap a b (swap a b c) = c := by
  by_cases left : c = a
  · subst c
    simp
  · by_cases right : c = b
    · subst c
      simp
    · rw [swap_other left right, swap_other left right]

theorem swap_injective {a b x y : C} (eq : swap a b x = swap a b y) : x = y := by
  simpa using congrArg (swap a b) eq

variable {V : Type u} {G : Graph V} (old : EdgeColoring G C) (a b : C)

/-- The subgraph formed by the edges in the two colors of a Kempe interchange. -/
def UsesPair (x y : V) : Prop :=
  ∃ (h : G.Adj x y), old.color x y h = a ∨ old.color x y h = b

omit [DecidableEq C] in
theorem usesPair_symm {x y : V} (h : UsesPair old a b x y) : UsesPair old a b y x := by
  obtain ⟨adj, h⟩ := h
  refine ⟨G.adj_symm adj, ?_⟩
  rwa [← old.symm x y adj]

def Closed (region : V → Prop) : Prop :=
  ∀ {x y}, region x → UsesPair old a b x y → region y

/-- Swapping the colors on a union of components preserves proper edge coloring. -/
noncomputable def interchange (region : V → Prop) (closed : Closed old a b region) : EdgeColoring G C := by
  classical
  refine {
    color := fun x y h => if region x then swap a b (old.color x y h) else old.color x y h
    symm := ?_
    proper := ?_
  }
  · intro x y adj
    rw [← old.symm x y adj]
    by_cases uses : UsesPair old a b x y
    · have same : region x ↔ region y :=
        ⟨fun h => closed h uses, fun h => closed h (usesPair_symm old a b uses)⟩
      rw [propext same]
    · have nea : old.color x y adj ≠ a := fun eq => uses ⟨adj, .inl eq⟩
      have neb : old.color x y adj ≠ b := fun eq => uses ⟨adj, .inr eq⟩
      simp only [swap_other nea neb, ite_self]
  · intro x y z hy hz ne eq
    by_cases inside : region x
    · have same : swap a b (old.color x y hy) = swap a b (old.color x z hz) := by
        simpa only [if_pos inside] using eq
      exact old.proper x y z hy hz ne (swap_injective same)
    · exact old.proper x y z hy hz ne (by simpa only [if_neg inside] using eq)

variable {old a b} {region : V → Prop} (closed : Closed old a b region)

theorem interchange_color_inside {x y : V} (adj : G.Adj x y) (inside : region x) :
    (interchange old a b region closed).color x y adj = swap a b (old.color x y adj) := by
  classical
  simp only [interchange, if_pos inside]

theorem interchange_color_outside {x y : V} (adj : G.Adj x y) (outside : ¬ region x) :
    (interchange old a b region closed).color x y adj = old.color x y adj := by
  classical
  simp only [interchange, if_neg outside]

/-- On the chosen component, the set of missing colors is transported by the swap. -/
theorem missing_inside {x : V} (inside : region x) (c : C) :
    (interchange old a b region closed).IsMissing x (swap a b c) ↔ old.IsMissing x c := by
  unfold EdgeColoring.IsMissing
  constructor
  · intro h y adj eq
    exact h y adj ((interchange_color_inside closed adj inside).trans (congrArg (swap a b) eq))
  · intro h y adj eq
    exact h y adj (swap_injective ((interchange_color_inside closed adj inside).symm.trans eq))

/-- Missing colors outside the chosen component are unchanged. -/
theorem missing_outside {x : V} (outside : ¬ region x) (c : C) :
    (interchange old a b region closed).IsMissing x c ↔ old.IsMissing x c := by
  simp only [EdgeColoring.IsMissing, interchange_color_outside closed _ outside]

variable (old a b)

omit [DecidableEq C] in
theorem component_closed (root : V) : Closed old a b (Walk.Reachable (UsesPair old a b) root) := by
  rintro x y ⟨n, ⟨path⟩⟩ edge
  exact ⟨1 + n, ⟨path.append (Walk.single edge)⟩⟩

/-- The Kempe interchange on the two-color component of a given vertex. -/
noncomputable def interchangeAt (root : V) : EdgeColoring G C :=
  interchange old a b (Walk.Reachable (UsesPair old a b) root) (component_closed old a b root)

end Kempe
end WeakTotalColoring

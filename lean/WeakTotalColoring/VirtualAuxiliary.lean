import WeakTotalColoring.Basic

namespace WeakTotalColoring.VirtualAuxiliary

universe u

variable {V : Type u} (G : Graph V)

def retained (eligible marked approved : V → Prop) (earlier : V → V → Prop) (x : V) : Prop :=
  eligible x ∧ marked x ∧ approved x ∧
    ∀ y, G.Adj x y → ¬ (eligible y ∧ marked y ∧ earlier y x)

def noRetainedNeighbor (eligible marked approved : V → Prop) (earlier : V → V → Prop) (x : V) : Prop :=
  ∀ y, G.Adj x y → ¬ retained G eligible marked approved earlier y

/-- An eligibility change can matter only at a marked neighbor or
at a marked site adjacent to a marked neighbor. -/
def influences (marked : V → Prop) (x z : V) : Prop :=
  marked z ∧ (G.Adj x z ∨ ∃ y, G.Adj x y ∧ G.Adj y z ∧ marked y)

private theorem retained_agrees_at (a b marked approved : V → Prop) (earlier : V → V → Prop)
    {x : V} (self : marked x → (a x ↔ b x))
    (others : ∀ y, G.Adj x y → marked y → (a y ↔ b y)) :
    retained G a marked approved earlier x ↔ retained G b marked approved earlier x := by
  constructor
  · rintro ⟨eligible, mark, approve, clean⟩
    refine ⟨(self mark).mp eligible, mark, approve, ?_⟩
    rintro y adj ⟨elig, markedY, before⟩
    exact clean y adj ⟨(others y adj markedY).mpr elig, markedY, before⟩
  · rintro ⟨eligible, mark, approve, clean⟩
    refine ⟨(self mark).mpr eligible, mark, approve, ?_⟩
    rintro y adj ⟨elig, markedY, before⟩
    exact clean y adj ⟨(others y adj markedY).mp elig, markedY, before⟩

/-- The auxiliary neighborhood event reads eligibility only at neighbors
and at their neighbors. -/
theorem noRetainedNeighbor_congr (a b marked approved : V → Prop) (earlier : V → V → Prop)
    (x : V) (sameNear : ∀ y, G.Adj x y → (a y ↔ b y))
    (sameNext : ∀ y z, G.Adj x y → G.Adj y z → (a z ↔ b z)) :
    noRetainedNeighbor G a marked approved earlier x ↔ noRetainedNeighbor G b marked approved earlier x := by
  have agree (y : V) (adj : G.Adj x y) :
      retained G a marked approved earlier y ↔ retained G b marked approved earlier y :=
    retained_agrees_at G a b marked approved earlier (fun _ => sameNear y adj)
      (fun z edge _ => sameNext y z adj edge)
  constructor
  · intro clean y adj hy
    exact clean y adj ((agree y adj).mpr hy)
  · intro clean y adj hy
    exact clean y adj ((agree y adj).mp hy)

/-- A single eligibility toggle preserves the event unless its site
is marked and lies in the stated influence event. This is pointwise
in the priority and approval fields. -/
theorem noRetainedNeighbor_single_toggle (a b marked approved : V → Prop) (earlier : V → V → Prop)
    (x z : V) (outside : ∀ y, y ≠ z → (a y ↔ b y)) (no : ¬ influences G marked x z) :
    noRetainedNeighbor G a marked approved earlier x ↔ noRetainedNeighbor G b marked approved earlier x := by
  classical
  have agree (y : V) (adj : G.Adj x y) (my : marked y) :
      retained G a marked approved earlier y ↔ retained G b marked approved earlier y := by
    apply retained_agrees_at G a b marked approved earlier
    · intro _
      by_cases same : y = z
      · subst y
        exact False.elim (no ⟨my, Or.inl adj⟩)
      · exact outside y same
    · intro w edge mw
      by_cases same : w = z
      · subst w
        exact False.elim (no ⟨mw, Or.inr ⟨y, adj, edge, my⟩⟩)
      · exact outside w same
  constructor
  · intro clean y adj hy
    exact clean y adj ((agree y adj hy.2.1).mpr hy)
  · intro clean y adj hy
    exact clean y adj ((agree y adj hy.2.1).mp hy)

end WeakTotalColoring.VirtualAuxiliary


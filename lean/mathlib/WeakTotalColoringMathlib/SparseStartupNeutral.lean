import WeakTotalColoringMathlib.SparseStartup

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open VirtualColoring PointChoices NarrowCells

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1))
variable {bit : Fin n → Bool} (proposal : Proposals old bit) (earlier : Fin n → Fin n → Prop)

/-- The sparse source fails to retain its own virtual proposal, and its
missing color is absent from its retained virtual neighborhood. -/
def NeutralEligible (x : Fin n) : Prop :=
  x ∈ R.sparse ∧ R.heavyBlocks x = ∅ ∧ ¬ proposal.Retained earlier x ∧
    ∀ y, G.Adj x y → proposal.Retained earlier y → proposal.color y ≠ missing x

/-- All adjacent sites with the same missing color enter the priority
comparison, including sites that fail eligibility. -/
def NeutralFirst (priority : Fin n → Fin P) (x : Fin n) : Prop :=
  ∀ y, G.Adj x y → missing x = missing y →
    priority x < priority y ∨ (priority x = priority y ∧ x < y)

variable (priority : Fin n → Fin P) (coin : Fin n → Bool) (absent : ∀ x, old.IsMissing x (missing x))

def NeutralSelected (x : Fin n) : Prop :=
  NeutralEligible old R missing proposal earlier x ∧ NeutralFirst (G := G) missing priority x ∧ coin x = true

theorem neutralFirst_proper {x y : Fin n} (adj : G.Adj x y) (same : missing x = missing y)
    (beforeX : NeutralFirst (G := G) missing priority x) (beforeY : NeutralFirst (G := G) missing priority y) : False := by
  rcases beforeX y adj same with h | ⟨h,tie⟩ <;>
    rcases beforeY x (G.adj_symm adj) same.symm with h' | ⟨h',tie'⟩ <;> omega

/-- Coloring a source with its old missing color creates no edge to erase. -/
def neutralSelection : Selection old where
  colors := {
    color := fun x => if NeutralSelected old R missing proposal earlier priority coin x then some (missing x) else none
    proper := by
      intro x y c adj hx hy
      split at hx
      · rename_i keptX
        split at hy
        · rename_i keptY
          exact neutralFirst_proper missing priority adj ((Option.some.inj hx).trans (Option.some.inj hy).symm)
            keptX.2.1 keptY.2.1
        · contradiction
      · contradiction }
  head := fun _ => none
  head_colored := by intro x y eq; cases eq
  head_spec := by
    intro x y c color
    change (if NeutralSelected old R missing proposal earlier priority coin x then some (missing x) else none) = some c at color
    split at color
    · have eq := Option.some.inj color
      subst c
      constructor
      · intro impossible
        cases impossible
      · intro hc
        exact (absent x y hc.1 hc.2).elim
    · contradiction
  incoming_unique := by intro x y z eq; cases eq

theorem neutralSelection_color_iff (x : Fin n) (c : Fin (D+1)) :
    (neutralSelection old R missing proposal earlier priority coin absent).colors.color x = some c ↔
      NeutralSelected old R missing proposal earlier priority coin x ∧ missing x = c := by
  change (if NeutralSelected old R missing proposal earlier priority coin x then some (missing x) else none) = some c ↔ _
  by_cases h : NeutralSelected old R missing proposal earlier priority coin x <;> simp [h]

variable (noTie : proposal.NoConflictingTie earlier)

theorem compatible_neutral :
    (virtualSelection old R proposal earlier noTie).Compatibility
      (neutralSelection old R missing proposal earlier priority coin absent) where
  disjoint := by
    rintro x ⟨c,hc⟩ ⟨d,hd⟩
    obtain ⟨kept,_⟩ := (virtualSelection_color_iff old R proposal earlier noTie x c).mp hc
    obtain ⟨neutral,_⟩ := (neutralSelection_color_iff old R missing proposal earlier priority coin absent x d).mp hd
    exact neutral.1.2.2.1 kept.2
  adjacent := by
    intro x y c edge hx hy
    obtain ⟨kept,raw⟩ := (virtualSelection_color_iff old R proposal earlier noTie x c).mp hx
    obtain ⟨neutral,miss⟩ := (neutralSelection_color_iff old R missing proposal earlier priority coin absent y c).mp hy
    exact neutral.1.2.2.2 x (G.adj_symm edge) kept.2 (raw.trans miss.symm)
  heads := by
    intro x y head _ impossible
    change none = some head at impossible
    cases impossible

def selection : Selection old :=
  (virtualSelection old R proposal earlier noTie).merge (neutralSelection old R missing proposal earlier priority coin absent)
    (compatible_neutral old R missing proposal earlier priority coin absent noTie)

theorem selection_color_iff (x : Fin n) (c : Fin (D+1)) :
    (selection old R missing proposal earlier priority coin absent noTie).colors.color x = some c ↔
      (R.KeepVirtual old proposal earlier x ∧ proposal.color x = c) ∨
      (NeutralSelected old R missing proposal earlier priority coin x ∧ missing x = c) := by
  let first := virtualSelection old R proposal earlier noTie
  let second := neutralSelection old R missing proposal earlier priority coin absent
  change (first.colors.color x).or (second.colors.color x) = some c ↔ _
  rw [← virtualSelection_color_iff old R proposal earlier noTie x c,
    ← neutralSelection_color_iff old R missing proposal earlier priority coin absent x c]
  change (first.colors.color x).or (second.colors.color x) = some c ↔
    first.colors.color x = some c ∨ second.colors.color x = some c
  cases eq : first.colors.color x with
  | none => simp
  | some d =>
    have hEmpty : second.colors.color x = none := by
      cases eq₂ : second.colors.color x with
      | none => rfl
      | some e =>
        exact (compatible_neutral old R missing proposal earlier priority coin absent noTie).disjoint
          (x := x) ⟨d,eq⟩ ⟨e,eq₂⟩ |>.elim
    simp [hEmpty]

theorem selection_head_iff (x y : Fin n) :
    (selection old R missing proposal earlier priority coin absent noTie).HasArc x y ↔
      R.KeepVirtual old proposal earlier x ∧ proposal.head x = y := by
  change ((virtualSelection old R proposal earlier noTie).merge
      (neutralSelection old R missing proposal earlier priority coin absent)
      (compatible_neutral old R missing proposal earlier priority coin absent noTie)).HasArc x y ↔ _
  rw [Selection.merge_hasArc]
  have noHead : ¬ (neutralSelection old R missing proposal earlier priority coin absent).HasArc x y :=
    fun impossible => by cases impossible
  simp only [noHead,or_false,virtualSelection_head_iff]

theorem selection_origins :
    Layout.EarlyOrigins old R.sparse proposal missing coin (selection old R missing proposal earlier priority coin absent noTie) where
  sparse_only := by
    rintro x ⟨c,hc⟩
    rcases (selection_color_iff old R missing proposal earlier priority coin absent noTie x c).mp hc with h | h
    · exact h.1.1.1
    · exact h.1.1.1
  head_origin := fun x y arc => ((selection_head_iff old R missing proposal earlier priority coin absent noTie x y).mp arc).2
  color_origin := by
    intro x c hc
    rcases (selection_color_iff old R missing proposal earlier priority coin absent noTie x c).mp hc with h | h
    · exact .inl h.2
    · exact .inr ⟨h.1.2.2,h.2⟩

theorem selection_crosses :
    (selection old R missing proposal earlier priority coin absent noTie).Crosses bit := by
  intro x y h
  have xy := ((selection_head_iff old R missing proposal earlier priority coin absent noTie x y).mp h).2
  exact xy ▸ proposal.crosses x

theorem selection_proper_augmented {x y : Fin n} {c : Fin (D+1)} (adj : (R.augmented G).Adj x y)
    (cx : (selection old R missing proposal earlier priority coin absent noTie).colors.color x = some c)
    (cy : (selection old R missing proposal earlier priority coin absent noTie).colors.color y = some c) : False := by
  rcases (R.augmented_adj_iff x y).mp adj with edge | artificial
  · exact (selection old R missing proposal earlier priority coin absent noTie).colors.proper edge cx cy
  have shared := artificial.2.2.2.2
  obtain ⟨b,hx,hy⟩ := shared
  rcases (selection_color_iff old R missing proposal earlier priority coin absent noTie x c).mp cx with h | h
  · rcases (selection_color_iff old R missing proposal earlier priority coin absent noTie y c).mp cy with h' | h'
    · exact h.1.1.2.2 y artificial (h.2.trans h'.2.symm)
    · simp [h'.1.1.2.1] at hy
  · simp [h.1.1.2.1] at hx

theorem selection_avoids_bans {x : Fin n} {c : Fin (D+1)}
    (hc : (selection old R missing proposal earlier priority coin absent noTie).colors.color x = some c) :
    c ∉ R.forbidden x := by
  rcases (selection_color_iff old R missing proposal earlier priority coin absent noTie x c).mp hc with h | h
  · exact h.2 ▸ h.1.1.2.1
  · simp [Restrictions.forbidden,h.1.1.2.1]

variable (bits : Fin n → Bool)

/-- The actual early sparse coloring for one joint sample. -/
def selectionOf (raw : (x : Fin n) → NarrowDraw G bits M x) (priority : Fin n → Fin P)
    (absent : ∀ x, old.IsMissing x (missing x)) : Selection old :=
  selection old R missing (proposalsOf old bits (fun x => (raw x).1))
    (fun x y => earlierDraw bits (raw x).1 (raw y).1) priority (fun x => (raw x).2) absent
    (proposalsOf_noTie old bits (fun x => (raw x).1))

theorem selectionOf_origins (raw : (x : Fin n) → NarrowDraw G bits M x) (priority : Fin n → Fin P)
    (absent : ∀ x, old.IsMissing x (missing x)) :
    Layout.EarlyOrigins old R.sparse (proposalsOf old bits (fun x => (raw x).1)) missing
      (fun x => (raw x).2) (selectionOf old R missing bits raw priority absent) :=
  selection_origins old R missing _ _ priority _ absent (proposalsOf_noTie old bits (fun x => (raw x).1))

end
end WeakTotalColoring.SparseStartup

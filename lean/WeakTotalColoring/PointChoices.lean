import WeakTotalColoring.VirtualColoring
import WeakTotalColoring.MainReductions
import WeakTotalColoring.MissingColor

namespace WeakTotalColoring
namespace PointChoices

universe u v

variable {V : Type u} {C : Type v} {G : Graph V}

/-- Partial old vertex colors and their erased-edge heads. A colored
vertex has no head precisely when its assigned old color has no
incident edge. Uncolored vertices never supply heads. -/
structure Selection (old : EdgeColoring G C) where
  colors : PartialVertexColoring G C
  head : V → Option V
  head_colored : ∀ {x y}, head x = some y → ∃ c, colors.color x = some c
  head_spec : ∀ {x y c}, colors.color x = some c →
    (head x = some y ↔ old.HeadCell x c y)
  incoming_unique : ∀ {x y h}, head x = some h → head y = some h → x = y

variable {old : EdgeColoring G C}

namespace Selection

def Domain (p : Selection old) (x : V) : Prop := ∃ c, p.colors.color x = some c

def HasArc (p : Selection old) (x y : V) : Prop := p.head x = some y

def Crosses (p : Selection old) (bit : V → Bool) : Prop :=
  ∀ x y, p.HasArc x y → bit x ≠ bit y

/-- Conditions checked when later assignments are selected. Each later
source is new, its color avoids earlier adjacent colors, and its head
does not repeat a head already used. -/
structure Compatibility (earlier later : Selection old) : Prop where
  disjoint : ∀ {x}, earlier.Domain x → later.Domain x → False
  adjacent : ∀ {x y c}, G.Adj x y → earlier.colors.color x = some c →
    later.colors.color y = some c → False
  heads : ∀ {x y h}, earlier.HasArc x h → later.HasArc y h → False

private theorem or_some_cases {A : Type _} {a b : Option A} {c : A}
    (h : a.or b = some c) : a = some c ∨ b = some c := by
  cases a with
  | none => exact .inr h
  | some d => exact .inl h

private theorem color_none_of_not_domain {p : Selection old} {x : V}
    (h : ¬ p.Domain x) : p.colors.color x = none := by
  cases hcolor : p.colors.color x with
  | none => rfl
  | some c => exact False.elim (h ⟨c,hcolor⟩)

private theorem head_none_of_not_domain {p : Selection old} {x : V}
    (h : ¬ p.Domain x) : p.head x = none := by
  cases hHead : p.head x with
  | none => rfl
  | some y => exact False.elim (h (p.head_colored hHead))

private theorem combined_head_of_earlier {earlier later : Selection old}
    (ok : Compatibility earlier later) {x : V} (h : earlier.Domain x) :
    (earlier.head x).or (later.head x) = earlier.head x := by
  have hn := head_none_of_not_domain (fun hl => ok.disjoint h hl)
  rw [hn]
  cases earlier.head x <;> rfl

private theorem combined_head_of_later {earlier later : Selection old}
    (ok : Compatibility earlier later) {x : V} (h : later.Domain x) :
    (earlier.head x).or (later.head x) = later.head x := by
  have hn := head_none_of_not_domain (fun he => ok.disjoint he h)
  rw [hn]
  rfl

private theorem combined_color_of_later {earlier later : Selection old}
    (ok : Compatibility earlier later) {x : V} (h : later.Domain x) :
    (earlier.colors.color x).or (later.colors.color x) = later.colors.color x := by
  have hn := color_none_of_not_domain (fun he => ok.disjoint he h)
  rw [hn]
  rfl

/-- Merge two compatible stages. The old-edge incidence specification,
properness, and head uniqueness are preserved together. -/
def merge (earlier later : Selection old) (ok : Compatibility earlier later) : Selection old where
  colors := {
    color := fun x => (earlier.colors.color x).or (later.colors.color x)
    proper := by
      intro x y c adj cx cy
      rcases or_some_cases cx with cx | cx <;> rcases or_some_cases cy with cy | cy
      · exact earlier.colors.proper adj cx cy
      · exact ok.adjacent adj cx cy
      · exact ok.adjacent (G.adj_symm adj) cy cx
      · exact later.colors.proper adj cx cy }
  head x := (earlier.head x).or (later.head x)
  head_colored := by
    intro x y hy
    rcases or_some_cases hy with he | hl
    · obtain ⟨c,hc⟩ := earlier.head_colored he
      refine ⟨c, ?_⟩
      change (earlier.colors.color x).or (later.colors.color x) = some c
      rw [hc]
      rfl
    · obtain ⟨c,hc⟩ := later.head_colored hl
      exact ⟨c, (combined_color_of_later ok ⟨c,hc⟩).trans hc⟩
  head_spec := by
    intro x y c hc
    rcases or_some_cases hc with he | hl
    · rw [combined_head_of_earlier ok ⟨c,he⟩]
      exact earlier.head_spec he
    · rw [combined_head_of_later ok ⟨c,hl⟩]
      exact later.head_spec hl
  incoming_unique := by
    intro x y h hx hy
    rcases or_some_cases hx with hx | hx <;> rcases or_some_cases hy with hy | hy
    · exact earlier.incoming_unique hx hy
    · exact False.elim (ok.heads hx hy)
    · exact False.elim (ok.heads hy hx)
    · exact later.incoming_unique hx hy

theorem merge_preserves_earlier_color {earlier later : Selection old}
    (ok : Compatibility earlier later) {x : V} {c : C}
    (hc : earlier.colors.color x = some c) :
    (earlier.merge later ok).colors.color x = some c := by
  change (earlier.colors.color x).or (later.colors.color x) = some c
  rw [hc]
  rfl

theorem merge_preserves_later_color {earlier later : Selection old}
    (ok : Compatibility earlier later) {x : V} {c : C}
    (hc : later.colors.color x = some c) :
    (earlier.merge later ok).colors.color x = some c :=
  (combined_color_of_later ok ⟨c,hc⟩).trans hc

theorem merge_domain {earlier later : Selection old} (ok : Compatibility earlier later) (x : V) :
    (earlier.merge later ok).Domain x ↔ earlier.Domain x ∨ later.Domain x := by
  constructor
  · rintro ⟨c, hc⟩
    rcases or_some_cases hc with he | hl
    · exact .inl ⟨c,he⟩
    · exact .inr ⟨c,hl⟩
  · rintro (⟨c,hc⟩ | ⟨c,hc⟩)
    · exact ⟨c,merge_preserves_earlier_color ok hc⟩
    · exact ⟨c,merge_preserves_later_color ok hc⟩

/-- The merged conflict arcs are exactly the union of the old sets of arcs. -/
theorem merge_hasArc {earlier later : Selection old} (ok : Compatibility earlier later) (x y : V) :
    (earlier.merge later ok).HasArc x y ↔ earlier.HasArc x y ∨ later.HasArc x y := by
  constructor
  · exact or_some_cases
  · intro h
    rcases h with he | hl
    · exact (combined_head_of_earlier ok (earlier.head_colored he)).trans he
    · exact (combined_head_of_later ok (later.head_colored hl)).trans hl

theorem merge_crosses {earlier later : Selection old} (ok : Compatibility earlier later)
    (bit : V → Bool) (first : earlier.Crosses bit) (second : later.Crosses bit) :
    (earlier.merge later ok).Crosses bit := by
  intro x y arc
  rcases (merge_hasArc ok x y).mp arc with h | h
  · exact first x y h
  · exact second x y h

/-- The partial vertex coloring restricted to its now complete domain. -/
noncomputable def vertexColoring (p : Selection old) (covers : ∀ x, p.Domain x) :
    VertexColoring G C where
  color x := Classical.choose (covers x)
  proper x y adj h := by
    have hx := Classical.choose_spec (covers x)
    have hy := Classical.choose_spec (covers y)
    exact p.colors.proper adj (h ▸ hx) hy

theorem completion_arc_iff (p : Selection old) (covers : ∀ x, p.Domain x) (x y : V) :
    Completion.Arc old (p.vertexColoring covers) x y ↔ p.HasArc x y :=
  (p.head_spec (Classical.choose_spec (covers x))).symm

theorem completion_indegree (p : Selection old) (covers : ∀ x, p.Domain x) :
    Completion.InDegreeAtMostOne old (p.vertexColoring covers) := by
  intro h x y hx hy
  exact p.incoming_unique ((p.completion_arc_iff covers x h).mp hx)
    ((p.completion_arc_iff covers y h).mp hy)

/-- Use the existing completion criterion if the merged choices cover
all sources and their conflict edges cross the supplied cut. -/
theorem colorable_of_cover_and_cut {q : Nat} {edges : EdgeColoring G (Fin q)}
    (p : Selection edges) (covers : ∀ x, p.Domain x) (bit : V → Bool) (cross : p.Crosses bit) :
    TotalColorable G (q + 2) := by
  apply Completion.colorable_of_cut edges (p.vertexColoring covers) (p.completion_indegree covers) bit
  intro x y edge
  rcases edge with arc | arc
  · exact cross x y ((p.completion_arc_iff covers x y).mp arc)
  · exact Ne.symm (cross y x ((p.completion_arc_iff covers y x).mp arc))

/-- Treat the second stage as the dense vertices. Its arcs stay inside
that domain, and the two stages can use separate cuts. -/
noncomputable def sparseDenseWitness {D : Nat} {edges : EdgeColoring G (Fin (D + 1))}
    (sparse dense : Selection edges) (ok : Compatibility sparse dense)
    (covers : ∀ x, sparse.Domain x ∨ dense.Domain x)
    (sparseBit denseBit : V → Bool) (sparseCrosses : sparse.Crosses sparseBit)
    (denseCrosses : dense.Crosses denseBit)
    (denseInternal : ∀ x y, dense.HasArc x y → dense.Domain y) :
    SparseDenseWitness G D :=
  let p := sparse.merge dense ok
  let full := fun x => (merge_domain ok x).mpr (covers x)
  { edge := edges
    vertex := p.vertexColoring full
    indegree := p.completion_indegree full
    dense := dense.Domain
    sparseBit := sparseBit
    denseBit := denseBit
    sparseCrosses := by
      intro x y arc notDense
      rcases (merge_hasArc ok x y).mp ((p.completion_arc_iff full x y).mp arc) with hs | hd
      · exact sparseCrosses x y hs
      · exact False.elim (notDense (dense.head_colored hd))
    denseInternal := by
      intro x y arc isDense
      rcases (merge_hasArc ok x y).mp ((p.completion_arc_iff full x y).mp arc) with hs | hd
      · exact False.elim (ok.disjoint (sparse.head_colored hs) isDense)
      · exact denseInternal x y hd
    denseCrosses := by
      intro x y arc isDense
      rcases (merge_hasArc ok x y).mp ((p.completion_arc_iff full x y).mp arc) with hs | hd
      · exact False.elim (ok.disjoint (sparse.head_colored hs) isDense)
      · exact denseCrosses x y hd }


/-- The head is absent exactly when the assigned old color was missing. -/
theorem head_none_iff_missing (p : Selection old) {x : V} {c : C}
    (hc : p.colors.color x = some c) : p.head x = none ↔ old.IsMissing x c := by
  constructor
  · intro hn y adj color
    have hh := (p.head_spec hc).mpr ⟨adj,color⟩
    rw [hn] at hh
    contradiction
  · intro absent
    cases hd : p.head x with
    | none => rfl
    | some y =>
      obtain ⟨adj,color⟩ := (p.head_spec hc).mp hd
      exact False.elim (absent y adj color)

/-- Missing-color assignments use no erased heads. -/
def ofMissing (old : EdgeColoring G C) (colors : PartialVertexColoring G C)
    (missing : ∀ {x c}, colors.color x = some c → old.IsMissing x c) :
    Selection old where
  colors := colors
  head := fun _ => none
  head_colored := by simp
  head_spec := by
    intro x y c hc
    constructor
    · intro h
      cases h
    · rintro ⟨adj,color⟩
      exact False.elim (missing hc y adj color)
  incoming_unique := by simp

/-- The set of erasures determined by a partial choice of old vertex
colors, before an optional head has been constructed. -/
def PartialArc (colors : PartialVertexColoring G C) (x y : V) : Prop :=
  ∃ c, colors.color x = some c ∧ old.HeadCell x c y

private theorem partialArc_out_unique {colors : PartialVertexColoring G C} {x y z : V}
    (h₁ : PartialArc (old := old) colors x y) (h₂ : PartialArc (old := old) colors x z) : y = z := by
  obtain ⟨c, hc, hcell⟩ := h₁
  obtain ⟨d, hd, hdcell⟩ := h₂
  have he := Option.some.inj (hc.symm.trans hd)
  subst d
  exact old.headCell_unique_head hcell hdcell

private noncomputable def pickHead (colors : PartialVertexColoring G C) (x : V) : Option V :=
  open Classical in
  if h : ∃ y, PartialArc (old := old) colors x y then some (Classical.choose h) else none

private theorem pickHead_spec {colors : PartialVertexColoring G C} {x y : V} :
    pickHead (old := old) colors x = some y ↔ PartialArc (old := old) colors x y := by
  unfold pickHead
  split
  next h =>
    constructor
    · intro hh
      have he := Option.some.inj hh
      exact he ▸ Classical.choose_spec h
    · intro hy
      exact congrArg some (partialArc_out_unique (Classical.choose_spec h) hy)
  next h =>
    constructor
    · intro hnone
      contradiction
    · intro hy
      exact False.elim (h ⟨y,hy⟩)

/-- A proper partial coloring determines the optional heads once its
actual erasures are known to have unique incoming sources. -/
noncomputable def ofPartialColoring (old : EdgeColoring G C) (colors : PartialVertexColoring G C)
    (uniqueIncoming : ∀ {x y h}, PartialArc (old := old) colors x h →
      PartialArc (old := old) colors y h → x = y) : Selection old where
  colors := colors
  head := pickHead colors
  head_colored := by
    intro x y h
    obtain ⟨c, hc, _⟩ := pickHead_spec.mp h
    exact ⟨c,hc⟩
  head_spec := by
    intro x y c hc
    rw [pickHead_spec]
    constructor
    · rintro ⟨d,hd,hcell⟩
      have h := Option.some.inj (hd.symm.trans hc)
      subst d
      exact hcell
    · intro h
      exact ⟨c,hc,h⟩
  incoming_unique := fun h₁ h₂ => uniqueIncoming (pickHead_spec.mp h₁) (pickHead_spec.mp h₂)

theorem ofPartialColoring_arc {colors : PartialVertexColoring G C} (uniqueIncoming)
    (x y : V) : (ofPartialColoring old colors uniqueIncoming).HasArc x y ↔
      PartialArc (old := old) colors x y :=
  pickHead_spec

private theorem retainedPartialArc_iff {bit : V → Bool}
    (proposals : VirtualColoring.Proposals old bit) (earlier : V → V → Prop)
    (noTie : proposals.NoConflictingTie earlier) (keep : V → Prop) (x y : V) :
    PartialArc (old := old) (proposals.partialColoring earlier noTie keep) x y ↔
      keep x ∧ proposals.Retained earlier x ∧ y = proposals.head x := by
  classical
  let colors := proposals.partialColoring earlier noTie keep
  change PartialArc (old := old) colors x y ↔ _
  by_cases hKeep : keep x ∧ proposals.Retained earlier x
  · have hColor : colors.color x = some (proposals.color x) := by
      simp [colors, VirtualColoring.Proposals.partialColoring, hKeep]
    constructor
    · rintro ⟨c,hp,hCell⟩
      have same := Option.some.inj (hp.symm.trans hColor)
      subst c
      exact ⟨hKeep.1,hKeep.2,proposals.eligible_head_unique hCell⟩
    · rintro ⟨_,_,rfl⟩
      exact ⟨proposals.color x,hColor,proposals.cell x⟩
  · have hColor : colors.color x = none := by
      simp [colors, VirtualColoring.Proposals.partialColoring, hKeep]
    constructor
    · rintro ⟨c,hp,_⟩
      rw [hColor] at hp
      contradiction
    · intro hr
      exact False.elim (hKeep ⟨hr.1, hr.2.1⟩)

/-- Turn the retained virtual proposals into a first-stage selection. -/
noncomputable def ofRetainedProposals {bit : V → Bool}
    (proposals : VirtualColoring.Proposals old bit) (earlier : V → V → Prop)
    (noTie : proposals.NoConflictingTie earlier) (keep : V → Prop) : Selection old := by
  let colors := proposals.partialColoring earlier noTie keep
  exact ofPartialColoring old colors (by
    intro x y h hx hy
    obtain ⟨_,hxr,hxHead⟩ := (retainedPartialArc_iff proposals earlier noTie keep x h).mp hx
    obtain ⟨_,hyr,hyHead⟩ := (retainedPartialArc_iff proposals earlier noTie keep y h).mp hy
    exact proposals.retains_distinct_heads earlier noTie hxr hyr (hxHead.symm.trans hyHead))

theorem ofRetainedProposals_arc {bit : V → Bool} (proposals : VirtualColoring.Proposals old bit)
    (earlier : V → V → Prop) (noTie : proposals.NoConflictingTie earlier) (keep : V → Prop)
    (x y : V) : (ofRetainedProposals proposals earlier noTie keep).HasArc x y ↔
      keep x ∧ proposals.Retained earlier x ∧ y = proposals.head x :=
  pickHead_spec.trans (retainedPartialArc_iff proposals earlier noTie keep x y)

theorem ofRetainedProposals_crosses {bit : V → Bool} (proposals : VirtualColoring.Proposals old bit)
    (earlier : V → V → Prop) (noTie : proposals.NoConflictingTie earlier) (keep : V → Prop) :
    (ofRetainedProposals proposals earlier noTie keep).Crosses bit := by
  intro x y arc
  obtain ⟨_,_,rfl⟩ := (ofRetainedProposals_arc proposals earlier noTie keep x y).mp arc
  exact proposals.crosses x

end Selection
end PointChoices
end WeakTotalColoring

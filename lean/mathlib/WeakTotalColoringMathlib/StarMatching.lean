import WeakTotalColoring.ReserveCompletion
import WeakTotalColoring.ConflictCounts
import WeakTotalColoringMathlib.Section11Candidates

namespace WeakTotalColoring.WeightedStars

universe u v w

noncomputable section
open scoped Classical
open StarTrialLayout StarCandidateSlots StarRoleTrials MainOperationExperiment

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
    {n r : ℕ} {family : WeightedStars old missing n} {trials : StarRoleTrials V} {hWeight : ∀ i, family.weight i ≤ 2}
    {reserves : ReserveGeometry old missing r} {absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a}
    {D D₂ : ℕ} {error : ℝ} (outcome : family.CandidateOutcome trials hWeight reserves absent D D₂ error)

namespace CandidateOutcome

abbrev Retained := {i : Fin n // (family.paperExperiment trials hWeight).retainedOnBits i outcome.bits = true}

def retainedHost : MultiHypergraph family.Slots outcome.Retained :=
  family.host.restrictItems (fun i => (family.paperExperiment trials hWeight).retainedOnBits i outcome.bits)

def retainedLabels (i : outcome.Retained) : List (V × C) := (family.operations i.val).targetLabels

theorem contains_public_iff (i : outcome.Retained) (s : OperationSlot V) :
    outcome.retainedHost.contains i (Sum.inl s) = true ↔ s ∈ publicSlots (family.operations i.val) := by
  change family.host.contains i.val (Sum.inl s) = true ↔ _
  rw [WeightedStars.host, host_contains_iff, public_mem_slotSet]

def disjointSlots (i j : outcome.Retained) : Prop :=
  ∀ s, outcome.retainedHost.contains i s = true → outcome.retainedHost.contains j s = false

theorem disjointSlots_symm {i j : outcome.Retained} (hi : outcome.disjointSlots i j) :
    outcome.disjointSlots j i := by
  intro s hj
  cases h : outcome.retainedHost.contains i s
  · rfl
  · have hf := hi s h
    rw [hj] at hf
    contradiction

def colorConflict (i j : outcome.Retained) : Prop :=
  ∃ x y c, (x,c) ∈ outcome.retainedLabels i ∧ (y,c) ∈ outcome.retainedLabels j ∧ G.Adj x y

theorem colorConflict_symm {i j : outcome.Retained} (conflicts : outcome.colorConflict i j) :
    outcome.colorConflict j i := by
  obtain ⟨x, y, c, hi, hj, he⟩ := conflicts
  exact ⟨y, x, c, hj, hi, G.adj_symm he⟩

def conflict : ItemConflicts outcome.Retained where
  adjacent i j := decide (i ≠ j ∧ outcome.disjointSlots i j ∧ outcome.colorConflict i j)
  symmetric i j := by
    have h : (i ≠ j ∧ outcome.disjointSlots i j ∧ outcome.colorConflict i j) ↔
        (j ≠ i ∧ outcome.disjointSlots j i ∧ outcome.colorConflict j i) :=
      ⟨fun ⟨hne,hD,hC⟩ => ⟨hne.symm, outcome.disjointSlots_symm hD, outcome.colorConflict_symm hC⟩,
       fun ⟨hne,hD,hC⟩ => ⟨hne.symm, outcome.disjointSlots_symm hD, outcome.colorConflict_symm hC⟩⟩
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)
  irreflexive i := by simp

theorem conflict_iff (i j : outcome.Retained) : outcome.conflict.adjacent i j = true ↔
    i ≠ j ∧ outcome.disjointSlots i j ∧ outcome.colorConflict i j := by
  unfold conflict
  simp only [decide_eq_true_eq]

def labelledHost : LabelledConflictHost G outcome.retainedHost C where
  labels := outcome.retainedLabels
  conflict := outcome.conflict
  unique_label := by
    intro i j b hi hj
    exact Subtype.ext (outcome.labelsUnique i.val j.val i.property j.property b hi hj)
  conflict_label h := ((outcome.conflict_iff _ _).mp h).2.2

theorem conflict_disjoint (i j : outcome.Retained) (adj : outcome.labelledHost.conflict.adjacent i j = true) :
    ∀ s, outcome.retainedHost.contains i s = true → outcome.retainedHost.contains j s = false := by
  change outcome.conflict.adjacent i j = true at adj
  exact ((outcome.conflict_iff i j).mp adj).2.1

theorem labels_length_le (i : outcome.Retained) : (outcome.labelledHost.labels i).length ≤ 2000 := by
  change (family.operations i.val).targetLabels.length ≤ 2000
  exact ((family.operations i.val).targetLabels_length_le).trans (family.size_le i.val)

def ambientBits := (decodeBits outcome.bits).1.1

def forward (x y : V) : Prop :=
  x ≠ y ∧ outcome.ambientBits (orientation (G.vertexIndex x) (G.vertexIndex y)) =
    direction (G.vertexIndex x) (G.vertexIndex y)

theorem forward_asymm {x y : V} (h : outcome.forward x y) : ¬ outcome.forward y x := by
  intro hBack
  have hx : G.vertexIndex x ≠ G.vertexIndex y := fun e => h.1 (G.vertexIndex.injective e)
  have he := hBack.2
  rw [orientation_swap (G.vertexIndex y) (G.vertexIndex x), h.2, direction_swap_of_ne _ _ hx] at he
  have hImpossible (b : Bool) : b ≠ !b := by cases b <;> decide
  exact hImpossible _ he

theorem permitted (i : outcome.Retained) :
    PermissionMask.event (mainMask G.vertexIndex (family.operations i.val)) outcome.ambientBits = true := by
  apply family.retained_permission trials paperTheta paperTheta_nonneg (family.paper_proposal_le_one hWeight)
  exact i.property

private theorem pairwise_of_distinct_mem {A : Type w} {R : A → A → Prop}
    (symm : ∀ ⦃i j : A⦄, R i j → R j i)
    {xs : List A} (h : xs.Pairwise R) {a b : A} (ha : a ∈ xs) (hb : b ∈ xs) (distinct : a ≠ b) :
    R a b := by
  induction xs with
  | nil => exact (List.not_mem_nil ha).elim
  | cons c xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hHeadA | haTail
    · subst a
      exact head _ ((List.mem_cons.mp hb).resolve_left (Ne.symm distinct))
    · rcases List.mem_cons.mp hb with hHeadB | hbTail
      · subst b
        exact symm (head _ haTail)
      · exact ih tail haTail hbTail

theorem chosen_disjoint {chosen : List outcome.Retained} (matching : outcome.retainedHost.IsMatching chosen)
    {i j : outcome.Retained} (hi : i ∈ chosen) (hj : j ∈ chosen) (distinct : i ≠ j) :
    outcome.disjointSlots i j :=
  pairwise_of_distinct_mem (R := outcome.disjointSlots) (fun {_ _} hd => outcome.disjointSlots_symm hd)
    matching hi hj distinct

theorem chosen_noConflicts {chosen : List outcome.Retained}
    (compatible : chosen.Pairwise (fun i j => outcome.conflict.adjacent i j = false))
    {i j : outcome.Retained} (hi : i ∈ chosen) (hj : j ∈ chosen) (distinct : i ≠ j) :
    outcome.conflict.adjacent i j = false := by
  have hSym : ∀ ⦃i j : outcome.Retained⦄, outcome.conflict.adjacent i j = false →
      outcome.conflict.adjacent j i = false := by
    intro a b h
    rw [← outcome.conflict.symmetric a b]
    exact h
  exact pairwise_of_distinct_mem hSym compatible hi hj distinct

abbrev Chosen (chosen : List outcome.Retained) := {i : outcome.Retained // i ∈ chosen}

def chosenOps (chosen : List outcome.Retained) (i : outcome.Chosen chosen) : StarOperation old missing :=
  family.operations i.val.val

def marked (x : V) : Prop :=
  outcome.ambientBits (roleSite (G := G) x) = true ∧ outcome.ambientBits (markSite (G := G) x) = true

def gammaSlot (x : V) : OperationSlot V :=
  if outcome.ambientBits (roleSite (G := G) x) then .shared x else .target x

private theorem terminal_next_eq_none {chosen : List outcome.Retained}
    (p : StarOperation.Position (outcome.chosenOps chosen)) (last : p.nextLeaf = none) :
    (outcome.chosenOps chosen p.operation).next p.index = none := by
  cases h : (outcome.chosenOps chosen p.operation).next p.index
  · rfl
  · simp [StarOperation.Position.nextLeaf, h] at last

private theorem terminal_leaf_role {chosen : List outcome.Retained}
    (p : StarOperation.Position (outcome.chosenOps chosen)) (last : p.nextLeaf = none) :
    outcome.ambientBits (roleSite (G := G) p.leaf) = if p.IsTarget then false else true := by
  have hp := (main_permitted_iff G.vertexIndex (outcome.chosenOps chosen p.operation) outcome.ambientBits).mp
    (outcome.permitted p.operation.val)
  have h := hp.2.2.1 p.index
  simp only [requiredLeafRole, outcome.terminal_next_eq_none p last, Option.isSome_none] at h
  exact h

/-- Translate a conflict-free matching of retained stars to the
deterministic input of reserve completion. Marked vertices in this
interface are the marked vertices of role U. -/
def mainMatchingData (chosen : List outcome.Retained) (matching : outcome.retainedHost.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => outcome.conflict.adjacent i j = false)) (ordinary : C → Prop)
    (hOrdinary : ∀ (i : Fin n) (j : Fin (family.operations i).size),
      ordinary ((family.operations i).labelAt j).2 ↔ (family.operations i).isTarget j) :
    MainMatchingData old missing (outcome.Chosen chosen) := by
  let ops := outcome.chosenOps chosen
  let uses (i : outcome.Chosen chosen) (s : OperationSlot V) := s ∈ publicSlots (ops i)
  have hPerm (i : outcome.Chosen chosen) :=
    (main_permitted_iff G.vertexIndex (ops i) outcome.ambientBits).mp (outcome.permitted i.val)
  have hPath (p : StarOperation.Position ops) (last : p.nextLeaf = none) : IsPath (ops p.operation) :=
    ⟨p.index, outcome.terminal_next_eq_none p last⟩
  refine {
    ops := ops
    cycle i := ¬ IsPath (ops i)
    marked := outcome.marked
    ordinary := ordinary
    forward := outcome.forward
    orientation := outcome.forward_asymm
    directed := ?_
    usesSlot := uses
    gammaSlot := outcome.gammaSlot
    matching := ?_
    target_slot := ?_
    center_slot := ?_
    gamma_slot := ?_
    gamma_unmarked := ?_
    unique_terminal := fun i => family.oneTerminal i.val.val
    center_unmarked := ?_
    cycle_ordinary := ?_
    ordinary_target := fun p => hOrdinary p.operation.val.val p.index
    color_compatible := ?_
  }
  · intro p
    exact ⟨G.adj_ne p.adj, (hPerm p.operation).2.2.2.2 p.index⟩
  · intro i j s hi hj
    by_contra hne
    have hDiff : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have hNo := outcome.chosen_disjoint matching i.property j.property hDiff (Sum.inl s)
      ((outcome.contains_public_iff i.val s).mpr hi)
    rw [(outcome.contains_public_iff j.val s).mpr hj] at hNo
    contradiction
  · intro i x
    change OperationSlot.target x ∈ publicSlots (ops i) ↔ _
    rw [target_mem_publicSlots]
    constructor
    · rintro ⟨j, hj, ht⟩
      exact ⟨⟨i,j⟩, rfl, hj, ht⟩
    · rintro ⟨⟨j,k⟩, hj, hl, ht⟩
      change j = i at hj
      subst j
      exact ⟨k, hl, ht⟩
  · intro p hp
    exact (shared_mem_publicSlots _ _).mpr (Or.inl ⟨of_not_not hp, rfl⟩)
  · intro p x last hx
    rcases hx with rfl | rfl
    · have hR : outcome.ambientBits (roleSite (G := G) p.center) = true := (hPerm _).2.1 (hPath p last)
      change outcome.gammaSlot _ ∈ publicSlots (ops p.operation)
      rw [gammaSlot, if_pos hR]
      exact (shared_mem_publicSlots _ _).mpr (Or.inl ⟨hPath p last, rfl⟩)
    · have hR := outcome.terminal_leaf_role p last
      by_cases ht : p.IsTarget
      · rw [if_pos ht] at hR
        have hFalse : ¬ outcome.ambientBits (roleSite (G := G) p.leaf) = true := by rw [hR]; decide
        change outcome.gammaSlot _ ∈ publicSlots (ops p.operation)
        rw [gammaSlot, if_neg hFalse]
        exact (target_mem_publicSlots _ _).mpr ⟨p.index, rfl, ht⟩
      · rw [if_neg ht] at hR
        change outcome.gammaSlot _ ∈ publicSlots (ops p.operation)
        rw [gammaSlot, if_pos hR]
        exact (shared_mem_publicSlots _ _).mpr (Or.inr ⟨p.index, rfl, ht⟩)
  · intro p x last hx hMark
    rcases hx with rfl | rfl
    · have hMarkFalse : outcome.ambientBits (markSite (G := G) p.center) = false := (hPerm _).1
      have hm := hMark.2
      rw [hMarkFalse] at hm
      contradiction
    · by_cases ht : p.IsTarget
      · have hR := outcome.terminal_leaf_role p last
        rw [if_pos ht] at hR
        have hr := hMark.1
        rw [hR] at hr
        contradiction
      · have hM : outcome.ambientBits (markSite (G := G) p.leaf) = false := (hPerm _).2.2.2.1 p.index ht
        have hm := hMark.2
        rw [hM] at hm
        contradiction
  · intro p hp
    have hM : outcome.ambientBits (markSite (G := G) p.center) = false := (hPerm _).1
    have hm := hp.2
    rw [hM] at hm
    contradiction
  · intro p cycle
    apply (hOrdinary p.operation.val.val p.index).mpr
    cases hn : (ops p.operation).next p.index with
    | none => exact (cycle ⟨p.index, hn⟩).elim
    | some j => exact (ops p.operation).internal_target hn
  · intro p q distinct ht ht' adjacent sameColor
    have hne : p.operation.val ≠ q.operation.val := fun e => distinct (Subtype.ext e)
    have hAvoid := outcome.chosen_noConflicts compatible p.operation.property q.operation.property hne
    have hD := outcome.chosen_disjoint matching p.operation.property q.operation.property hne
    have hLabP : (p.leaf, p.releasedColor) ∈ outcome.retainedLabels p.operation.val :=
      ((ops p.operation).mem_targetLabels _).mpr ⟨p.index, ht, rfl⟩
    have hLabQ : (q.leaf, p.releasedColor) ∈ outcome.retainedLabels q.operation.val := by
      rw [sameColor]
      exact ((ops q.operation).mem_targetLabels _).mpr ⟨q.index, ht', rfl⟩
    have hAdj := (outcome.conflict_iff p.operation.val q.operation.val).mpr
      ⟨hne, hD, p.leaf, q.leaf, p.releasedColor, hLabP, hLabQ, adjacent⟩
    rw [hAdj] at hAvoid
    contradiction

end CandidateOutcome
end
end WeakTotalColoring.WeightedStars

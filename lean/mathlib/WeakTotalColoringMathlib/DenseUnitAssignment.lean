import WeakTotalColoringMathlib.DenseUnitReplay

namespace WeakTotalColoring.DenseAssignments

open EntropyReplay
open scoped Classical BigOperators
noncomputable section

universe u v w a z
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Fintype B]

omit [DecidableEq C] [Fintype C] in
theorem exists_paletteEmbedding {Q : Nat} (palette : Finset C) (enough : Q ≤ palette.card) :
    ∃ choices : Fin Q ↪ C, ∀ i, choices i ∈ palette := by
  obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq enough
  let e : Fin Q ≃ ↥subset := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, count])
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => included (e i).2⟩

private def choosePalette {Q : Nat} (fallback : Fin Q ↪ C) (palette : Finset C) : Fin Q ↪ C :=
  if enough : Q ≤ palette.card then (exists_paletteEmbedding palette enough).choose else fallback

omit [DecidableEq C] [Fintype C] in
private theorem choosePalette_mem {Q : Nat} (fallback : Fin Q ↪ C) (palette : Finset C)
    (enough : Q ≤ palette.card) (i : Fin Q) : choosePalette fallback palette i ∈ palette := by
  simp only [choosePalette, dif_pos enough]
  exact (exists_paletteEmbedding palette enough).choose_spec i

/-- Select from actual state-dependent lists when a mark consists of the
variable and its chosen option. -/
theorem exists_weighted_palette_assignment {T : Type z} [Fintype T]
    (weight : T → UnitMark U C → Nat) {Q W L M R J A : Nat}
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : A ≤ 2^(J+1))
    (next : Finset U → U) (fresh : ∀ assigned, assigned ≠ Finset.univ → next assigned ∉ assigned)
    (fallback : Fin Q ↪ C)
    (valid : (U → Option C) → Prop) (initial : valid fun _ => none)
    (erasePreserves : ∀ {s t}, valid t → (∀ v c, s v = some c → t v = some c) → valid s)
    (palette : (U → Option C) → U → Finset C)
    (enough : ∀ s, valid s → (∀ t, optionScore weight s t ≤ L) →
      ∀ v, s v = none → Q ≤ (palette s v).card)
    (writePreserves : ∀ s v c, valid s → s v=none → c ∈ palette s v → valid (setUnitColor s v c))
    (maxWeight : ∀ t m, weight t m ≤ W)
    (mass : ∀ t, (∑ m ∈ optionMarks weight t, weight t m) ≤ M)
    (localSlots : ∀ v, (∑ key : T × DyadicBin W,
      (freshMarks Prod.fst (marksInBin (optionMarks weight) weight) v key).card) ≤ A) :
    ∃ colors : U → Option C, (∀ u, ∃ c, colors u = some c) ∧ valid colors ∧
      ∀ t, optionScore weight colors t ≤ L := by
  let choices : (U → Option C) → U → Fin Q ↪ C := fun s v => choosePalette fallback (palette s v)
  let rule := unitReplayRule next choices
  let feasible := fun s => valid (unitColors s) ∧ entriesIdentified s
  let contributes := optionContributor weight
  let all := optionMarks weight
  have initialFeasible : feasible fun _ => none := by
    refine ⟨initial, ?_⟩
    intro v e h
    cases h
  have restricts {a b : UnitAssignment U C} (validB : feasible b)
      (keeps : ∀ v e, a v = some e → b v = some e) : feasible a := by
    refine ⟨erasePreserves validB.1 ?_, fun v e h => validB.2 v e (keeps v e h)⟩
    intro v c h
    obtain ⟨e, haveA, exactC⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨e,keeps v e haveA,exactC⟩
  have canChoose (s : UnitAssignment U C) (validS : feasible s) (incomplete : roster s ≠ Finset.univ)
      (scoreBound : ∀ t, weightedScore contributes weight s t ≤ L) (i : Fin Q) :
      s (rule.next s) = none ∧ feasible (written rule s i) := by
    have unsent := fresh (roster s) incomplete
    have empty : s (next (roster s)) = none := by
      cases h : s (next (roster s)) with
      | none => rfl
      | some e =>
        apply False.elim
        exact unsent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
    have emptyValue : unitColors s (next (roster s)) = none := by simp [unitColors,empty]
    have bounded (t : T) : optionScore weight (unitColors s) t ≤ L := by
      rw [← option_entry_score weight s validS.2]
      exact scoreBound t
    have legal := choosePalette_mem fallback _ (enough _ validS.1 bounded _ emptyValue) i
    refine ⟨empty, ?_, entriesIdentified_after_write next choices s i validS.2⟩
    rw [write_unitColors]
    exact writePreserves _ _ _ validS.1 emptyValue legal
  obtain ⟨s, complete, ok, scores⟩ := exists_complete_of_dyadic_scores W0 R0 budget margin supply low recordSlots
    rule next Prod.fst all contributes weight
    (fun t m present => ⟨(Finset.mem_filter.mp present).2,maxWeight t m⟩)
    mass
    localSlots feasible initialFeasible (fun h r => restricts h r)
    (fun _ _ _ _ entry => (optionContributor_valid weight entry).2.1)
    (fun _ _ _ _ entry =>
      let known := optionContributor_valid weight entry
      ⟨known.1,known.2.2⟩)
    (fun _ => rfl) canChoose
  refine ⟨unitColors s, ?_, ok.1, fun t => ?_⟩
  · intro v
    have present : v ∈ roster s := complete.symm ▸ Finset.mem_univ _
    cases h : s v with
    | none => simp [roster,h] at present
    | some e => exact ⟨e.value, by simp [unitColors,h]⟩
  · rw [← option_entry_score weight s ok.2]
    exact scores t

variable (G : Graph V) (blocks : B → Finset V) (missing : V → C) (light : B → V → Prop)
variable (layout : UnitLayout U V)

/-- Select colors for units with fixed sources, bounding both exterior
footprints and missing-color scores. -/
theorem exists_dense_unit_assignment {Q W L M R J A : Nat}
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : A ≤ 2^(J+1))
    (next : Finset U → U) (fresh : ∀ assigned, assigned ≠ Finset.univ → next assigned ∉ assigned)
    (fallback : Fin Q ↪ C)
    (valid : (U → Option C) → Prop) (initial : valid fun _ => none)
    (erasePreserves : ∀ {s t}, valid t → (∀ v c, s v = some c → t v = some c) → valid s)
    (palette : (U → Option C) → U → Finset C)
    (enough : ∀ s, valid s → (∀ t, unitScore G blocks missing light layout s t ≤ L) →
      ∀ v, s v = none → Q ≤ (palette s v).card)
    (writePreserves : ∀ s v c, valid s → s v=none → c ∈ palette s v → valid (setUnitColor s v c))
    (maxWeight : ∀ t m, unitWeight G blocks missing light layout t m ≤ W)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤ M)
    (localSlots : ∀ v, (∑ key : UnitTest B C × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (allUnitMarks G blocks missing light layout) (unitWeight G blocks missing light layout)) v key).card) ≤ A) :
    ∃ colors : U → Option C, (∀ u, ∃ c, colors u = some c) ∧ valid colors ∧
      ∀ t, unitScore G blocks missing light layout colors t ≤ L :=
  exists_weighted_palette_assignment (unitWeight G blocks missing light layout) W0 R0 budget margin supply low
    recordSlots next fresh fallback valid initial erasePreserves palette enough writePreserves maxWeight
    (fun t => (total_unitWeight_le_boundary G blocks missing light layout t).trans (boundary _)) localSlots

end
end WeakTotalColoring.DenseAssignments

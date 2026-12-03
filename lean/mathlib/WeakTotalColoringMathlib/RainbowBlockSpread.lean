import WeakTotalColoringMathlib.RainbowBlockFootprints

namespace WeakTotalColoring.Rainbow.BlockReplay

open EntropyReplay DenseAssignments
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype C] [Fintype B]
variable (G : Graph V) (blocks rows : B → Finset V)

/-- Entropy compression chooses one coloring of each residual
block from a state-dependent family of disjoint rainbow assignments.
Each erased block is recorded by a single row-color cell of its choice. -/
theorem exists_compatible_block_choices {Q W L M R J A : Nat}
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : A ≤ 2^(J+1))
    (next : Finset B → B) (fresh : ∀ s, s ≠ Finset.univ → next s ∉ s)
    (fallback : Fin Q ↪ Value V C)
    (valid : (B → Option (Value V C)) → Prop) (initial : valid fun _ => none)
    (erasePreserves : ∀ {s t}, valid t → (∀ b v, s b = some v → t b = some v) → valid s)
    (distinct : ∀ s, valid s → ∀ b v, s b = some v → distinctLabels v)
    (enough : ∀ s, valid s → (∀ t, footprint G blocks rows s t ≤ L) → ∀ b, s b = none →
      ∃ f : Family V C Q, ∀ i, valid (writeValue s b (f.choice i)))
    (rowDisjoint : ∀ ⦃b d⦄, b ≠ d → Disjoint (rows b) (rows d))
    (markCap : ∀ (t : B×C) (m : Mark B V C), markWeight G blocks rows t m ≤ W)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤ M)
    (localSlots : ∀ b, (∑ key : (B×C) × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (marks G blocks rows) (markWeight G blocks rows)) b key).card) ≤ A) :
    ∃ s : B → Option (Value V C), (∀ b, ∃ v, s b = some v) ∧ valid s ∧
      ∀ t, footprint G blocks rows s t ≤ L := by
  let eligibleFamily (s : B → Option (Value V C)) (b : B) :=
    ∃ f : Family V C Q, ∀ i, valid (writeValue s b (f.choice i))
  let select (s : B → Option (Value V C)) (b : B) : Option (Family V C Q) :=
    if h : eligibleFamily s b then some h.choose else none
  let rule := replayRule select fallback next
  let feasible (s : State B V C) := valid (values s) ∧ marksRecognized s
  let weight : B×C → Mark B V C → Nat := markWeight G blocks rows
  let hit : B×C → B → Entry (Value V C) (Mark B V C) → Option (Mark B V C) := contributor G blocks rows
  let all : B×C → Finset (Mark B V C) := marks G blocks rows
  have first : feasible fun _ => none := by
    refine ⟨initial,?_⟩
    intro b e impossible
    cases impossible
  have stays {s t : State B V C} (validT : feasible t) (kept : ∀ b e, s b=some e → t b=some e) :
      feasible s := by
    refine ⟨erasePreserves validT.1 ?_, fun b e shown => validT.2 b e (kept b e shown)⟩
    intro b v atB
    obtain ⟨e,contains,eq⟩ := Option.map_eq_some_iff.mp atB
    exact Option.map_eq_some_iff.mpr ⟨e,kept b e contains,eq⟩
  have score (s : State B V C) (legal : feasible s) (t : B×C) :
      footprint G blocks rows (values s) t = weightedScore hit weight s t :=
    footprint_eq_weightedScore G blocks rows s legal.2 (distinct _ legal.1) t
  have canWrite (s : State B V C) (legal : feasible s) (incomplete : roster s ≠ Finset.univ)
      (bound : ∀ t, weightedScore hit weight s t ≤ L) (i : Fin Q) :
      s (rule.next s) = none ∧ feasible (written rule s i) := by
    let b := next (roster s)
    have new : b ∉ roster s := fresh (roster s) incomplete
    have empty : s b = none := by
      cases entry : s b with
      | none => rfl
      | some val =>
        exact False.elim (new (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [entry]⟩))
    have existsFamily : eligibleFamily (values s) b :=
      enough (values s) legal.1 (fun t => (score s legal t).trans_le (bound t)) b (by simp [values,empty])
    have found : select (values s) b = some existsFamily.choose := dif_pos existsFamily
    refine ⟨empty,?_,marksRecognized_after_write select fallback next s i existsFamily.choose found legal.2⟩
    rw [values_after_write select fallback next s i existsFamily.choose found]
    exact existsFamily.choose_spec i
  obtain ⟨s,done,legal,bound⟩ := exists_complete_of_dyadic_scores W0 R0 budget margin supply low recordSlots
    rule next Prod.fst all hit weight
    (fun t m listed => ⟨(Finset.mem_filter.mp listed).2,markCap t m⟩)
    (fun t => (total_markWeight_le_boundary G blocks rows rowDisjoint t).trans (boundary t.1))
    localSlots feasible first (fun legalT keep => stays legalT keep)
    (fun t b e m found => (contributor_spec G blocks rows t b e m found).2.1)
    (fun t b e m found =>
      let proof := contributor_spec G blocks rows t b e m found
      ⟨proof.1,proof.2.2⟩)
    (fun _ => rfl) canWrite
  refine ⟨values s,?_,legal.1,fun t => (score s legal t).trans_le (bound t)⟩
  intro b
  have assigned : b ∈ roster s := done.symm ▸ Finset.mem_univ _
  cases st : s b with
  | none => simp [roster,st] at assigned
  | some e => exact ⟨e.value,by simp [values,st]⟩

end
end WeakTotalColoring.Rainbow.BlockReplay

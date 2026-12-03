import WeakTotalColoringMathlib.SparseStartupLaw
import WeakTotalColoringMathlib.VirtualProposalMarginals
import WeakTotalColoringMathlib.NarrowSparseLists

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open VirtualColoring PointChoices NarrowCells

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (owner : Fin n → Option B) (ownerSparse : ∀ x ∈ R.sparse, owner x = none)
    (ω : (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x)
    (absent : ∀ x, old.IsMissing x (missing x))

def rawOf (ω : (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x) :
    (x : Fin n) → RawDraw G bits M x :=
  fun x => (ω x).1.1

/-- A virtual head used by a source in the same dense block becomes
available when all virtual proposals from dense blocks are discarded. -/
def WithinBlockRequest (y : Fin n) : Prop :=
  ∃ b u, owner y = some b ∧ owner u = some b ∧
    drawnHead bits u (rawOf bits ω u) = y ∧ retainedAt old bits (rawOf bits ω) u

include ownerSparse in
theorem emptyHead_or_sameBlock_unused (y : Fin n)
    (free : ¬ headUsed old bits (rawOf bits ω) y ∨ WithinBlockRequest old bits owner ω y)
    (x : Fin n) : (startupSelection old R missing bits ω absent).head x ≠ some y := by
  intro arc
  have h := (selection_head_iff old R missing (proposalsOf old bits (rawOf bits ω))
    (fun v w => earlierDraw bits (rawOf bits ω v) (rawOf bits ω w)) (fun x => (ω x).2.1)
    (fun x => (ω x).1.2) absent (proposalsOf_noTie old bits (rawOf bits ω)) x y).mp arc
  have uses : headUsed old bits (rawOf bits ω) y := ⟨x,h.2,h.1.2⟩
  rcases free with no | ⟨b,v,hy,hv,vHead,vRetained⟩
  · exact no uses
  · have same : x = v := (proposalsOf old bits (rawOf bits ω)).retains_distinct_heads _
      (proposalsOf_noTie old bits (rawOf bits ω)) h.1.2 vRetained (h.2.trans vHead.symm)
    have hx := ownerSparse x h.1.1.1
    rw [same,hv] at hx
    contradiction

def NoRetainedNeighbor (x : Fin n) (c : Fin (D+1)) : Prop :=
  ∀ z, G.Adj x z → retainedAt old bits (rawOf bits ω) z → drawnColor old bits z (rawOf bits ω z) ≠ c

def ExtraOption (x : Fin n) (c : Fin (D+1)) (y : Fin n) : Prop :=
  (R.heavyBlocks x).Nonempty ∧ WithinBlockRequest old bits owner ω y ∧ (ω x).2.2 c = true

/-- The exact sparse option test before narrow cells occupy more heads or
create more colored neighbors. -/
structure Available (x : Fin n) (c : Fin (D+1)) (y : Fin n) : Prop where
  sparse : x ∈ R.sparse
  source_open : ¬ (startupSelection old R missing bits ω absent).Domain x
  old_cell : old.HeadCell x c y
  crosses : bits x ≠ bits y
  allowed_color : c ∉ R.forbidden x
  avoids_assigned : ∀ z, (R.augmented G).Adj z x → (startupSelection old R missing bits ω absent).colors.color z ≠ some c
  avoids_virtual : NoRetainedNeighbor old bits ω x c
  option_case : ¬ headUsed old bits (rawOf bits ω) y ∨ ExtraOption old R bits owner ω x c y

def rowCandidates (x : Fin n) : Finset (Fin (D+1) × Fin n) :=
  Finset.univ.filter (fun p => Available old R missing bits owner ω absent x p.1 p.2)

def initialTable : OptionTable old where
  row x := (rowCandidates old R missing bits owner ω absent x).toList
  distinct x := Finset.nodup_toList _
  oldCell := by
    intro x c y h
    have entry := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
    exact entry.old_cell

theorem mem_initialTable_row (x : Fin n) (c : Fin (D+1)) (y : Fin n) :
    (c,y) ∈ (initialTable old R missing bits owner ω absent).row x ↔ Available old R missing bits owner ω absent x c y := by
  simp only [initialTable,rowCandidates,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]

local notation "A" => initialTable old R missing bits owner ω absent
local notation "early" => startupSelection old R missing bits ω absent

theorem initialTable_available (e : (A).Id) : Available old R missing bits owner ω absent ((A).source e) ((A).color e) ((A).head e) := by
  apply (mem_initialTable_row old R missing bits owner ω absent _ _ _).mp
  exact List.mem_iff_get.mpr ⟨e.2,Prod.eta _⟩

include ownerSparse in
theorem initialTable_sparseKeep (e : (A).Id) :
    (A).sparseKeep (R.sourceGraph G) R.sparse early (Layout.Result.blankSelection old) bits e = true := by
  have h := initialTable_available old R missing bits owner ω absent e
  apply decide_eq_true
  refine ⟨h.sparse,h.source_open,⟨h.crosses,fun x adj => h.avoids_assigned x
    ((R.sourceGraph_adj_iff x _).mp adj).2.2,?_,?_,?_⟩⟩
  · simp [Layout.Result.blankSelection,Selection.ofMissing]
  · obtain hFree | hExtra := h.option_case
    · exact emptyHead_or_sameBlock_unused old R missing bits owner ownerSparse ω absent ((A).head e) (.inl hFree)
    · exact emptyHead_or_sameBlock_unused old R missing bits owner ownerSparse ω absent ((A).head e) (.inr hExtra.2.1)
  · simp [Layout.Result.blankSelection,Selection.ofMissing]

include ownerSparse in
theorem initialTable_survivingIndices_length (x : Fin n) :
    ((A).survivingIndices ((A).sparseKeep (R.sourceGraph G) R.sparse early (Layout.Result.blankSelection old) bits) x).length =
      ((A).row x).length := by
  unfold OptionTable.survivingIndices
  rw [List.filter_eq_self.mpr (fun i _ => initialTable_sparseKeep old R missing bits owner ownerSparse ω absent ⟨x,i⟩),
    List.length_finRange]

theorem initialTable_row_length_eq (x : Fin n) :
    ((A).row x).length = (rowCandidates old R missing bits owner ω absent x).card :=
  Finset.length_toList _

end
end WeakTotalColoring.SparseStartup

import WeakTotalColoringMathlib.SparseStartupTests
import WeakTotalColoringMathlib.NarrowHandoff

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability PointChoices VirtualColoring NarrowCells

universe u
variable {B : Type u} [DecidableEq B] [Fintype B] {n D M P : ℕ} {G : Graph (Fin n)}
    (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D) (missing : Fin n → Fin (D+1))
    (bits : Fin n → Bool) (absent : ∀ x, old.IsMissing x (missing x)) (owner : Fin n → Option B)
    (quota : Fin n → ℕ) (slack : Rat) (L : Layout B (Fin n) (Fin (D+1)))

local notation "J" => R.sourceGraph G
local notation "table" => (fun ω => initialTable old R missing bits owner ω absent)
local notation "early" => (fun ω => startupSelection old R missing bits ω absent)

/-- The output of the simultaneous proposal and narrow-cell selection,
including the prescribed, trimmed lists for the sparse option lemma. -/
structure PreparedStartup (d K Kmiss Amax Cmax : ℕ) where
  ω : OptionSample G bits D M P
  narrow : L.Result old (early ω)
  lists : (table ω).SparseLists J R.sparse (early ω) narrow.selection bits
  scores : L.PaperScoreBounds old (early ω) R.sparse missing D K Kmiss Amax Cmax (2/(d:Rat)) narrow
  exact_quota : ∀ x, lists.quota x = activeQuota old R missing bits absent quota ω x
  heads : ∀ y, lists.prepared.headLoad y ≤ 1-slack
  conflicts : ∀ x c, lists.prepared.conflictLoad J x c ≤ 1-slack

/-- Trim a checked initial sample after any narrow selection that respects
the prescribed deletion margin. -/
def preparedStartup_of_avoids
    (ownerSparse : ∀ x ∈ R.sparse, owner x = none) (margin : Fin n → ℕ) (d K Kmiss Amax Cmax : ℕ)
    (quotaPos : ∀ x ∈ R.sparse, 0 < quota x) (sparseOutside : ∀ x ∈ R.sparse, ∀ b, x ∉ L.block b)
    (scoreMargin : ∀ x ∈ R.sparse,
      16*Real.exp 1*(2/(d:ℝ))*(Cmax:ℝ)*((∑ b, L.degreeInto (G := G) b x : ℕ):ℝ) +
        8*((Layout.scoreWitnessSize (Amax*(4*D)):ℝ)+1) ≤ (margin x : ℝ))
    (ω : OptionSample G bits D M P) (narrow : L.Result old (early ω))
    (scores : L.PaperScoreBounds old (early ω) R.sparse missing D K Kmiss Amax Cmax (2/(d:Rat)) narrow)
    (initialGood : ∀ t : InitialTest n D, initialBad old R missing bits absent owner quota margin slack t ω = false) :
    PreparedStartup old R missing bits absent owner quota slack L (M := M) (P := P) d K Kmiss Amax Cmax := by
  let effective := activeQuota old R missing bits absent quota ω
  have origins := startupSelection_origins old R missing bits ω absent
  have cutting : (early ω).Crosses bits := selection_crosses old R missing (proposalsOf old bits (rawOf bits ω))
    (fun x y => earlierDraw bits (rawOf bits ω x) (rawOf bits ω y)) (fun x => (ω x).2.1) (fun x => (ω x).1.2)
    absent (proposalsOf_noTie old bits (rawOf bits ω))
  have bounds := initialBounds_of_avoids old R missing bits absent owner quota margin slack ω initialGood
  have enoughBefore (x : Fin n) (active : 0 < effective x) : effective x+margin x ≤
      ((table ω).survivingIndices ((table ω).sparseKeep J R.sparse (early ω) (Layout.Result.blankSelection old) bits) x).length := by
    rw [initialTable_survivingIndices_length old R missing bits owner ownerSparse ω absent x]
    exact bounds.1 x active
  have marginOK (x : Fin n) (active : 0 < effective x) :
      L.selectedScore old (early ω) missing (.blockedColor x) narrow +
        L.selectedScore old (early ω) missing (.occupiedHead x) narrow ≤ margin x := by
    have sparse := ((activeQuota_pos old R missing bits absent quota ω quotaPos x).mp active).1
    have hScore := scores.1 x sparse
    rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at hScore
    exact_mod_cast hScore.trans (scoreMargin x sparse)
  let lists := narrow.sparseListsOfMargin (table ω) J R.sparse bits effective margin missing
    (activeQuota_pos old R missing bits absent quota ω quotaPos) enoughBefore marginOK
    origins.sparse_only sparseOutside cutting (fun _ _ edge hx hy => R.sourceGraph_contains hx hy edge)
  exact ⟨ω,narrow,lists,scores,(fun _ => rfl),fun y => (lists.prepared_headLoad_le y).trans (bounds.2.1 y),
    fun x c => (lists.prepared_conflictLoad_le x c).trans (bounds.2.2 x c)⟩

/-- Turn checked tail bounds for the actual initial tests into post-narrow
lists. The load bounds survive deletion and trimming with fixed quotas. -/
theorem exists_prepared_startup
    (trials : (x : Fin n) → FiniteProbability (StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x))
    (ownerSparse : ∀ x ∈ R.sparse, owner x = none)
    (margin : Fin n → ℕ) (width : B → ℕ) (d K Kmiss Amax Cmax U Jdegree : ℕ) (mass : Rat)
    (geo : L.NarrowGeometry old R.sparse missing width d K Kmiss Amax Cmax)
    (augDegree : ∀ x, (R.augmented G).degree x ≤ Jdegree)
    (blockSize : ∀ b, 0 < L.need b → (L.block b).card ≤ U)
    (quotaPos : ∀ x ∈ R.sparse, 0 < quota x)
    (scoreMargin : ∀ x ∈ R.sparse,
      16*Real.exp 1*(2/(d:ℝ))*(Cmax:ℝ)*((∑ b, L.degreeInto (G := G) b x : ℕ):ℝ) +
        8*((Layout.scoreWitnessSize (Amax*(4*D)):ℝ)+1) ≤ (margin x : ℝ))
    (rawLossTail : ∀ b, 0 < L.need b → ∀ kind,
      (independentTrials trials).mass (fun ω => rawLossBad old bits L R.sparse missing kind b (fun x => (ω x).1)) ≤ mass)
    (initialTail : ∀ t : InitialTest n D,
      (independentTrials trials).mass (initialBad old R missing bits absent owner quota margin slack t) ≤ mass)
    (small : 4*mass*(((max (U*D) ((Jdegree+1)^5))*(3*D+((Jdegree+1)^5)*(D+3)) : ℕ) + 1 : Rat) ≤ 1) :
    Nonempty (PreparedStartup old R missing bits absent owner quota slack L (M := M) (P := P) d K Kmiss Amax Cmax) := by
  obtain ⟨ω,initialGood,narrow,scores⟩ := L.exists_joint_narrow_result old R.sparse missing bits trials (fun _ r => r.1)
    (Finset.univ : Finset (InitialTest n D)) (initialScope (G := G) R)
    (initialBad old R missing bits absent owner quota margin slack) U ((Jdegree+1)^5) (((Jdegree+1)^5)*(D+3)) mass
    blockSize (fun t _ => initialScope_card_le R Jdegree augDegree t) (initialScope_sites_le R Jdegree augDegree)
    (fun t _ => initialBad_dependsOn old R missing bits absent owner quota margin slack t)
    rawLossTail (fun t _ => initialTail t) small early (fun ω _ => startupSelection_origins old R missing bits ω absent)
    width d K Kmiss Amax Cmax geo
  exact ⟨preparedStartup_of_avoids old R missing bits absent owner quota slack L ownerSparse margin d K Kmiss Amax Cmax
    quotaPos geo.sparse_outside scoreMargin ω narrow scores (fun t => initialGood t (Finset.mem_univ _))⟩

variable {old R missing bits absent owner quota slack L} {d K Kmiss Amax Cmax : ℕ}
    (out : PreparedStartup old R missing bits absent owner quota slack L (M := M) (P := P) d K Kmiss Amax Cmax)

omit [DecidableEq B] in
theorem PreparedStartup.finish_options (choice : out.lists.prepared.Outcome)
    (valid : out.lists.prepared.CompatibleSelection (R.sourceGraph G) choice) :
    ∃ completion : OptionTable.SparseCompletion R.sparse (early out.ω) out.narrow.selection bits,
      (∀ {x y c}, (R.sourceGraph G).Adj x y → completion.selection.colors.color x = some c →
          completion.selection.colors.color y = some c → False) ∧
      ∀ {x c}, completion.selection.colors.color x = some c → c ∉ R.forbidden x := by
  let raw := rawOf bits out.ω
  let proposed := proposalsOf old bits raw
  let time (x y : Fin n) := earlierDraw bits (raw x) (raw y)
  let priority (x : Fin n) := (out.ω x).2.1
  let coin (x : Fin n) := (out.ω x).1.2
  have noTie : proposed.NoConflictingTie time := proposalsOf_noTie old bits raw
  refine ⟨out.lists.finish valid, ?_, ?_⟩
  · exact out.lists.finish_proper_source_graph valid (fun {x y c} adj =>
      selection_proper_augmented old R missing proposed time priority coin absent noTie
        ((R.sourceGraph_adj_iff x y).mp adj).2.2)
  · exact out.lists.finish_avoids_bans valid R.forbidden
      (selection_avoids_bans old R missing proposed time priority coin absent noTie)
      (fun e => (initialTable_available old R missing bits owner out.ω absent e).allowed_color)

end
end WeakTotalColoring.SparseStartup

import WeakTotalColoringMathlib.OptionWeightedSelection
import WeakTotalColoringMathlib.SparseWeightedTestFamily
import WeakTotalColoringMathlib.SparseStartupHandoff
import WeakTotalColoringMathlib.SparseScoreTotals

namespace WeakTotalColoring.SparseStartup

open FiniteProbability PointChoices VirtualColoring NarrowCells OptionTable GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u

section Prepared

variable {B : Type u} [DecidableEq B] [Fintype B] {n D M P : Nat} {G : Graph (Fin n)}
    {old : EdgeColoring G (Fin (D+1))} {R : Restrictions B n D} {missing : Fin n → Fin (D+1)}
    {bits : Fin n → Bool} {absent : ∀ x, old.IsMissing x (missing x)} {owner : Fin n → Option B}
    {quota : Fin n → Nat} {slack : ℚ} {L : Layout B (Fin n) (Fin (D+1))} {d K Kmiss Amax Cmax : Nat}
    (out : PreparedStartup old R missing bits absent owner quota slack L (M := M) (P := P) d K Kmiss Amax Cmax)

omit [DecidableEq B] in
theorem PreparedStartup.option_row_lower (lower : ∀ x ∈ R.sparse, D ≤ 10*quota x)
    (x : Fin n) (live : 0 < (out.lists.prepared.row x).length) :
    D ≤ 10*(out.lists.prepared.row x).length := by
  rw [out.lists.prepared_length, out.exact_quota] at live ⊢
  by_cases active : x ∈ R.sparse ∧ ¬ (startupSelection old R missing bits out.ω absent).Domain x
  · simpa only [activeQuota,if_pos active] using lower x active.1
  · simp only [activeQuota,if_neg active,Nat.lt_irrefl] at live

omit [DecidableEq B] in
/-- Carry the exact weighted option scores to the completed sparse
coloring, with the contribution of the earlier assignments. -/
theorem PreparedStartup.finish_options_with_scores
    (light : B → Fin n → Prop) (T : Finset (B × SparseScore (D+1))) (bound : Nat)
    (choice : out.lists.prepared.Outcome)
    (valid : out.lists.prepared.CompatibleSelection (R.sourceGraph G) choice)
    (scores : ∀ t ∈ T, out.lists.prepared.selectedScore choice
      (out.lists.prepared.sparseOptionCoefficient L.block light missing t) ≤ bound) :
    ∃ completion : OptionTable.SparseCompletion R.sparse
        (startupSelection old R missing bits out.ω absent) out.narrow.selection bits,
      (∀ {x y c}, (R.sourceGraph G).Adj x y → completion.selection.colors.color x = some c →
          completion.selection.colors.color y = some c → False) ∧
      (∀ {x c}, completion.selection.colors.color x = some c → c ∉ R.forbidden x) ∧
      ∀ t ∈ T, sparseSelectionScore completion.selection (L.block t.1) (light t.1) missing t.2 ≤
        sparseSelectionScore (startupSelection old R missing bits out.ω absent)
          (L.block t.1) (light t.1) missing t.2+bound := by
  let raw := rawOf bits out.ω
  let proposed := proposalsOf old bits raw
  let time (x y : Fin n) := earlierDraw bits (raw x) (raw y)
  let priority (x : Fin n) := (out.ω x).2.1
  let coin (x : Fin n) := (out.ω x).1.2
  have noTie : proposed.NoConflictingTie time := proposalsOf_noTie old bits raw
  refine ⟨out.lists.finish valid,?_,?_,?_⟩
  · exact out.lists.finish_proper_source_graph valid (fun {x y c} adj =>
      selection_proper_augmented old R missing proposed time priority coin absent noTie
        ((R.sourceGraph_adj_iff x y).mp adj).2.2)
  · exact out.lists.finish_avoids_bans valid R.forbidden
      (selection_avoids_bans old R missing proposed time priority coin absent noTie)
      (fun e => (initialTable_available old R missing bits owner out.ω absent e).allowed_color)
  · intro t tm
    rw [out.lists.finish_score_eq valid (L.block t.1) (light t.1) missing t.2]
    exact Nat.add_le_add le_rfl (scores t tm)

end Prepared

set_option maxHeartbeats 500000 in
/-- A prepared start-up sample and its post-narrow sparse lists admit a
completion that simultaneously respects the score tests for all blocks. -/
theorem eventually_complete_sparse_with_scores (scale C logPower slackPower : Nat)
    (scaleLarge : 6560 ≤ scale) (slackScale : 32768*slackPower ≤ scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧
      ∀ {B : Type u} [DecidableEq B] [Fintype B] {n D M P : Nat} {G : Graph (Fin n)}
        {old : EdgeColoring G (Fin (D+1))} {R : Restrictions B n D} {missing : Fin n → Fin (D+1)}
        {bits : Fin n → Bool} {absent : ∀ x, old.IsMissing x (missing x)} {owner : Fin n → Option B}
        {quota : Fin n → Nat} {slack : ℚ} {L : Layout B (Fin n) (Fin (D+1))} {d K Kmiss Amax Cmax : Nat},
        D₀ ≤ D → (∀ x, G.degree x ≤ D) → (∀ x, (R.sourceGraph G).degree x ≤ 2*D) →
        (∀ x ∈ R.sparse, D ≤ 10*quota x) →
        1/(dyadicDegreeRoot D scale : ℚ)^slackPower ≤ slack → slack ≤ 1 →
        ∀ (out : PreparedStartup old R missing bits absent owner quota slack L (M := M) (P := P) d K Kmiss Amax Cmax)
          (light : B → Fin n → Prop) (T : Finset (B × SparseScore (D+1))) (missingCap lightCap : Nat),
        (∀ ⦃b b'⦄, b ≠ b' → Disjoint (L.block b) (L.block b')) →
        (∀ b, (sparseBoundary G R.sparse (L.block b)).card*dyadicDegreeRoot D scale^400 ≤ C*D^2) →
        (∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ missingCap) →
        (∀ b x, x ∈ R.sparse → light b x → (neighbors G x ∩ L.block b).card ≤ lightCap) →
        0 < missingCap → missingCap ≤ (D.log2+1)^logPower →
        0 < lightCap → lightCap*dyadicDegreeRoot D scale^20 ≤ (C+1)*D →
        ∃ completion : OptionTable.SparseCompletion R.sparse
            (startupSelection old R missing bits out.ω absent) out.narrow.selection bits,
          (∀ {x y c}, (R.sourceGraph G).Adj x y → completion.selection.colors.color x = some c →
            completion.selection.colors.color y = some c → False) ∧
          (∀ {x c}, completion.selection.colors.color x = some c → c ∉ R.forbidden x) ∧
          ∀ t ∈ T, sparseSelectionScore completion.selection (L.block t.1) (light t.1) missing t.2 ≤
            sparseSelectionScore (startupSelection old R missing bits out.ω absent)
              (L.block t.1) (light t.1) missing t.2+(dyadicDegreeRoot D scale)^(scale-8) := by
  obtain ⟨cutoff,positive,chooser⟩ := eventually_choose_weighted_options scale C 2 logPower scaleLarge
  refine ⟨max 3 cutoff,positive.trans_le (le_max_right _ _),?_⟩
  intro B _ _ n D M P G old R missing bits absent owner quota slack L d K Kmiss Amax Cmax
    enough degree sourceDegree minimum slackLower slack1 out light T missingCap lightCap disjoint boundary
    missingBound lightBound missing0 missingSize light0 lightSize
  let A := out.lists.prepared
  let param := sparseWeightParameters (q := D+1) G R.sparse L.block D missingCap lightCap
  let coeff := A.sparseOptionCoefficient L.block light missing
  have valid := A.sparseWeightParameters_valid R.sparse L.block disjoint light missing T D missingCap lightCap
    degree out.lists.prepared_source missingBound lightBound
  have multi : param.multiplicity ≤ D^2 := by
    have D3 : 3 ≤ D := (le_max_left _ _).trans enough
    change 1+2*D ≤ D^2
    exact (by omega : 1+2*D ≤ 3*D).trans
      (by simpa only [pow_two] using Nat.mul_le_mul_right D D3)
  have cap0 (t : B × SparseScore (D+1)) (_ : t ∈ T) : 0 < param.cap t := by
    obtain ⟨b,k⟩ := t
    cases k <;> simp [param,sparseWeightParameters,missing0,light0]
  have shapes (t : B × SparseScore (D+1)) (_ : t ∈ T) :
      if (param.color t).isSome then param.cap t*dyadicDegreeRoot D scale^20 ≤ (C+1)*D
        else param.cap t ≤ (D.log2+1)^logPower := by
    obtain ⟨b,k⟩ := t
    cases k with
    | incomingHead => exact Nat.one_le_pow _ _ (by omega)
    | missingColor => exact missingSize
    | lightColor c => exact lightSize
  have start : optionSlackLower D ≤ slack :=
    (optionSlackLower_le_inverse_root slackScale).trans slackLower
  obtain ⟨choice,compat,bounds⟩ := chooser ((le_max_right _ _).trans enough) A (R.sourceGraph G)
    degree sourceDegree le_rfl (out.option_row_lower minimum) start slack1 out.heads out.conflicts
    T param coeff valid multi cap0 (fun t _ => boundary t.1) shapes
  exact out.finish_options_with_scores light T _ choice compat bounds

end

end WeakTotalColoring.SparseStartup

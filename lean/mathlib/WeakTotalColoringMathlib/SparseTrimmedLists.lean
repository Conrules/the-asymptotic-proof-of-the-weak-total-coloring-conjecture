import WeakTotalColoringMathlib.OptionTrimming
import WeakTotalColoringMathlib.SparseOptionCompletion

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open PointChoices

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def quotaWeight (quota : Fin n → ℕ) (e : A.Id) : ℚ := 1 / (quota (A.source e) : ℚ)

def quotaHeadLoad (quota : Fin n → ℕ) (h : Fin n) : ℚ :=
  ∑ e ∈ A.headOptions h, A.quotaWeight quota e

def quotaConflictLoad (quota : Fin n → ℕ) (J : Graph (Fin n)) (x : Fin n) (c : Fin q) : ℚ :=
  ∑ e ∈ A.colorNeighbors J x c, A.quotaWeight quota e

theorem trim_weight_eq_quotaWeight (keep : A.Id → Bool) (quota : Fin n → ℕ)
    (enough : ∀ x, quota x ≤ (A.survivingIndices keep x).length)
    (e : (A.trim keep quota).Id) :
    (A.trim keep quota).weight e = A.quotaWeight quota (A.trimEmbedding keep quota e) := by
  unfold weight quotaWeight
  rw [A.trimEmbedding_source keep quota e, A.trim_size keep quota _ (enough _)]

/-- Removing blocked options and trimming to the prescribed sizes cannot
increase a head load when the original weights use those prescribed sizes. -/
theorem trim_headLoad_le_quotaHeadLoad (keep : A.Id → Bool) (quota : Fin n → ℕ)
    (enough : ∀ x, quota x ≤ (A.survivingIndices keep x).length) (h : Fin n) :
    (A.trim keep quota).headLoad h ≤ A.quotaHeadLoad quota h := by
  unfold headLoad quotaHeadLoad
  simp_rw [A.trim_weight_eq_quotaWeight keep quota enough]
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨e',hAt,rfl⟩ := Finset.mem_map.mp he
    apply A.mem_headOptions.mpr
    exact (A.trimEmbedding_head keep quota e').trans ((A.trim keep quota).mem_headOptions.mp hAt)
  · intro e _ _
    unfold quotaWeight
    positivity

/-- The same fixed-weight monotonicity holds for the color-conflict load. -/
theorem trim_conflictLoad_le_quotaConflictLoad (keep : A.Id → Bool) (quota : Fin n → ℕ)
    (enough : ∀ x, quota x ≤ (A.survivingIndices keep x).length) (J : Graph (Fin n)) (x : Fin n) (c : Fin q) :
    (A.trim keep quota).conflictLoad J x c ≤ A.quotaConflictLoad quota J x c := by
  unfold conflictLoad quotaConflictLoad
  simp_rw [A.trim_weight_eq_quotaWeight keep quota enough]
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨e',hAt,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨adj,color⟩ := (A.trim keep quota).mem_colorNeighbors.mp hAt
    exact A.mem_colorNeighbors.mpr ⟨by rwa [A.trimEmbedding_source],
      (A.trimEmbedding_color keep quota e').trans color⟩
  · intro e _ _
    unfold quotaWeight
    positivity

variable (J : Graph (Fin n)) (sparse : Finset (Fin n))
    (early narrow : Selection old) (bit : Fin n → Bool)

/-- Keep exactly options whose sources remain uncolored and which obey
all fixed narrow restrictions, all earlier sparse restrictions, and the cut. -/
def sparseKeep (e : A.Id) : Bool :=
  decide (A.source e ∈ sparse ∧ ¬ early.Domain (A.source e) ∧
    A.SparseOptionAllowed (J := J) early narrow bit e)

structure SparseLists where
  quota : Fin n → ℕ
  quota_pos : ∀ x, 0 < quota x ↔ x ∈ sparse ∧ ¬ early.Domain x
  enough : ∀ x, quota x ≤ (A.survivingIndices (A.sparseKeep J sparse early narrow bit) x).length
  early_domain : ∀ x, early.Domain x → x ∈ sparse
  narrow_domain : ∀ x, narrow.Domain x → x ∉ sparse
  early_cut : early.Crosses bit
  early_narrow : early.Compatibility narrow
  contains : ∀ x y, G.Adj x y → x ∈ sparse → y ∈ sparse → J.Adj x y

namespace SparseLists

variable {A J sparse early narrow bit} (data : A.SparseLists J sparse early narrow bit)

def prepared : OptionTable old :=
  A.trim (A.sparseKeep J sparse early narrow bit) data.quota

theorem prepared_length (x : Fin n) : (data.prepared.row x).length = data.quota x :=
  A.trim_size _ _ x (data.enough x)

theorem prepared_headLoad_le (h : Fin n) :
    data.prepared.headLoad h ≤ A.quotaHeadLoad data.quota h :=
  A.trim_headLoad_le_quotaHeadLoad _ _ data.enough h

theorem prepared_conflictLoad_le (x : Fin n) (c : Fin q) :
    data.prepared.conflictLoad J x c ≤ A.quotaConflictLoad data.quota J x c :=
  A.trim_conflictLoad_le_quotaConflictLoad _ _ data.enough J x c

theorem prepared_allowed (e : data.prepared.Id) :
    data.prepared.SparseOptionAllowed (J := J) early narrow bit e := by
  let keep := A.sparseKeep J sparse early narrow bit
  let e' := A.trimEmbedding keep data.quota e
  have survives : keep e' = true := A.liftTrim_survives keep data.quota e
  have h := (of_decide_eq_true survives).2.2
  have hSource := A.trimEmbedding_source keep data.quota e
  have hHead := A.trimEmbedding_head keep data.quota e
  have hColor := A.trimEmbedding_color keep data.quota e
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact hSource ▸ hHead ▸ h.crosses
  · intro x adj
    exact hColor ▸ h.early_color x (hSource.symm ▸ adj)
  · intro x adj
    exact hColor ▸ h.narrow_color x (hSource.symm ▸ adj)
  · intro x
    exact hHead ▸ h.early_head x
  · intro x
    exact hHead ▸ h.narrow_head x

theorem prepared_source (e : data.prepared.Id) : data.prepared.source e ∈ sparse := by
  have small : 0 < (data.prepared.row e.1).length := Nat.zero_lt_of_lt e.2.isLt
  rw [data.prepared_length] at small
  exact ((data.quota_pos e.1).mp small).1

/-- Convert a simultaneous selection on the prescribed sparse lists to
the sparse vertex coloring, extending the initial stage and ready for the
dense completion. This consumes any valid output of the option lemma. -/
def finish {choice : data.prepared.Outcome} (valid : data.prepared.CompatibleSelection J choice) :
    SparseCompletion sparse early narrow bit :=
  data.prepared.completeSparse valid
    (fun e f adj => data.contains _ _ adj (data.prepared_source e) (data.prepared_source f))
    sparse early narrow bit (fun x => data.prepared_length x ▸ data.quota_pos x)
    data.early_domain data.narrow_domain data.early_cut data.early_narrow
    (fun x e colored adj => data.contains _ _ adj
      (data.early_domain x colored) (data.prepared_source e)) data.prepared_allowed

theorem finish_color_cases {choice : data.prepared.Outcome} (valid : data.prepared.CompatibleSelection J choice)
    {x : Fin n} {c : Fin q} (colored : (data.finish valid).selection.colors.color x = some c) :
    early.colors.color x = some c ∨ ∃ i : Fin (data.prepared.row x).length,
      data.prepared.Selects choice ⟨x,i⟩ ∧ data.prepared.color ⟨x,i⟩ = c := by
  have containsAdjacency (e f : data.prepared.Id) (adj : G.Adj (data.prepared.source e) (data.prepared.source f)) :
      J.Adj (data.prepared.source e) (data.prepared.source f) :=
    data.contains _ _ adj (data.prepared_source e) (data.prepared_source f)
  change (early.colors.color x).or ((data.prepared.toPointChoices valid containsAdjacency).colors.color x) = some c at colored
  rcases Option.or_eq_some_iff.mp colored with before | ⟨_,after⟩
  · exact .inl before
  · exact .inr ((data.prepared.toPointChoices_color valid containsAdjacency x c).mp after)

/-- The completed sparse coloring also respects the augmented conflicts
used by the list selection. -/
theorem finish_proper_source_graph {choice : data.prepared.Outcome} (valid : data.prepared.CompatibleSelection J choice)
    (earlyProper : ∀ {x y c}, J.Adj x y → early.colors.color x = some c → early.colors.color y = some c → False)
    {x y : Fin n} {c : Fin q} (adj : J.Adj x y)
    (hx : (data.finish valid).selection.colors.color x = some c)
    (hy : (data.finish valid).selection.colors.color y = some c) : False := by
  rcases data.finish_color_cases valid hx with hx | ⟨i,selectedX,cx⟩
  · rcases data.finish_color_cases valid hy with hy | ⟨j,_,cy⟩
    · exact earlyProper adj hx hy
    · exact (data.prepared_allowed ⟨y,j⟩).early_color x adj (cy.symm ▸ hx)
  · rcases data.finish_color_cases valid hy with hy | ⟨j,selectedY,cy⟩
    · exact (data.prepared_allowed ⟨x,i⟩).early_color y (J.adj_symm adj) (cx.symm ▸ hy)
    · exact valid.color_compatible data.prepared selectedX selectedY adj (cx.trans cy.symm)

theorem finish_avoids_bans {choice : data.prepared.Outcome} (valid : data.prepared.CompatibleSelection J choice)
    (bans : Fin n → Finset (Fin q))
    (earlyAllowed : ∀ {x c}, early.colors.color x = some c → c ∉ bans x)
    (optionAllowed : ∀ e : A.Id, A.color e ∉ bans (A.source e))
    {x : Fin n} {c : Fin q} (colored : (data.finish valid).selection.colors.color x = some c) :
    c ∉ bans x := by
  rcases data.finish_color_cases valid colored with before | ⟨i,_,after⟩
  · exact earlyAllowed before
  · let e : data.prepared.Id := ⟨x,i⟩
    let original := A.trimEmbedding (A.sparseKeep J sparse early narrow bit) data.quota e
    have source : A.source original = x := A.trimEmbedding_source _ _ e
    have color : A.color original = c := (A.trimEmbedding_color _ _ e).trans after
    exact source ▸ color ▸ optionAllowed original

theorem exists_finish_of_terminal_loads
    (heads : ∀ h, A.quotaHeadLoad data.quota h ≤ 3/50)
    (colors : ∀ x c, A.quotaConflictLoad data.quota J x c ≤ 3/50) :
    Nonempty (SparseCompletion sparse early narrow bit) := by
  obtain ⟨choice, valid⟩ := data.prepared.exists_terminal_selection J
    (fun h => (data.prepared_headLoad_le h).trans (heads h))
    (fun x c => (data.prepared_conflictLoad_le x c).trans (colors x c))
  exact ⟨data.finish valid⟩

end SparseLists
end
end WeakTotalColoring.OptionTable

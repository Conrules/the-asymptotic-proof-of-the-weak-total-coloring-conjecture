import WeakTotalColoringMathlib.NarrowSparseLoss

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem survivingIndices_length_eq (keep : A.Id → Bool) (x : Fin n) :
    (A.survivingIndices keep x).length =
      ((A.sourceOptions x).filter (fun e => keep e = true)).card := by
  let embed : Fin (A.row x).length ↪ A.Id :=
    ⟨fun i => ⟨x,i⟩, fun i j h => by
      have eq : (⟨x,i⟩ : A.Id) = ⟨x,j⟩ := h
      exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩
  let kept := (Finset.univ : Finset (Fin (A.row x).length)).filter (fun i => keep ⟨x,i⟩ = true)
  have hIndices : (A.survivingIndices keep x).toFinset = kept := by
    ext i
    simp [survivingIndices,kept]
  have hMap : kept.map embed = (A.sourceOptions x).filter (fun e => keep e = true) := by
    ext e
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨A.mem_sourceOptions.mpr rfl,(Finset.mem_filter.mp hi).2⟩
    · obtain ⟨y,i⟩ := e
      intro h
      obtain ⟨hSource,hKeep⟩ := Finset.mem_filter.mp h
      have agree : y = x := A.mem_sourceOptions.mp hSource
      subst y
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hKeep⟩,rfl⟩
  have hNodup : (A.survivingIndices keep x).Nodup :=
    (List.nodup_finRange (A.row x).length).filter (fun i => keep ⟨x,i⟩)
  rw [← List.toFinset_card_of_nodup hNodup, hIndices, ← hMap, Finset.card_map]

end
end WeakTotalColoring.OptionTable

namespace WeakTotalColoring.NarrowCells.Layout.Result

noncomputable section
open scoped Classical BigOperators
open OptionTable PointChoices

universe u
variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}
    {B : Type u} [Fintype B] {L : Layout B (Fin n) (Fin q)} {early : Selection old}
    (result : L.Result old early) (A : OptionTable old) (J : Graph (Fin n))
    (sparse : Finset (Fin n)) (bit : Fin n → Bool)

def blankSelection (old : EdgeColoring G (Fin q)) : Selection old :=
  Selection.ofMissing old { color := fun _ => none, proper := by simp } (by simp)

private theorem after_narrow_iff (e : A.Id) :
    A.sparseKeep J sparse early result.selection bit e = true ↔
      A.sparseKeep J sparse early (blankSelection old) bit e = true ∧
        ¬ result.blocksColor A e ∧ ¬ result.blocksHead A e := by
  constructor
  · intro kept
    have h : A.source e ∈ sparse ∧ ¬ early.Domain (A.source e) ∧
        A.SparseOptionAllowed (J := J) early result.selection bit e := of_decide_eq_true kept
    refine ⟨decide_eq_true ⟨h.1,h.2.1,?_⟩,?_,?_⟩
    · exact ⟨h.2.2.crosses,h.2.2.early_color,by simp [blankSelection,Selection.ofMissing],
        h.2.2.early_head,by simp [blankSelection,Selection.ofMissing]⟩
    · intro conflict
      obtain ⟨y,adj,color⟩ := (result.blocksColor_iff A e).mp conflict
      exact h.2.2.narrow_color y adj color
    · intro conflict
      obtain ⟨y,uses⟩ := (result.blocksHead_iff A e).mp conflict
      exact h.2.2.narrow_head y uses
  · rintro ⟨before,noColor,noHead⟩
    have h : A.source e ∈ sparse ∧ ¬ early.Domain (A.source e) ∧
        A.SparseOptionAllowed (J := J) early (blankSelection old) bit e := of_decide_eq_true before
    apply decide_eq_true
    refine ⟨h.1,h.2.1,⟨h.2.2.crosses,h.2.2.early_color,?_,h.2.2.early_head,?_⟩⟩
    · intro y adj color
      exact noColor ((result.blocksColor_iff A e).mpr ⟨y,adj,color⟩)
    · intro y used
      exact noHead ((result.blocksHead_iff A e).mpr ⟨y,used⟩)

theorem sparse_list_length_after_narrow (x : Fin n) (missing : Fin n → Fin q) :
    (A.survivingIndices (A.sparseKeep J sparse early (blankSelection old) bit) x).length ≤
      (A.survivingIndices (A.sparseKeep J sparse early result.selection bit) x).length +
        L.selectedScore old early missing (.blockedColor x) result +
        L.selectedScore old early missing (.occupiedHead x) result := by
  rw [A.survivingIndices_length_eq,A.survivingIndices_length_eq]
  let before := (A.sourceOptions x).filter (fun e => A.sparseKeep J sparse early (blankSelection old) bit e = true)
  have hEq : (A.sourceOptions x).filter (fun e => A.sparseKeep J sparse early result.selection bit e = true) =
      before.filter (fun e => ¬ result.blocksColor A e ∧ ¬ result.blocksHead A e) := by
    ext e
    simp only [before,Finset.mem_filter,result.after_narrow_iff A J sparse bit e]
    tauto
  rw [hEq]
  exact result.sparse_options_loss_le A x before (fun e he => A.mem_sourceOptions.mp (Finset.mem_filter.mp he).1) missing

/-- The pre-narrow list margin and checked narrow scores give the
prescribed post-narrow lists, without recomputing their fixed weights. -/
def sparseListsOfMargin (quota margin : Fin n → ℕ) (missing : Fin n → Fin q)
    (quota_pos : ∀ x, 0 < quota x ↔ x ∈ sparse ∧ ¬ early.Domain x)
    (original : ∀ x, 0 < quota x → quota x + margin x ≤
      (A.survivingIndices (A.sparseKeep J sparse early (blankSelection old) bit) x).length)
    (scores : ∀ x, 0 < quota x → L.selectedScore old early missing (.blockedColor x) result +
      L.selectedScore old early missing (.occupiedHead x) result ≤ margin x)
    (early_domain : ∀ x, early.Domain x → x ∈ sparse)
    (outside : ∀ x ∈ sparse, ∀ b, x ∉ L.block b)
    (early_cut : early.Crosses bit)
    (contains : ∀ x y, G.Adj x y → x ∈ sparse → y ∈ sparse → J.Adj x y) :
    A.SparseLists J sparse early result.selection bit where
  quota := quota
  quota_pos := quota_pos
  enough := by
    intro x
    by_cases active : 0 < quota x
    · have h := result.sparse_list_length_after_narrow A J sparse bit x missing
      have hOrig := original x active
      have hScores := scores x active
      omega
    · have zero : quota x = 0 := Nat.eq_zero_of_not_pos active
      simp [zero]
  early_domain := early_domain
  narrow_domain := by
    rintro x ⟨c,hc⟩ before
    obtain ⟨j,hRow,_⟩ := (result.selection_color x c).mp hc
    exact outside x before j.1 (hRow ▸ result.endpoints_in j (row_mem_endpoints old _))
  early_cut := early_cut
  early_narrow := result.compatible_early
  contains := contains

end
end WeakTotalColoring.NarrowCells.Layout.Result

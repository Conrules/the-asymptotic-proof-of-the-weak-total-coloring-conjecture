import WeakTotalColoringMathlib.OptionScopeGeometry

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

private theorem greedy_color_finite {I : Type*} (S : Finset I) (adjacent : I → I → Prop) [DecidableRel adjacent]
    (symmetric : ∀ {e f}, adjacent e f → adjacent f e) {k : Nat} (positive : 0 < k)
    (degree : ∀ e ∈ S, (S.filter (adjacent e)).card < k) :
    ∃ label : I → Fin k, ∀ e ∈ S, ∀ f ∈ S, e ≠ f → adjacent e f → label e ≠ label f := by
  have inductionStep (T : Finset I) :
      T ⊆ S → ∃ label : I → Fin k, ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → label e ≠ label f := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ => ⟨0,positive⟩,?_⟩
      simp
    | insert e T fresh ih =>
      intro included
      have prior : T ⊆ S := fun f fm => included (Finset.mem_insert_of_mem fm)
      obtain ⟨label, valid⟩ := ih prior
      let forbidden := (T.filter (adjacent e)).image label
      have small : forbidden.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have contained : T.filter (adjacent e) ⊆ S.filter (adjacent e) := Finset.filter_subset_filter _ prior
        exact (Finset.card_image_le.trans (Finset.card_le_card contained)).trans_lt
          (degree e (included (Finset.mem_insert_self _ _)))
      obtain ⟨new, _, allowed⟩ := Finset.exists_mem_notMem_of_card_lt_card small
      let color := Function.update label e new
      have diff (f : I) (hf : f ∈ T) (near : adjacent e f) : color e ≠ color f := by
        have hf' : f ≠ e := fun h => fresh (h ▸ hf)
        have no : new ≠ label f := fun eq => allowed (Finset.mem_image.mpr
          ⟨f, Finset.mem_filter.mpr ⟨hf,near⟩, eq.symm⟩)
        simpa [color, Function.update_of_ne hf'] using no
      refine ⟨color, ?_⟩
      intro f hf g hg different clash
      rcases Finset.mem_insert.mp hf with rfl | fOld
      · exact diff g ((Finset.mem_insert.mp hg).resolve_left (Ne.symm different)) clash
      · rcases Finset.mem_insert.mp hg with rfl | gOld
        · exact Ne.symm (diff f fOld (symmetric clash))
        · have fne : f ≠ e := fun same => fresh (same ▸ fOld)
          have gne : g ≠ e := fun same => fresh (same ▸ gOld)
          simpa [color, Function.update_of_ne fne, Function.update_of_ne gne] using
            valid f fOld g gOld different clash
  exact inductionStep S (fun _ h => h)

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- Any tested option family splits into at most (2D+1) families
having distinct sources and heads, by a finite greedy coloring. -/
theorem option_matching_classes (S : Finset A.Id) {D : Nat} (degrees : ∀ x, G.degree x ≤ D) :
    ∃ label : A.Id → Fin (2*D+1),
      ∀ e ∈ S, ∀ f ∈ S, label e = label f →
        ((A.source e = A.source f → e = f) ∧ (A.head e = A.head f → e = f)) := by
  let clash := fun e f : A.Id => A.source e = A.source f ∨ A.head e = A.head f
  have symm {e f} : clash e f → clash f e := fun m => m.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
  have deg (e : A.Id) (_ : e ∈ S) : (S.filter (clash e)).card < 2*D+1 := by
    let near := A.sourceOptions (A.source e) ∪ A.headOptions (A.head e)
    have contained : S.filter (clash e) ⊆ near := by
      intro f h
      rcases (Finset.mem_filter.mp h).2 with src | head
      · exact Finset.mem_union_left _ (A.mem_sourceOptions.mpr src.symm)
      · exact Finset.mem_union_right _ (A.mem_headOptions.mpr head.symm)
    have c := (Finset.card_le_card contained).trans (Finset.card_union_le _ _)
    have u := (A.sourceOptions_card_le_degree _).trans (degrees (A.source e))
    have v := (A.headOptions_card_le_degree _).trans (degrees (A.head e))
    omega
  obtain ⟨label, proper⟩ := greedy_color_finite S clash symm (by omega : 0 < 2*D+1) deg
  refine ⟨label, fun e em f fm same => ⟨?_,?_⟩⟩
  · intro source
    by_contra different
    exact proper e em f fm different (.inl source) same
  · intro head
    by_contra different
    exact proper e em f fm different (.inr head) same

end

end WeakTotalColoring.OptionTable


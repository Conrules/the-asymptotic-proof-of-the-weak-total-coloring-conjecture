import WeakTotalColoringMathlib.OptionWeightedGeometry
import WeakTotalColoringMathlib.OptionWeightedPieces

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

private def finsetRank {E : Type*} (S : Finset E) (e : E) : Nat :=
  if h : e ∈ S then ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S)) ⟨e,h⟩).val else 0

private theorem finsetRank_lt {E : Type*} (S : Finset E) {e : E} (h : e ∈ S) :
    finsetRank S e < S.card := by
  unfold finsetRank
  rw [dif_pos h]
  exact Fin.isLt _

private theorem finsetRank_inj {E : Type*} (S : Finset E) {e f : E} (he : e ∈ S) (hf : f ∈ S)
    (same : finsetRank S e = finsetRank S f) : e = f := by
  unfold finsetRank at same
  rw [dif_pos he, dif_pos hf] at same
  exact congrArg Subtype.val (((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).injective
    (Fin.ext same))

private theorem chunk_card_le {E : Type*} (S : Finset E) {D : Nat} (D0 : 0 < D) (j : Nat) :
    (S.filter (fun e => finsetRank S e / D = j)).card ≤ D := by
  calc
    _ ≤ (Finset.univ : Finset (Fin D)).card := ?_
    _ = D := by simp
  apply Finset.card_le_card_of_injOn (fun e : E => (⟨finsetRank S e % D, Nat.mod_lt _ D0⟩ : Fin D))
  · intro _ _
    exact Finset.mem_univ _
  · intro e he f hf same
    obtain ⟨eMem,eDiv⟩ := Finset.mem_filter.mp he
    obtain ⟨fMem,fDiv⟩ := Finset.mem_filter.mp hf
    apply finsetRank_inj S eMem fMem
    have eq := congrArg Fin.val same
    dsimp only at eq
    have a := Nat.mod_add_div (finsetRank S e) D
    have b := Nat.mod_add_div (finsetRank S f) D
    rw [eDiv] at a
    rw [fDiv] at b
    omega

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- A partition of the support into an indexed family of matching pieces. -/
structure WeightedPartition (S : Finset A.Id) (D : Nat) where
  count : Nat
  label : A.Id → Fin count
  size : ∀ j : Fin count, (S.filter (fun e => label e = j)).card ≤ D
  sourceInj : ∀ e ∈ S, ∀ f ∈ S, label e = label f → A.source e = A.source f → e = f
  headInj : ∀ e ∈ S, ∀ f ∈ S, label e = label f → A.head e = A.head f → e = f

def WeightedPartition.piece {S : Finset A.Id} {D : Nat} (P : A.WeightedPartition S D)
    (j : Fin P.count) : A.WeightedPiece where
  options := S.filter (fun e => P.label e = j)
  sourceInj := by
    intro e he f hf same
    obtain ⟨em,ej⟩ := Finset.mem_filter.mp he
    obtain ⟨fm,fj⟩ := Finset.mem_filter.mp hf
    exact P.sourceInj e em f fm (ej.trans fj.symm) same
  headInj := by
    intro e he f hf same
    obtain ⟨em,ej⟩ := Finset.mem_filter.mp he
    obtain ⟨fm,fj⟩ := Finset.mem_filter.mp hf
    exact P.headInj e em f fm (ej.trans fj.symm) same

theorem WeightedPartition.sum_pieces {S : Finset A.Id} {D : Nat} (P : A.WeightedPartition S D)
    (f : A.Id → ℚ) :
    (∑ j : Fin P.count, ∑ e ∈ (P.piece A j).options, f e) = ∑ e ∈ S, f e :=
  Finset.sum_fiberwise S P.label f

/-- Subdivide any finite grouping whose classes already have distinct
sources and heads. There is at most one partial piece per class. -/
theorem exists_weighted_partition_with_groups
    (S : Finset A.Id) {D K : Nat} (D0 : 0 < D) (group : A.Id → Fin K)
    (proper : ∀ e ∈ S, ∀ f ∈ S, group e = group f →
      (A.source e = A.source f → e = f) ∧ (A.head e = A.head f → e = f)) :
    ∃ (P : A.WeightedPartition S D) (owner : Fin P.count → Fin K),
      P.count ≤ S.card/D+K ∧
      (∀ j e, e ∈ (P.piece A j).options → group e = owner j) ∧
      ∀ f : Fin K → ℚ, (∑ j : Fin P.count, f (owner j)) =
        ∑ i : Fin K, (((S.filter (fun e => group e = i)).card/D+1 : Nat) : ℚ)*f i := by
  let C := fun i : Fin K => S.filter (fun e => group e = i)
  let M := fun i : Fin K => (C i).card/D+1
  let Slots := Σ i : Fin K, Fin (M i)
  have bounded (e : A.Id) (em : e ∈ S) : finsetRank (C (group e)) e / D < M (group e) := by
    have mem : e ∈ C (group e) := Finset.mem_filter.mpr ⟨em,rfl⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (finsetRank_lt _ mem).le)
  let atSlot := fun e : A.Id => (⟨group e,if h : e ∈ S then ⟨_,bounded e h⟩ else ⟨0,Nat.zero_lt_succ _⟩⟩ : Slots)
  let idx := Fintype.equivFin Slots
  let label := fun e => idx (atSlot e)
  have groupEq {e f : A.Id} (same : label e = label f) : group e = group f :=
    congrArg Sigma.fst (idx.injective same)
  have labelSize (j : Fin (Fintype.card Slots)) : (S.filter (fun e => label e = j)).card ≤ D := by
    let slot := idx.symm j
    have narrow : S.filter (fun e => label e = j) ⊆
        (C slot.1).filter (fun e => finsetRank (C slot.1) e / D = slot.2.val) := by
      intro e em
      obtain ⟨eS,eq⟩ := Finset.mem_filter.mp em
      have actual : atSlot e = slot := idx.injective (eq.trans (idx.apply_symm_apply j).symm)
      have sameGroup : group e = slot.1 := congrArg Sigma.fst actual
      have sameVal := congrArg (fun t : Slots => t.2.val) actual
      simp only [atSlot, dif_pos eS] at sameVal
      rw [sameGroup] at sameVal
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨eS,sameGroup⟩,sameVal⟩
    exact (Finset.card_le_card narrow).trans (chunk_card_le _ D0 _)
  let P : A.WeightedPartition S D := ⟨Fintype.card Slots,label,labelSize,
    fun e em f fm same => (proper e em f fm (groupEq same)).1,
    fun e em f fm same => (proper e em f fm (groupEq same)).2⟩
  let owner := fun j : Fin P.count => (idx.symm j).1
  refine ⟨P,owner,?_,?_,?_⟩
  · have fiber := Finset.card_eq_sum_card_fiberwise (f := group) (s := S)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have divSum : (∑ i : Fin K, (C i).card / D) ≤ S.card/D := by
      apply (Nat.le_div_iff_mul_le D0).mpr
      rw [Finset.sum_mul, fiber]
      exact Finset.sum_le_sum (fun i _ => Nat.div_mul_le_self _ _)
    change Fintype.card Slots ≤ _
    rw [Fintype.card_sigma]
    simp only [M, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.add_le_add_right divSum _
  · intro j e mem
    have lands : label e = j := (Finset.mem_filter.mp mem).2
    exact congrArg Sigma.fst (idx.injective (lands.trans (idx.apply_symm_apply j).symm))
  · intro f
    change (∑ j : Fin (Fintype.card Slots), f (idx.symm j).1) = _
    rw [Equiv.sum_comp idx.symm (fun s : Slots => f s.1), Fintype.sum_sigma]
    simp [M, C, nsmul_eq_mul]

theorem exists_weighted_partition_of_groups
    (S : Finset A.Id) {D K : Nat} (D0 : 0 < D) (group : A.Id → Fin K)
    (proper : ∀ e ∈ S, ∀ f ∈ S, group e = group f →
      (A.source e = A.source f → e = f) ∧ (A.head e = A.head f → e = f)) :
    ∃ P : A.WeightedPartition S D, P.count ≤ S.card/D+K := by
  obtain ⟨P,_,h,_,_⟩ := A.exists_weighted_partition_with_groups S D0 group proper
  exact ⟨P,h⟩

theorem exists_weighted_matching_partition (S : Finset A.Id) {D : Nat} (D0 : 0 < D)
    (degree : ∀ x, G.degree x ≤ D) :
    ∃ P : A.WeightedPartition S D, P.count ≤ S.card/D+(2*D+1) := by
  obtain ⟨group,proper⟩ := A.option_matching_classes S degree
  exact A.exists_weighted_partition_of_groups S D0 group proper

theorem exists_weighted_single_color_partition (S : Finset A.Id) {D : Nat} (D0 : 0 < D)
    (c : Fin q) (color : ∀ e ∈ S, A.color e = c) :
    ∃ P : A.WeightedPartition S D, P.count ≤ S.card/D+1 := by
  refine A.exists_weighted_partition_of_groups S D0 (fun _ => (0 : Fin 1)) ?_
  intro e em f fm _
  have same : A.color e = A.color f := (color e em).trans (color f fm).symm
  exact ⟨fun src => A.eq_of_source_color src same, fun hd => A.eq_of_head_color hd same⟩

end

end WeakTotalColoring.OptionTable

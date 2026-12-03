import WeakTotalColoringMathlib.NarrowAvoidance
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets SlotReplacement

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

def exteriorNeighbors (b : B) (x : V) : Finset V := neighbors G x \ L.block b

def slotCellWeight (cap : L.Capacity old early) (e : L.SlotCell) : ℚ := 1/(cap.minimum e.1.1:ℚ)

omit [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
theorem slotCellWeight_nonneg (cap : L.Capacity old early) (e : L.SlotCell) : 0 ≤ L.slotCellWeight old early cap e :=
  one_div_nonneg.mpr (Nat.cast_nonneg _)

omit [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
private theorem slot_eq_of_block_index {j k : L.Slot} (block : j.1 = k.1) (index : j.2.val = k.2.val) :
    j = k := by
  obtain ⟨a,i⟩ := j
  obtain ⟨b,i'⟩ := k
  change a = b at block
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext index)

omit [Fintype V] [Fintype C] in
private theorem sum_neighbor_weights_le (cap : L.Capacity old early) (R : ℚ) (nonneg : 0 ≤ R)
    (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (p : L.SlotCell) :
    (∑ q ∈ (L.eligibleChoices old early).filter (fun q => L.CrossConflict (G := G) p q),
      2/(cap.minimum q.1.1:ℚ)) ≤ 2 * (L.exteriorNeighbors (G := G) p.1.1 p.2.1).card * R := by
  let conflicts := (L.eligibleChoices old early).filter (fun q => L.CrossConflict (G := G) p q)
  let extNeighbors := L.exteriorNeighbors (G := G) p.1.1 p.2.1
  let term (q : L.SlotCell) := 2/(cap.minimum q.1.1:ℚ)
  have listed (q : L.SlotCell) (hq : q ∈ conflicts) : q.2 ∈ L.eligible old early q.1.1 :=
    (L.mem_eligibleChoices old early q).mp (Finset.mem_filter.mp hq).1
  have inBlock (q : L.SlotCell) (hq : q ∈ conflicts) : q.2.1 ∈ L.block q.1.1 :=
    L.eligible_endpoints old (listed q hq) (row_mem_endpoints old q.2)
  have hMap (q : L.SlotCell) (hq : q ∈ conflicts) : q.2.1 ∈ extNeighbors := by
    have bad := (Finset.mem_filter.mp hq).2
    exact Finset.mem_sdiff.mpr ⟨(mem_neighbors G _ _).mpr bad.2.1,fun h =>
      Finset.disjoint_left.mp (L.blocks_disjoint bad.1) h (inBlock q hq)⟩
  have hFiber (x : V) :
      (∑ q ∈ conflicts.filter (fun q => q.2.1 = x), term q) ≤ 2*R := by
    let fiber := conflicts.filter (fun q => q.2.1 = x)
    by_cases nonempty : fiber.Nonempty
    · obtain ⟨q₀,hq₀⟩ := nonempty
      let b := q₀.1.1
      have hx₀ : x ∈ L.block b := (Finset.mem_filter.mp hq₀).2 ▸ inBlock q₀ (Finset.mem_filter.mp hq₀).1
      have sameBlock (q : L.SlotCell) (hq : q ∈ fiber) : q.1.1 = b := by
        by_contra different
        have hx : x ∈ L.block q.1.1 := (Finset.mem_filter.mp hq).2 ▸ inBlock q (Finset.mem_filter.mp hq).1
        exact Finset.disjoint_left.mp (L.blocks_disjoint different) hx hx₀
      have card_le : fiber.card ≤ L.need b := by
        rw [← Finset.card_range (L.need b)]
        apply Finset.card_le_card_of_injOn (fun q : L.SlotCell => q.1.2.val)
        · intro q hq
          exact Finset.mem_range.mpr (sameBlock q hq ▸ q.1.2.isLt)
        · intro q hq a ha sameIndex
          have hSlot := L.slot_eq_of_block_index ((sameBlock q hq).trans (sameBlock a ha).symm) sameIndex
          have hRow : q.2.1 = a.2.1 := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp ha).2.symm
          have hColor : q.2.2 = a.2.2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2).symm.trans
            ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.2)
          exact Sigma.ext hSlot (heq_of_eq (Prod.ext hRow hColor))
      have hPos : 0 < L.need b := Nat.zero_lt_of_lt q₀.1.2.isLt
      calc
        _ = ∑ _ ∈ fiber, 2/(cap.minimum b:ℚ) := by
          apply Finset.sum_congr rfl
          intro q hq
          simp only [term, sameBlock q hq]
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have hc : (fiber.card:ℚ) ≤ L.need b := by exact_mod_cast card_le
          have positive : 0 ≤ (2:ℚ)/(cap.minimum b:ℚ) :=
            div_nonneg (by norm_num) (Nat.cast_nonneg _)
          calc
            _ ≤ (L.need b:ℚ) * (2/(cap.minimum b:ℚ)) := mul_le_mul_of_nonneg_right hc positive
            _ = 2*((L.need b:ℚ)/(cap.minimum b:ℚ)) := by ring
            _ ≤ 2*R := mul_le_mul_of_nonneg_left (ratio b hPos) (by norm_num)
    · have hE := Finset.not_nonempty_iff_eq_empty.mp nonempty
      change (∑ q ∈ fiber,term q) ≤ _
      rw [hE,Finset.sum_empty]
      exact mul_nonneg (by norm_num) nonneg
  calc
    _ = ∑ x ∈ extNeighbors, ∑ q ∈ conflicts.filter (fun q => q.2.1 = x), term q :=
      (Finset.sum_fiberwise_of_maps_to hMap term).symm
    _ ≤ ∑ _ ∈ extNeighbors, 2*R := Finset.sum_le_sum (fun x _ => hFiber x)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

/-- All oriented cross-block conflict atoms meeting a fixed slot have
parameter sum at most 16 times the exterior degree times the block
slot-to-alternative ratio. Both orientations are counted. -/
theorem crossPairs_budget_le (cap : L.Capacity old early) (K : ℕ) (R : ℚ) (nonneg : 0 ≤ R)
    (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b)
    (exterior : ∀ b x, x ∈ L.goodRows b → (L.exteriorNeighbors (G := G) b x).card ≤ K) (j : L.Slot) :
    (∑ p ∈ (L.crossPairs old early).filter (fun p => j ∈ L.atomScope (L.pairCells p)),
      (L.replacementLaw old early cap).atomParameter (L.atomScope (L.pairCells p))) ≤ 16*(K:ℚ)*R := by
  let pairs := L.crossPairs old early
  let parameter (p : L.SlotCell × L.SlotCell) :=
    (L.replacementLaw old early cap).atomParameter (L.atomScope (L.pairCells p))
  let first := pairs.filter (fun p => p.1.1 = j)
  let second := pairs.filter (fun p => p.2.1 = j)
  let choices := L.eligibleChoices old early
  let atSlot := choices.filter (fun q => q.1 = j)
  let term (q : L.SlotCell) := 2/(cap.minimum q.1.1:ℚ)
  have hPairNe (p : L.SlotCell × L.SlotCell) (hp : p ∈ pairs) : p.1.1 ≠ p.2.1 :=
    fun eq => ((L.mem_crossPairs old early p).mp hp).2.2.1 (congrArg Sigma.fst eq)
  have hTouches : pairs.filter (fun p => j ∈ L.atomScope (L.pairCells p)) = first ∪ second := by
    ext p
    simp only [pairScope,first,second,Finset.mem_union,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hDisjoint : Disjoint first second := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hPairNe p (Finset.mem_filter.mp hp).1 ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hSwap :
      (∑ p ∈ second, parameter p) = ∑ p ∈ first, parameter p := by
    apply Finset.sum_equiv (Equiv.prodComm _ _)
    · intro p
      simp only [first,second,Finset.mem_filter,Equiv.prodComm_apply]
      constructor <;> rintro ⟨listed,atJ⟩
      · obtain ⟨hp,hq,conflict⟩ := (L.mem_crossPairs old early p).mp listed
        exact ⟨(L.mem_crossPairs old early p.swap).mpr ⟨hq,hp,L.crossConflict_symm conflict⟩,atJ⟩
      · obtain ⟨hq,hp,conflict⟩ := (L.mem_crossPairs old early p.swap).mp listed
        exact ⟨(L.mem_crossPairs old early p).mpr ⟨hp,hq,L.crossConflict_symm conflict⟩,atJ⟩
    · intro p hp
      dsimp only [parameter,Equiv.prodComm_apply]
      rw [L.pairParameter old early cap p (hPairNe p (Finset.mem_filter.mp hp).1),
        L.pairParameter old early cap p.swap (Ne.symm (hPairNe p (Finset.mem_filter.mp hp).1)),
        Prod.fst_swap, Prod.snd_swap]
      exact mul_comm _ _
  have hFirst : first = (atSlot ×ˢ choices).filter (fun p => L.CrossConflict (G := G) p.1 p.2) := by
    ext p
    simp [first,pairs,L.mem_crossPairs,atSlot,choices,Finset.mem_product]
    tauto
  have pop : (atSlot.card : ℚ) ≤ 2*(cap.minimum j.1:ℚ) := by
    have card_le : atSlot.card ≤ (L.eligible old early j.1).card := by
      apply Finset.card_le_card_of_injOn (fun q : L.SlotCell => q.2)
      · intro q hq
        obtain ⟨listed,hSame⟩ := Finset.mem_filter.mp hq
        have h := (L.mem_eligibleChoices old early q).mp listed
        rwa [show q.1.1 = j.1 from congrArg Sigma.fst hSame] at h
      · intro p hp q hq same
        exact Sigma.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) (heq_of_eq same)
    exact_mod_cast card_le.trans (half j.1 (Nat.zero_lt_of_lt j.2.isLt))
  have term_sum : (∑ p ∈ atSlot, term p) ≤ 4 := by
    calc
      _ = ∑ _ ∈ atSlot, 2/(cap.minimum j.1:ℚ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hEq := congrArg (fun j : L.Slot => j.1) (Finset.mem_filter.mp hp).2
        simp only [term,hEq]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hMin : (0:ℚ) < cap.minimum j.1 := by exact_mod_cast cap.positive j.1 (Nat.zero_lt_of_lt j.2.isLt)
        have positive : 0 ≤ (2:ℚ)/(cap.minimum j.1:ℚ) := div_nonneg (by norm_num) hMin.le
        have h := mul_le_mul_of_nonneg_right pop positive
        have hEq : (2*(cap.minimum j.1:ℚ))*(2/(cap.minimum j.1:ℚ)) = 4 := by
          calc
            _ = 4*((cap.minimum j.1:ℚ)/(cap.minimum j.1:ℚ)) := by ring
            _ = 4 := by rw [div_self hMin.ne',mul_one]
        exact h.trans_eq hEq
  have rooted : (∑ p ∈ first, parameter p) ≤ 8*(K:ℚ)*R := by
    rw [hFirst,Finset.sum_filter,Finset.sum_product]
    calc
      _ = ∑ p ∈ atSlot, term p * ∑ q ∈ choices.filter (fun q => L.CrossConflict (G := G) p q), term q := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q hq
        by_cases yes : L.CrossConflict (G := G) p q
        · have hListed : (p,q) ∈ pairs := (L.mem_crossPairs old early _).mpr ⟨(Finset.mem_filter.mp hp).1,hq,yes⟩
          simp only [if_pos yes,parameter]
          exact L.pairParameter old early cap (p,q) (hPairNe _ hListed)
        · simp [yes]
      _ ≤ ∑ p ∈ atSlot, term p * (2*(K:ℚ)*R) := by
        apply Finset.sum_le_sum
        intro p hp
        have listed := (L.mem_eligibleChoices old early p).mp (Finset.mem_filter.mp hp).1
        have hRow := ((L.mem_raw old p.1.1 p.2).mp ((L.mem_eligible old early p.1.1 p.2).mp listed).1).1
        have hBound := L.sum_neighbor_weights_le old early cap R nonneg ratio p
        have hK : ((L.exteriorNeighbors (G := G) p.1.1 p.2.1).card:ℚ) ≤ K := by
          exact_mod_cast exterior p.1.1 p.2.1 hRow
        exact mul_le_mul_of_nonneg_left (hBound.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK (by norm_num)) nonneg)) (div_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have positive : 0 ≤ 2*(K:ℚ)*R :=
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K)) nonneg
        exact (mul_le_mul_of_nonneg_right term_sum positive).trans_eq (by ring)
  change (∑ p ∈ pairs.filter (fun p => j ∈ L.atomScope (L.pairCells p)), parameter p) ≤ _
  rw [hTouches,Finset.sum_union hDisjoint,hSwap]
  linarith only [rooted]

end
end WeakTotalColoring.NarrowCells.Layout

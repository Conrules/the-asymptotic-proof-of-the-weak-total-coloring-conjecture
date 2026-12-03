import WeakTotalColoring.ConflictCounts
import WeakTotalColoring.CleanupSampling

namespace WeakTotalColoring.LabelledConflictHost

universe u v w

variable {V : Type v} {C : Type w} {S : Type u} {n : Nat}
variable {G : Graph V} {H : MultiHypergraph S (Fin n)}

private theorem heavy_row_length_le (d : LabelledConflictHost G H C)
    (row : List (Fin n)) (distinct : row.Nodup) {b T B rowCap heavyCap : Nat}
    (labels : ∀ i, (d.labels i).length ≤ b)
    (codegree : ∀ {x y}, x ≠ y → G.codegree x y ≤ B)
    (size : row.length ≤ rowCap) (T0 : 0 < T)
    (smallCodegree : 2 * (rowCap * b) * B ≤ T * T) (capacity : 2 * (rowCap * b) ≤ heavyCap * T) :
    (H.items.filter (fun i => open Classical in decide (b * T < d.rowConflictDegree row i))).length ≤ heavyCap := by
  have budget := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right b size)
  have terms := d.heavy_items_row_bound row distinct labels @codegree
    (Nat.le_trans (Nat.mul_le_mul_right B budget) smallCodegree)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans terms (Nat.le_trans budget capacity)) T0

private theorem row_conflict_through_eq (d : LabelledConflictHost G H C) (sampled : ConflictCleanup H)
    (same : sampled.conflict = d.conflict) (i : Fin n) (s : S) :
    d.rowConflictDegree (H.incident s) i = sampled.conflictThrough (fun _ => true) i s := by
  change ((H.items.filter (fun j => H.contains j s)).filter (d.conflict.adjacent i)).length =
    (H.items.filter fun j => true && (sampled.conflict.adjacent i j && H.contains j s)).length
  rw [List.filter_filter, same]
  simp

private theorem partner_row_eq (d : LabelledConflictHost G H C) (sampled : ConflictCleanup H)
    (same : sampled.conflict = d.conflict) (i j : Fin n) :
    sampled.HeavyPartners i j ↔ i ≠ j ∧
      sampled.heavyLimit < d.rowConflictDegree (H.items.filter (d.conflict.adjacent i)) j := by
  change (i ≠ j ∧ sampled.heavyLimit <
    (H.items.filter fun a => true && (sampled.conflict.adjacent i a && sampled.conflict.adjacent j a)).length) ↔
      i ≠ j ∧ sampled.heavyLimit <
        ((H.items.filter (d.conflict.adjacent i)).filter (d.conflict.adjacent j)).length
  rw [List.filter_filter, same]
  simp [Bool.and_comm]

/-- A common row bound and the small graph codegree condition control both
heavy partners and the items heavy for any given slot. -/
theorem cleanup_heavy_caps (d : LabelledConflictHost G H C) (sampled : ConflictCleanup H)
    (same : sampled.conflict = d.conflict) {b T B rowCap heavyCap : Nat}
    (labels : ∀ i, (d.labels i).length ≤ b)
    (codegree : ∀ {x y}, x ≠ y → G.codegree x y ≤ B)
    (slotDegree : ∀ s, H.degree s ≤ rowCap)
    (conflictDegree : ∀ i, (H.items.filter (d.conflict.adjacent i)).length ≤ rowCap)
    (T0 : 0 < T) (cutoff : b * T ≤ sampled.heavyLimit)
    (smallCodegree : 2 * (rowCap * b) * B ≤ T * T) (capacity : 2 * (rowCap * b) ≤ heavyCap * T) :
    (∀ s, (H.items.filter (fun i => open Classical in decide (sampled.HeavyFor i s))).length ≤ heavyCap) ∧
      ∀ i, (CleanupSampling.heavyPartners sampled i).length ≤ heavyCap := by
  classical
  constructor
  · intro s
    let row := H.incident s
    have subset : H.items.filter (fun i => decide (sampled.HeavyFor i s)) ⊆
        H.items.filter (fun i => decide (b * T < d.rowConflictDegree row i)) := by
      intro i hi
      obtain ⟨inHost, heavy⟩ := List.mem_filter.mp hi
      have isHeavy : sampled.HeavyFor i s := of_decide_eq_true heavy
      have high : sampled.heavyLimit < sampled.conflictThrough (fun _ => true) i s := isHeavy
      have eq := row_conflict_through_eq d sampled same i s
      exact List.mem_filter.mpr ⟨inHost, decide_eq_true (Nat.lt_of_le_of_lt cutoff (eq.symm ▸ high))⟩
    exact Nat.le_trans (List.Nodup.length_le_of_subset (H.items_nodup.filter _) subset)
      (heavy_row_length_le d row (H.items_nodup.filter _) labels @codegree (slotDegree s) T0 smallCodegree capacity)
  · intro root
    let row := H.items.filter (d.conflict.adjacent root)
    have subset : CleanupSampling.heavyPartners sampled root ⊆
        H.items.filter (fun i => decide (b * T < d.rowConflictDegree row i)) := by
      intro i hi
      obtain ⟨inHost, heavy⟩ := List.mem_filter.mp hi
      have high := ((partner_row_eq d sampled same root i).mp (of_decide_eq_true heavy)).2
      exact List.mem_filter.mpr ⟨inHost, decide_eq_true (Nat.lt_of_le_of_lt cutoff high)⟩
    exact Nat.le_trans (List.Nodup.length_le_of_subset (H.items_nodup.filter _) subset)
      (heavy_row_length_le d row (H.items_nodup.filter _) labels @codegree (conflictDegree root) T0 smallCodegree capacity)

end WeakTotalColoring.LabelledConflictHost

namespace WeakTotalColoring.ConflictCleanup

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

theorem heavy_slots_length_le (d : ConflictCleanup H) {k conflictCap heavySlotCap : Nat}
    (uniform : H.IsUniform k)
    (conflictDegree : ∀ i, (H.items.filter (d.conflict.adjacent i)).length ≤ conflictCap)
    (capacity : conflictCap * k ≤ heavySlotCap * (d.heavyLimit + 1)) (i : Fin n) :
    (H.slots.filter (fun s => open Classical in decide (d.HeavyFor i s))).length ≤ heavySlotCap := by
  have count := d.heavy_slots_count_le uniform i
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_trans count (Nat.mul_le_mul_right _ (conflictDegree i))) capacity)
    (Nat.succ_pos _)

end WeakTotalColoring.ConflictCleanup

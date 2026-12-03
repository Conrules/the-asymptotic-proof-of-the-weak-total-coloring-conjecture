import WeakTotalColoringMathlib.CleanupConcentration

namespace WeakTotalColoring.ConflictCleanup

noncomputable section
open scoped Classical

universe u

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

/-- Count all five kinds of distinct neighbors in the item graph of the
cleanup. The sixth term accounts for the padded self-step. -/
theorem staticNeighbors_card_le (d : ConflictCleanup H) {k slotCap conflictCap partnerCap
    heavyItemCap heavySlotCap : Nat} (uniform : H.IsUniform k)
    (slotBound : ∀ s, H.degree s ≤ slotCap)
    (conflictBound : ∀ i, (H.items.filter (d.conflict.adjacent i)).length ≤ conflictCap)
    (partnerBound : ∀ i,
      (H.items.filter fun j => decide (d.HeavyPartners i j)).length ≤ partnerCap)
    (heavyItemBound : ∀ s, (H.items.filter fun j => decide (d.HeavyFor j s)).length ≤ heavyItemCap)
    (heavySlotBound : ∀ i, (H.slots.filter fun s => decide (d.HeavyFor i s)).length ≤ heavySlotCap)
    (i : Fin n) :
    (d.staticNeighbors i).card ≤
      1 + k * slotCap + conflictCap + partnerCap + k * heavyItemCap + heavySlotCap * slotCap := by
  let slots := (H.slots.filter (H.contains i)).toFinset
  let heavySlots := (H.slots.filter fun s => decide (d.HeavyFor i s)).toFinset
  let through := fun s => (H.incident s).toFinset
  let heavyFor := fun s => (H.items.filter fun j => decide (d.HeavyFor j s)).toFinset
  let meeting := slots.biUnion through
  let conflicts := (H.items.filter (d.conflict.adjacent i)).toFinset
  let partners := (H.items.filter fun j => decide (d.HeavyPartners i j)).toFinset
  let otherHeavy := slots.biUnion heavyFor
  let selfHeavy := heavySlots.biUnion through
  have capSlots : slots.card ≤ k := by
    simpa only [slots, uniform i] using (List.toFinset_card_le (H.slots.filter (H.contains i)))
  have capHeavySlots : heavySlots.card ≤ heavySlotCap :=
    (List.toFinset_card_le _).trans (heavySlotBound i)
  have capThrough (s : S) : (through s).card ≤ slotCap :=
    (List.toFinset_card_le _).trans (slotBound s)
  have capHeavyFor (s : S) : (heavyFor s).card ≤ heavyItemCap :=
    (List.toFinset_card_le _).trans (heavyItemBound s)
  have capMeeting : meeting.card ≤ k * slotCap :=
    (Finset.card_biUnion_le_card_mul slots through slotCap (fun s _ => capThrough s)).trans
      (Nat.mul_le_mul_right _ capSlots)
  have capConflicts : conflicts.card ≤ conflictCap :=
    (List.toFinset_card_le _).trans (conflictBound i)
  have capPartners : partners.card ≤ partnerCap :=
    (List.toFinset_card_le _).trans (partnerBound i)
  have capOther : otherHeavy.card ≤ k * heavyItemCap :=
    (Finset.card_biUnion_le_card_mul slots heavyFor heavyItemCap (fun s _ => capHeavyFor s)).trans
      (Nat.mul_le_mul_right _ capSlots)
  have capSelf : selfHeavy.card ≤ heavySlotCap * slotCap :=
    (Finset.card_biUnion_le_card_mul heavySlots through slotCap (fun s _ => capThrough s)).trans
      (Nat.mul_le_mul_right _ capHeavySlots)
  have incl : d.staticNeighbors i ⊆
      insert i ((((meeting ∪ conflicts) ∪ partners) ∪ otherHeavy) ∪ selfHeavy) := by
    intro j listed
    have near := (d.mem_sampledNeighbors _ _ _).mp (List.mem_toFinset.mp listed)
    simp only [Finset.mem_insert, Finset.mem_union]
    have itemAt (s : S) (contains : H.contains j s = true) : j ∈ through s :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_items j, contains⟩)
    have slotAt (s : S) (contains : H.contains i s = true) : s ∈ slots :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_slots s, contains⟩)
    rcases near with (eq | ⟨_, _, common | partner | heavy⟩) | ⟨_, _, conflict⟩
    · exact .inl eq.symm
    · obtain ⟨s, first, second⟩ := common
      exact .inr (.inl (.inl (.inl (.inl (Finset.mem_biUnion.mpr ⟨s, slotAt s first, itemAt s second⟩)))))
    · have member : j ∈ partners :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_items j, decide_eq_true partner⟩)
      exact .inr (.inl (.inl (.inr member)))
    · obtain ⟨s, ⟨first, he⟩ | ⟨second, he⟩⟩ := heavy
      · have member : j ∈ heavyFor s :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_items j, decide_eq_true he⟩)
        exact .inr (.inl (.inr (Finset.mem_biUnion.mpr ⟨s, slotAt s first, member⟩)))
      · have member : s ∈ heavySlots :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_slots s, decide_eq_true he⟩)
        exact .inr (.inr (Finset.mem_biUnion.mpr ⟨s, member, itemAt s second⟩))
    · have member : j ∈ conflicts :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_items j, conflict⟩)
      exact .inr (.inl (.inl (.inl (.inr member))))
  apply (Finset.card_le_card incl).trans
  have s0 := Finset.card_insert_le i ((((meeting ∪ conflicts) ∪ partners) ∪ otherHeavy) ∪ selfHeavy)
  have s1 := Finset.card_union_le meeting conflicts
  have s2 := Finset.card_union_le (meeting ∪ conflicts) partners
  have s3 := Finset.card_union_le ((meeting ∪ conflicts) ∪ partners) otherHeavy
  have s4 := Finset.card_union_le (((meeting ∪ conflicts) ∪ partners) ∪ otherHeavy) selfHeavy
  omega

end
end WeakTotalColoring.ConflictCleanup

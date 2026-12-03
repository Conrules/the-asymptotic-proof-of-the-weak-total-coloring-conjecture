import WeakTotalColoringMathlib.NarrowNumericSelection

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices

universe u v w t
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

omit [DecidableEq C] [DecidableEq B] in
theorem score_positive_and_log2_eq_of_mem_bucket (coefficient : L.SlotCell → ℕ) (d : ℕ) {e : L.SlotCell}
    (listed : e ∈ L.scoreBucket old early coefficient d) :
    0 < coefficient e ∧ d = (coefficient e).log2 := by
  have bound := (Finset.mem_filter.mp listed).2
  have pos : 0 < coefficient e := (Nat.pow_pos (by decide)).trans_le bound.1
  have lo := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr bound.1
  have hi := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr bound.2
  exact ⟨pos,by omega⟩

/-- Every positive score at one possible cell contributes only one
dyadic bin to the local test count at its slot. -/
theorem relevantScoreBands_card_le_of_incidence {I : Type t} (tests : Finset I) (bands : I → Finset ℕ)
    (coefficient : I → L.SlotCell → ℕ) (K : ℕ)
    (incidence : ∀ e ∈ L.eligibleChoices old early, (tests.filter (fun i => 0 < coefficient i e)).card ≤ K)
    (j : L.Slot) :
    (L.relevantScoreBands old early tests bands coefficient j).card ≤ (L.eligible old early j.1).card*K := by
  let eligible := L.eligible old early j.1
  let bandCatalog := tests.sigma bands
  let reads (c : Cell V C) := bandCatalog.filter (fun p : Σ _ : I, ℕ =>
    (⟨j,c⟩ : L.SlotCell) ∈ L.scoreBucket old early (coefficient p.1) p.2)
  have hSub : L.relevantScoreBands old early tests bands coefficient j ⊆ eligible.biUnion reads := by
    intro p hp
    obtain ⟨listed,e,he,hSlot⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,c⟩ := e
    change k = j at hSlot
    subst k
    have hEligible : c ∈ eligible :=
      (L.mem_eligibleChoices old early ⟨j,c⟩).mp (Finset.mem_filter.mp he).1
    exact Finset.mem_biUnion.mpr ⟨c,hEligible,Finset.mem_filter.mpr ⟨listed,he⟩⟩
  have each (c : Cell V C) (hc : c ∈ eligible) : (reads c).card ≤ K := by
    let e : L.SlotCell := ⟨j,c⟩
    have hVal (p : Σ _ : I, ℕ) (hp : p ∈ reads c) :
        0 < coefficient p.1 e ∧ p.2 = (coefficient p.1 e).log2 := by
      exact L.score_positive_and_log2_eq_of_mem_bucket old early (coefficient p.1) p.2 (Finset.mem_filter.mp hp).2
    refine le_trans (Finset.card_le_card_of_injOn Sigma.fst ?_ ?_) (incidence e
      ((L.mem_eligibleChoices old early e).mpr hc))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).1,(hVal p hp).1⟩
    · intro p hp q hq hTest
      have hpLog := (hVal p hp).2
      have hqLog := (hVal q hq).2
      have equal : p.2 = q.2 := hpLog.trans ((congrArg (fun i => (coefficient i e).log2) hTest).trans hqLog.symm)
      exact Sigma.ext hTest (heq_of_eq equal)
  calc
    _ ≤ (eligible.biUnion reads).card := Finset.card_le_card hSub
    _ ≤ ∑ c ∈ eligible, (reads c).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ eligible, K := Finset.sum_le_sum each
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; rfl

end
end WeakTotalColoring.NarrowCells.Layout

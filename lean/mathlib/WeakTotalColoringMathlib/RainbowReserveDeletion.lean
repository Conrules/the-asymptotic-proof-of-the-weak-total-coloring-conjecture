import WeakTotalColoringMathlib.RainbowReserveMixing

namespace WeakTotalColoring.Rainbow.PartialMatching

open scoped Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable {M : Matrix Row Color Head} (reserve : Matrix Row Color Head) {i : Nat}
variable (completed : Fin i → Matrix.PerfectMatching M)

def avoidUsed : Matrix Row Color Head :=
  reserve.erase (fun r c => decide (∀ j, (completed j).color r ≠ c))

theorem avoidUsed_restricts : (avoidUsed reserve completed).Restricts reserve := Matrix.erase_restricts _ _

theorem avoidUsed_cell {r : Row} {c : Color} {h : Head} :
    (avoidUsed reserve completed).Cell r c h ↔ reserve.Cell r c h ∧ ∀ j, (completed j).color r ≠ c := by
  unfold avoidUsed Matrix.erase Matrix.Cell
  by_cases allowed : ∀ j, (completed j).color r ≠ c <;> simp [allowed]

private theorem avoidUsed_present (r : Row) (c : Color) :
    (avoidUsed reserve completed r c).isSome = true ↔ (reserve r c).isSome = true ∧
      ∀ j, (completed j).color r ≠ c := by
  unfold avoidUsed Matrix.erase
  by_cases allowed : ∀ j, (completed j).color r ≠ c <;> simp [allowed]

theorem rowDegree_avoidUsed [Fintype Color] (r : Row) :
    rowDegree reserve r ≤ rowDegree (avoidUsed reserve completed) r + i := by
  let blocked := Finset.univ.image (fun j => (completed j).color r)
  let before := Finset.univ.filter (fun c => (reserve r c).isSome = true)
  let after := Finset.univ.filter (fun c => (avoidUsed reserve completed r c).isSome = true)
  have equal : after = before \ blocked := by
    ext c
    simp only [after, before, blocked, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, not_exists, avoidUsed_present]
  have cap : blocked.card ≤ i := Finset.card_image_le.trans (by simp)
  change before.card ≤ after.card + i
  rw [equal]
  exact (Finset.card_le_card_sdiff_add_card (s := before) (t := blocked)).trans (Nat.add_le_add_left cap _)

private def colorEquiv (matching : Matrix.PerfectMatching M) : Row ≃ Color :=
  Equiv.ofBijective matching.color ⟨matching.color_unique, matching.covers_colors⟩

theorem columnDegree_avoidUsed [Fintype Row] (c : Color) :
    columnDegree reserve c ≤ columnDegree (avoidUsed reserve completed) c + i := by
  let blocked := Finset.univ.image (fun j => (colorEquiv (completed j)).symm c)
  let before := Finset.univ.filter (fun r => (reserve r c).isSome = true)
  let after := Finset.univ.filter (fun r => (avoidUsed reserve completed r c).isSome = true)
  have equal : after = before \ blocked := by
    ext r
    simp only [after, before, blocked, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, not_exists, avoidUsed_present]
    have equivalent (j : Fin i) : (completed j).color r = c ↔ (colorEquiv (completed j)).symm c = r :=
      ((colorEquiv (completed j)).eq_symm_apply.symm).trans eq_comm
    constructor
    · rintro ⟨present, unused⟩
      exact ⟨present, fun j hit => unused j ((equivalent j).mpr hit)⟩
    · rintro ⟨present, unused⟩
      exact ⟨present, fun j hit => unused j ((equivalent j).mp hit)⟩
  have cap : blocked.card ≤ i := Finset.card_image_le.trans (by simp)
  change before.card ≤ after.card + i
  rw [equal]
  exact (Finset.card_le_card_sdiff_add_card (s := before) (t := blocked)).trans (Nat.add_le_add_left cap _)

theorem rowCodegree_avoidUsed [Fintype Color] (r s : Row) :
    rowCodegree (avoidUsed reserve completed) r s ≤ rowCodegree reserve r s := by
  apply Finset.card_le_card
  intro c hc
  have both := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hc).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr
    ⟨((avoidUsed_present reserve completed r c).mp both.1).1, ((avoidUsed_present reserve completed s c).mp both.2).1⟩⟩

end
end WeakTotalColoring.Rainbow.PartialMatching

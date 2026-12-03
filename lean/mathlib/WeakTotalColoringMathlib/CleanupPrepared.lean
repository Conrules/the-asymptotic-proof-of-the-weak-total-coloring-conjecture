import WeakTotalColoring.CleanupTests
import WeakTotalColoringMathlib.CleanupRuleTails

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open scoped Classical
open ConflictCleanup RealFiniteProbability

universe u v

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

theorem markedMeeting_length_cast_eq (d : ConflictCleanup H) (row : List S)
    (bits : Fin n → Bool) :
    ((({d with sampled := bits} : ConflictCleanup H).markedMeeting row).length : ℝ) =
      d.markedCount (rowItems H row).toFinset bits := by
  let marked := ({d with sampled := bits} : ConflictCleanup H).markedMeeting row
  change (marked.length : ℝ) = (((rowItems H row).toFinset.filter (d.Marks bits)).card : ℝ)
  have distinct : marked.Nodup := H.items_nodup.filter _
  rw [← List.toFinset_card_of_nodup distinct]
  congr 2
  ext i
  simp only [List.mem_toFinset, Finset.mem_filter, mem_rowItems]
  simp [marked, markedMeeting, H.mem_items, Marks, and_assoc, and_comm]

/-- Translate the two real tail estimates to the Boolean bad event used
by the rational local lemma. -/
theorem rowBad_mass_cast_le (d : ConflictCleanup H) (row : List S) {threshold markCap lowCap : Nat}
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {α β : ℝ}
    (marks : (realLaw n p p0 p1).mass (fun bits =>
      (markCap : ℝ) < d.markedCount (rowItems H row).toFinset bits) ≤ α)
    (low : (realLaw n p p0 p1).mass (fun bits => lowCap < lowSlotCount H row threshold bits) ≤ β) :
    ((law n p p0 p1).mass (d.rowBad row threshold markCap lowCap) : ℝ) ≤ α + β := by
  let P := realLaw n p p0 p1
  let A := fun (bits : Fin n → Bool) => (markCap : ℝ) < d.markedCount (rowItems H row).toFinset bits
  let B := fun (bits : Fin n → Bool) => lowCap < lowSlotCount H row threshold bits
  have repr : (fun bits => d.rowBad row threshold markCap lowCap bits = true) =
      fun bits => A bits ∨ B bits := by
    funext bits
    apply propext
    unfold rowBad A B
    rw [decide_eq_true_eq, ← markedMeeting_length_cast_eq]
    exact or_congr (by exact_mod_cast Iff.rfl) Iff.rfl
  have castMass := mass_realLaw p p0 p1 n (fun bits => d.rowBad row threshold markCap lowCap bits = true)
  simp only [Bool.decide_coe] at castMass
  rw [repr] at castMass
  rw [← castMass]
  exact (P.mass_or_le A B).trans (add_le_add marks low)

/-- With both cleanup tails available, there is a sampled retained host
whose low-degree row counts are bounded simultaneously. In particular,
the second degree completion affects at most lowCap + k·markCap tested
slots in each row. -/
theorem exists_retained_host_of_real_row_tails (d : ConflictCleanup H) {T : Type v} [DecidableEq T]
    (tests : List T) (nodup : tests.Nodup) (row : T → List S)
    {k slotDegreeCap rowSizeCap multiplicity hostCap threshold markCap lowCap : Nat}
    (uniform : H.IsUniform k) (slotDegree : ∀ s, H.degree s ≤ slotDegreeCap)
    (rowSize : ∀ t ∈ tests, (row t).length ≤ rowSizeCap)
    (rowDistinct : ∀ t ∈ tests, (row t).Nodup)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (hostDegree : ∀ i, (d.staticNeighbors i).card ≤ hostCap)
    {p badBound : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (α β : T → ℝ)
    (marks : ∀ t ∈ tests, (realLaw n p p0 p1).mass (fun bits =>
      (markCap : ℝ) < d.markedCount (rowItems H (row t)).toFinset bits) ≤ α t)
    (low : ∀ t ∈ tests, (realLaw n p p0 p1).mass (fun bits => lowCap < lowSlotCount H (row t) threshold bits)
      ≤ β t)
    (rowBound : ∀ t ∈ tests, α t + β t ≤ (badBound : ℝ))
    (small : 4 * badBound *
      ((rowSizeCap * slotDegreeCap * (hostCap ^ 4 * (k * multiplicity)) : Nat) + 1 : ℚ) ≤ 1) :
    ∃ bits : Fin n → Bool, ∀ t ∈ tests,
      lowSlotCount H (row t) threshold ({d with sampled := bits} : ConflictCleanup H).kept ≤
        lowCap + markCap * k := by
  let neighbors := d.sampledNeighbors (fun _ => true)
  have degree (i : Fin n) : (neighbors i).length ≤ hostCap := by
    have distinct : (neighbors i).Nodup := (List.nodup_finRange _).filter _
    exact (List.toFinset_card_of_nodup distinct).symm.le.trans (hostDegree i)
  have massBound : ∀ t ∈ tests, (law n p p0 p1).mass (d.rowBad (row t) threshold markCap lowCap) ≤
      badBound := by
    intro t ht
    exact_mod_cast (rowBad_mass_cast_le d (row t) p0 p1 (marks t ht) (low t ht)).trans (rowBound t ht)
  obtain ⟨bits, good⟩ := d.exists_cleanup_row_bounds tests nodup row uniform slotDegree rowSize
    times neighbors (d.mem_sampledNeighbors (fun _ => true)) degree p0 p1 massBound small
  refine ⟨bits, fun t ht => ?_⟩
  let sampled : ConflictCleanup H := {d with sampled := bits}
  have final := sampled.low_degree_after_le uniform (row t) (rowDistinct t ht) threshold
  exact Nat.le_trans final (Nat.add_le_add (good t ht).2 (Nat.mul_le_mul_right _ (good t ht).1))

end
end WeakTotalColoring.CleanupSampling

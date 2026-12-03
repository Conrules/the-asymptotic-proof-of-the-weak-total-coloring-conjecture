import WeakTotalColoring.CleanupCertificates
import WeakTotalColoring.CleanupSampling
import WeakTotalColoring.LocalTestAvoidance

namespace WeakTotalColoring.ConflictCleanup

universe u v

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

noncomputable def rowItems (H : MultiHypergraph S (Fin n)) (row : List S) : List (Fin n) :=
  open Classical in H.items.filter (fun i => decide (∃ s ∈ row, H.contains i s = true))

theorem mem_rowItems (row : List S) (i : Fin n) :
    i ∈ rowItems H row ↔ ∃ s ∈ row, H.contains i s = true := by
  simp [rowItems, H.mem_items]

theorem rowItems_length_le (row : List S) (slotBound : Nat)
    (degree : ∀ s, H.degree s ≤ slotBound) : (rowItems H row).length ≤ row.length * slotBound := by
  have subset : rowItems H row ⊆ row.flatMap H.incident := by
    intro i member
    obtain ⟨s, hs, hit⟩ := (mem_rowItems row i).mp member
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_filter.mpr ⟨H.mem_items i, hit⟩⟩
  exact Nat.le_trans ((List.filter_sublist.nodup H.items_nodup).length_le_of_subset subset)
    (Nibble.flatMap_length_le row H.incident slotBound (fun s _ => degree s))

noncomputable def lowSlotCount (H : MultiHypergraph S (Fin n)) (row : List S) (threshold : Nat)
    (bits : Fin n → Bool) : Nat :=
  (row.filter fun s => decide (slotDegree (H := H) bits s < threshold)).length

noncomputable def rowBad (d : ConflictCleanup H) (row : List S) (threshold markCap lowCap : Nat)
    (bits : Fin n → Bool) : Bool :=
  decide (markCap < (({d with sampled := bits} : ConflictCleanup H).markedMeeting row).length ∨
    lowCap < lowSlotCount H row threshold bits)

private theorem slotDegree_congr_on_row (row : List S) {s : S} (listed : s ∈ row) {a b : Fin n → Bool}
    (same : ∀ i ∈ rowItems H row, a i = b i) :
    slotDegree (H := H) a s = slotDegree (H := H) b s := by
  change (H.items.filter (fun i => a i && H.contains i s)).length =
    (H.items.filter (fun i => b i && H.contains i s)).length
  have eq : (fun i => a i && H.contains i s) = fun i => b i && H.contains i s := by
    funext i
    cases e : H.contains i s with
    | false => simp
    | true => simp [same i ((mem_rowItems row i).mpr ⟨s, listed, e⟩)]
  rw [eq]

theorem rowBad_local (d : ConflictCleanup H) (row : List S) (threshold markCap lowCap : Nat) :
    FiniteProbability.DependsOn (d.rowBad row threshold markCap lowCap)
      (fun j => ∃ i ∈ rowItems H row, (d.sampledRelations (fun _ => true)).Within 2 i j) := by
  classical
  intro a b same
  let R := d.sampledRelations (fun _ => true)
  have atRoots : ∀ i ∈ rowItems H row, a i = b i :=
    fun i hi => same i ⟨i, hi, R.within_self 2 i⟩
  have markedEq : ({d with sampled := a} : ConflictCleanup H).markedMeeting row =
      ({d with sampled := b} : ConflictCleanup H).markedMeeting row := by
    unfold markedMeeting
    apply congrArg (fun f : Fin n → Bool => H.items.filter f)
    funext i
    have equivalent : (d.Marks a i ∧ ∃ s ∈ row, H.contains i s = true) ↔
        d.Marks b i ∧ ∃ s ∈ row, H.contains i s = true := by
      by_cases hits : ∃ s ∈ row, H.contains i s = true
      · have hi := (mem_rowItems row i).mpr hits
        simpa only [hits, and_true] using d.marks_congr_of_agrees (fun j near => same j ⟨i, hi, near⟩)
      · simp [hits]
    simp only [← and_assoc]
    exact decide_eq_decide.mpr equivalent
  have lowEq : lowSlotCount H row threshold a = lowSlotCount H row threshold b := by
    unfold lowSlotCount
    apply congrArg List.length
    apply List.filter_congr
    intro s hs
    rw [slotDegree_congr_on_row row hs atRoots]
  simp only [rowBad, markedEq, lowEq]

noncomputable def testsAtSlot {T : Type v} (tests : List T) (row : T → List S) (s : S) : List T :=
  open Classical in tests.filter (fun t => decide (s ∈ row t))

noncomputable def testsAtItem {T : Type v} (H : MultiHypergraph S (Fin n))
    (tests : List T) (row : T → List S) (i : Fin n) : List T :=
  (H.slots.filter (H.contains i)).flatMap (testsAtSlot tests row)

theorem mem_testsAtItem_of_row {T : Type v} (tests : List T) (row : T → List S)
    {t : T} (listed : t ∈ tests) {i : Fin n} (meets : i ∈ rowItems H (row t)) :
    t ∈ testsAtItem H tests row i := by
  classical
  obtain ⟨s, hs, contains⟩ := (mem_rowItems (row t) i).mp meets
  exact List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨H.mem_slots s, contains⟩,
    List.mem_filter.mpr ⟨listed, decide_eq_true hs⟩⟩

theorem testsAtItem_length_le {T : Type v} (tests : List T) (row : T → List S)
    {k multiplicity : Nat} (uniform : H.IsUniform k)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity) (i : Fin n) :
    (testsAtItem H tests row i).length ≤ k * multiplicity := by
  have bound := Nibble.flatMap_length_le (H.slots.filter (H.contains i))
    (testsAtSlot tests row) multiplicity (fun s _ => times s)
  rwa [uniform i] at bound

/-- The two cleanup tests can be imposed simultaneously. A test reads
radius two around items meeting its slots. The dependency count uses the
slot multiplicity, the slot-degree cap, and the static item degree. -/
theorem exists_cleanup_row_bounds (d : ConflictCleanup H) {T : Type v} [DecidableEq T]
    (tests : List T) (nodup : tests.Nodup) (row : T → List S)
    {k slotDegreeCap rowSizeCap multiplicity hostCap threshold markCap lowCap : Nat}
    (uniform : H.IsUniform k) (slotDegree : ∀ s, H.degree s ≤ slotDegreeCap)
    (rowSize : ∀ t ∈ tests, (row t).length ≤ rowSizeCap)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ (d.sampledRelations (fun _ => true)).Neighbor i j)
    (degree : ∀ i, (neighbors i).length ≤ hostCap)
    {p badBound : Rat} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (massBound : ∀ t ∈ tests, (CleanupSampling.law n p p0 p1).mass
      (d.rowBad (row t) threshold markCap lowCap) ≤ badBound)
    (small : 4 * badBound *
      ((rowSizeCap * slotDegreeCap * (hostCap ^ 4 * (k * multiplicity)) : Nat) + 1 : Rat) ≤ 1) :
    ∃ bits : Fin n → Bool, ∀ t ∈ tests,
      (({d with sampled := bits} : ConflictCleanup H).markedMeeting (row t)).length ≤ markCap ∧
      lowSlotCount H (row t) threshold bits ≤ lowCap := by
  classical
  let roots := fun t => if t ∈ tests then rowItems H (row t) else []
  have lookup : ∀ t i, i ∈ roots t → t ∈ testsAtItem H tests row i := by
    intro t i hit
    have ht : t ∈ tests := by
      by_cases ht : t ∈ tests
      · exact ht
      · simp [roots, ht] at hit
    rw [show roots t = rowItems H (row t) from if_pos ht] at hit
    exact mem_testsAtItem_of_row tests row ht hit
  have sizeRoot : ∀ t ∈ tests, (roots t).length ≤ rowSizeCap * slotDegreeCap := by
    intro t ht
    rw [show roots t = rowItems H (row t) from if_pos ht]
    exact Nat.le_trans (rowItems_length_le _ slotDegreeCap slotDegree)
      (Nat.mul_le_mul_right _ (rowSize t ht))
  have through : ∀ i, (testsAtItem H tests row i).length ≤ k * multiplicity :=
    testsAtItem_length_le tests row uniform times
  obtain ⟨bits, avoids⟩ := Nibble.exists_avoiding_neighborhood_tests
    (fun _ : Fin n => FiniteProbability.bernoulli p p0 p1) (d.sampledRelations (fun _ => true))
    neighbors adjacent tests nodup roots (testsAtItem H tests row) lookup 2 hostCap
    (rowSizeCap * slotDegreeCap) (k * multiplicity) badBound degree sizeRoot through
    (fun t => d.rowBad (row t) threshold markCap lowCap)
    (fun t ht => by simpa only [roots, if_pos ht] using d.rowBad_local (row t) threshold markCap lowCap)
    massBound small
  refine ⟨bits, fun t ht => ?_⟩
  have result := avoids t ht
  unfold rowBad at result
  have good := of_decide_eq_false result
  exact ⟨Nat.le_of_not_gt (fun h => good (.inl h)), Nat.le_of_not_gt (fun h => good (.inr h))⟩

end WeakTotalColoring.ConflictCleanup

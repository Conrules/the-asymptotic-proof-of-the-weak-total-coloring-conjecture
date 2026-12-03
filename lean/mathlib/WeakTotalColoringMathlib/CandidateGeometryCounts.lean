import WeakTotalColoring.LocalTestAvoidance
import WeakTotalColoringMathlib.CandidateReadCaps

namespace WeakTotalColoring

universe u v w

noncomputable section
open scoped Classical BigOperators

namespace MainOperationExperiment

variable {n : ℕ} {Label : Type u} {Ambient : Type v}

/-- Every competitor is in a label row of the proposed operation. -/
theorem competitors_length_le_of_label_caps (d : MainOperationExperiment n Label Ambient)
    (i : Fin n) (L Q : ℕ) (hLength : (d.labels i).length ≤ L)
    (hLabel : ∀ label ∈ d.labels i, (d.labelRow label).length ≤ Q) :
    (d.competitors i).length ≤ L * Q := by
  have hListed : d.competitors i ⊆ (d.labels i).flatMap d.labelRow := by
    intro j hj
    obtain ⟨_, label, hI, hJ⟩ := (d.mem_competitors i j).mp hj
    exact List.mem_flatMap.mpr ⟨label, hI, by simp [labelRow, hJ]⟩
  have hNoDup : (d.competitors i).Nodup := (List.nodup_finRange _).filter _
  exact (hNoDup.length_le_of_subset hListed).trans
    ((Nibble.flatMap_length_le (d.labels i) d.labelRow Q hLabel).trans (Nat.mul_le_mul_right _ hLength))

end MainOperationExperiment

namespace CandidateGeometry

variable {n : ℕ} {V : Type u}

def touched (center : Fin n → V) (leaves : Fin n → Finset V) (i : Fin n) : Finset V :=
  insert (center i) (leaves i)

def atPosition (center : Fin n → V) (leaves : Fin n → Finset V) (v x : V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => center i = v ∧ x ∈ leaves i)

/-- Two vertices occur together only in the operations centered at one of them
or at a common neighbor. Each such center uses at most Q operations through the pair. -/
theorem touched_pair_count_le (center : Fin n → V) (leaves : Fin n → Finset V)
    (neighbors : V → Finset V) (Q D₂ : ℕ)
    (hAdj : ∀ i x, x ∈ leaves i → center i ∈ neighbors x)
    (hPosition : ∀ v x, (atPosition center leaves v x).card ≤ Q)
    (x y : V) (distinct : x ≠ y) (hCommon : ((neighbors x) ∩ (neighbors y)).card ≤ D₂) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ touched center leaves i ∧ y ∈ touched center leaves i)).card ≤
      Q * (D₂ + 2) := by
  let relevant := (Finset.univ : Finset (Fin n)).filter (fun i => x ∈ touched center leaves i ∧ y ∈ touched center leaves i)
  let centers := insert x (insert y (neighbors x ∩ neighbors y))
  let fiber (v : V) := relevant.filter (fun i => center i = v)
  have hCover : relevant ⊆ centers.biUnion fiber := by
    intro i hi
    obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_biUnion.mpr
    refine ⟨center i, ?_, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    by_cases hX : center i = x
    · exact Finset.mem_insert.mpr (Or.inl hX)
    · by_cases hY : center i = y
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (Or.inl hY)))
      · have hXL : x ∈ leaves i := (Finset.mem_insert.mp hx).resolve_left (Ne.symm hX)
        have hYL : y ∈ leaves i := (Finset.mem_insert.mp hy).resolve_left (Ne.symm hY)
        exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inr
          (Finset.mem_inter.mpr ⟨hAdj i x hXL, hAdj i y hYL⟩))))
  have hFiber (v : V) : (fiber v).card ≤ Q := by
    by_cases hX : v = x
    · have hSub : fiber v ⊆ atPosition center leaves v y := by
        intro i hi
        obtain ⟨listed, hCenter⟩ := Finset.mem_filter.mp hi
        have hY := (Finset.mem_filter.mp listed).2.2
        have hNo : y ≠ center i := by rw [hCenter, hX]; exact distinct.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCenter, (Finset.mem_insert.mp hY).resolve_left hNo⟩
      exact (Finset.card_le_card hSub).trans (hPosition v y)
    · have hSub : fiber v ⊆ atPosition center leaves v x := by
        intro i hi
        obtain ⟨listed, hCenter⟩ := Finset.mem_filter.mp hi
        have hXX := (Finset.mem_filter.mp listed).2.1
        have hNo : x ≠ center i := by rw [hCenter]; exact Ne.symm hX
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCenter, (Finset.mem_insert.mp hXX).resolve_left hNo⟩
      exact (Finset.card_le_card hSub).trans (hPosition v x)
  have hCenters : centers.card ≤ D₂ + 2 := by
    have a := Finset.card_insert_le x (insert y (neighbors x ∩ neighbors y))
    have b := Finset.card_insert_le y (neighbors x ∩ neighbors y)
    dsimp only [centers]
    omega
  change relevant.card ≤ _
  calc
    _ ≤ (centers.biUnion fiber).card := Finset.card_le_card hCover
    _ ≤ ∑ v ∈ centers, (fiber v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ centers, Q := Finset.sum_le_sum (fun v _ => hFiber v)
    _ = centers.card * Q := by simp [Finset.sum_const]
    _ ≤ _ := by
      rw [Nat.mul_comm Q]
      exact Nat.mul_le_mul_right _ hCenters

/-- A vertex appears as a center or leaf on at most twice its degree times the position cap. -/
theorem touched_count_le (center : Fin n → V) (leaves : Fin n → Finset V)
    (neighbors : V → Finset V) (Q D : ℕ)
    (hLeaves : ∀ i, (leaves i).Nonempty)
    (hAdj : ∀ i x, x ∈ leaves i → center i ∈ neighbors x ∧ x ∈ neighbors (center i))
    (hPosition : ∀ v x, (atPosition center leaves v x).card ≤ Q)
    (x : V) (hDegree : (neighbors x).card ≤ D) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ touched center leaves i)).card ≤ 2 * Q * D := by
  let relevant := (Finset.univ : Finset (Fin n)).filter (fun i => x ∈ touched center leaves i)
  let centered := (neighbors x).biUnion (fun y => atPosition center leaves x y)
  let asLeaf := (neighbors x).biUnion (fun y => atPosition center leaves y x)
  have hSubset : relevant ⊆ centered ∪ asLeaf := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    by_cases hc : center i = x
    · obtain ⟨y, hy⟩ := hLeaves i
      have hAdj' := (hAdj i y hy).2
      rw [hc] at hAdj'
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨y, hAdj',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hy⟩⟩)
    · have hLeaf : x ∈ leaves i := (Finset.mem_insert.mp h).resolve_left (Ne.symm hc)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨center i, (hAdj i x hLeaf).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hLeaf⟩⟩)
  have hcBound : centered.card ≤ D * Q := by
    calc
      _ ≤ ∑ y ∈ neighbors x, (atPosition center leaves x y).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ neighbors x, Q := Finset.sum_le_sum (fun y _ => hPosition x y)
      _ = (neighbors x).card * Q := by simp [Finset.sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ hDegree
  have hlBound : asLeaf.card ≤ D * Q := by
    calc
      _ ≤ ∑ y ∈ neighbors x, (atPosition center leaves y x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ neighbors x, Q := Finset.sum_le_sum (fun y _ => hPosition y x)
      _ = (neighbors x).card * Q := by simp [Finset.sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ hDegree
  have ht := (Finset.card_le_card hSubset).trans (Finset.card_union_le _ _)
  change relevant.card ≤ _
  nlinarith only [ht, hcBound, hlBound]

/-- Using either direction of one edge costs at most two position caps. -/
theorem oriented_edge_use_le (center : Fin n → V) (leaves : Fin n → Finset V) (Q : ℕ)
    (hPosition : ∀ v x, (atPosition center leaves v x).card ≤ Q) (x y : V) :
    (atPosition center leaves x y ∪ atPosition center leaves y x).card ≤ 2 * Q := by
  have h := Finset.card_union_le (atPosition center leaves x y) (atPosition center leaves y x)
  have hxy := hPosition x y
  have hyx := hPosition y x
  omega

end CandidateGeometry

namespace MultiHypergraph

variable {S : Type u} {V : Type v} {n : ℕ}

/-- Codegrees of the candidate host follow from the projection of nonprivate slots to
vertices and the pair-occurrence bound. Private slots contribute at most one. -/
theorem codegree_le_of_slot_projection (H : MultiHypergraph S (Fin n))
    (vertexOf : S → Option V) (touch : Fin n → Finset V) (pairCap : ℕ)
    (hPrivate : ∀ s, vertexOf s = none → H.degree s ≤ 1)
    (hTouch : ∀ {s v i}, vertexOf s = some v → H.contains i s = true → v ∈ touch i)
    (hSame : ∀ {s t v i}, s ≠ t → vertexOf s = some v → vertexOf t = some v →
      H.contains i s = true → H.contains i t = false)
    (hPair : ∀ v w, v ≠ w →
      ((Finset.univ : Finset (Fin n)).filter (fun i => v ∈ touch i ∧ w ∈ touch i)).card ≤ pairCap)
    (s t : S) (distinct : s ≠ t) :
    H.codegree s t ≤ max 1 pairCap := by
  let both := (H.incident s).filter (fun i => H.contains i t)
  have hDegreeS : H.codegree s t ≤ H.degree s := List.length_filter_le _ _
  have hDegreeT : H.codegree s t ≤ H.degree t := by
    have hSwap : H.codegree s t = H.codegree t s := by simp [codegree, incident, List.filter_filter, Bool.and_comm]
    rw [hSwap]
    exact List.length_filter_le _ _
  cases hs : vertexOf s with
  | none => exact hDegreeS.trans ((hPrivate s hs).trans (le_max_left _ _))
  | some v =>
    cases ht : vertexOf t with
    | none => exact hDegreeT.trans ((hPrivate t ht).trans (le_max_left _ _))
    | some w =>
      by_cases eq : v = w
      · subst w
        have hNil : both = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i hi
          have hFalse := hSame distinct hs ht ((List.mem_filter.mp hi).2)
          simp [hFalse]
        change both.length ≤ _
        rw [hNil]
        exact Nat.zero_le _
      · have hSubset : both.toFinset ⊆ Finset.univ.filter (fun i => v ∈ touch i ∧ w ∈ touch i) := by
          intro i hi
          obtain ⟨hI, hT⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hTouch hs (List.mem_filter.mp hI).2, hTouch ht hT⟩
        have hNoDup : both.Nodup := (H.items_nodup.filter _).filter _
        have hCount := (Finset.card_le_card hSubset).trans (hPair v w eq)
        rw [List.toFinset_card_of_nodup hNoDup] at hCount
        exact hCount.trans (le_max_right _ _)

end MultiHypergraph

end
end WeakTotalColoring

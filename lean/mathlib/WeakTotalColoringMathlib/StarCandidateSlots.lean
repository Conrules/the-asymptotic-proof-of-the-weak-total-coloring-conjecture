import WeakTotalColoring.Reserve
import WeakTotalColoringMathlib.GraphFinsets
import WeakTotalColoringMathlib.StarPermissionMasks

namespace WeakTotalColoring.StarCandidateSlots

open StarTrialLayout
universe u v

noncomputable section
open scoped Classical

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C} {n : ℕ}

def leafSlot (op : StarOperation old missing) (i : Fin op.size) : OperationSlot V :=
  if op.isTarget i then .target (op.leaf i) else .shared (op.leaf i)

theorem leafSlot_injective (op : StarOperation old missing) : Function.Injective (leafSlot op) := by
  intro i j h
  by_cases hi : op.isTarget i <;> by_cases hj : op.isTarget j <;> simp [leafSlot, hi, hj] at h
  · exact op.leaf_injective h
  · exact op.leaf_injective h

def publicSlots (op : StarOperation old missing) : Finset (OperationSlot V) :=
  Finset.univ.image (leafSlot op) ∪ if IsPath op then {.shared op.center} else ∅

theorem target_mem_publicSlots (op : StarOperation old missing) (x : V) :
    OperationSlot.target x ∈ publicSlots op ↔ ∃ i, op.leaf i = x ∧ op.isTarget i := by
  have hLeaf (i : Fin op.size) : leafSlot op i = OperationSlot.target x ↔ op.leaf i = x ∧ op.isTarget i := by
    by_cases h : op.isTarget i <;> simp [leafSlot, h]
  by_cases h : IsPath op <;> simp [publicSlots, h, Finset.mem_image, hLeaf]

theorem shared_mem_publicSlots (op : StarOperation old missing) (x : V) :
    OperationSlot.shared x ∈ publicSlots op ↔
      (IsPath op ∧ op.center = x) ∨ ∃ i, op.leaf i = x ∧ ¬op.isTarget i := by
  have hLeaf (i : Fin op.size) : leafSlot op i = OperationSlot.shared x ↔ op.leaf i = x ∧ ¬op.isTarget i := by
    by_cases h : op.isTarget i <;> simp [leafSlot, h]
  by_cases h : IsPath op
  · simp [publicSlots, h, Finset.mem_image, hLeaf, eq_comm]
  · simp [publicSlots, h, Finset.mem_image, hLeaf]

theorem target_shared_no_overlap (op : StarOperation old missing) (x : V)
    (hTarget : OperationSlot.target x ∈ publicSlots op) : OperationSlot.shared x ∉ publicSlots op := by
  intro hShared
  obtain ⟨i, hi, ht⟩ := (target_mem_publicSlots op x).mp hTarget
  rcases (shared_mem_publicSlots op x).mp hShared with h | ⟨j, hj, ha⟩
  · exact leaf_ne_center op i (hi.trans h.2.symm)
  · have he : i = j := op.leaf_injective (hi.trans hj.symm)
    exact ha (he ▸ ht)

theorem publicSlots_card (op : StarOperation old missing) :
    (publicSlots op).card = op.size + if IsPath op then 1 else 0 := by
  let leaves := (Finset.univ : Finset (Fin op.size)).image (leafSlot op)
  have hCard : leaves.card = op.size := by
    rw [Finset.card_image_of_injective _ (leafSlot_injective op)]
    exact Fintype.card_fin _
  by_cases path : IsPath op
  · have hDisj : Disjoint leaves ({OperationSlot.shared op.center} : Finset (OperationSlot V)) := by
      apply Finset.disjoint_left.mpr
      intro slot hSlot atCenter
      obtain ⟨i, _, h₁⟩ := Finset.mem_image.mp hSlot
      have h₂ : leafSlot op i = OperationSlot.shared op.center := h₁.trans (Finset.mem_singleton.mp atCenter)
      by_cases ht : op.isTarget i
      · simp [leafSlot, ht] at h₂
      · exact leaf_ne_center op i (by simpa [leafSlot, ht] using h₂)
    simp only [publicSlots, path, if_true]
    change (leaves ∪ {OperationSlot.shared op.center}).card = _
    rw [Finset.card_union_of_disjoint hDisj, hCard, Finset.card_singleton]
  · simp only [publicSlots, path, if_false, Finset.union_empty, Nat.add_zero]
    exact hCard

def privateSize (ops : Fin n → StarOperation old missing) (k : ℕ) (i : Fin n) : ℕ :=
  k - (publicSlots (ops i)).card

abbrev Slot (ops : Fin n → StarOperation old missing) (k : ℕ) :=
  OperationSlot V ⊕ (Σ i : Fin n, Fin (privateSize ops k i))

private def publicEquiv (V : Type u) : (V ⊕ V) ≃ OperationSlot V where
  toFun := Sum.elim OperationSlot.target OperationSlot.shared
  invFun
    | .target x => Sum.inl x
    | .shared x => Sum.inr x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

@[instance_reducible] def slotFintype (ops : Fin n → StarOperation old missing) (k : ℕ) : Fintype (Slot ops k) := by
  letI := G.vertexFintype
  letI : Fintype (OperationSlot V) := Fintype.ofEquiv (V ⊕ V) (publicEquiv V)
  exact inferInstance

def slotSet (ops : Fin n → StarOperation old missing) (k : ℕ) (i : Fin n) : Finset (Slot ops k) :=
  (publicSlots (ops i)).image Sum.inl ∪
    (Finset.univ : Finset (Fin (privateSize ops k i))).image (fun j => Sum.inr ⟨i, j⟩)

theorem public_mem_slotSet (ops : Fin n → StarOperation old missing) (k : ℕ) (i : Fin n) (s : OperationSlot V) :
    Sum.inl s ∈ slotSet ops k i ↔ s ∈ publicSlots (ops i) := by
  simp [slotSet, Finset.mem_union, Finset.mem_image]

theorem private_mem_slotSet (ops : Fin n → StarOperation old missing) (k : ℕ) (i j : Fin n)
    (s : Fin (privateSize ops k j)) :
    Sum.inr ⟨j, s⟩ ∈ slotSet ops k i ↔ i = j := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h
      cases he
    · obtain ⟨q, _, he⟩ := Finset.mem_image.mp h
      exact congrArg Sigma.fst (Sum.inr.inj he)
  · rintro rfl
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)

theorem slotSet_card (ops : Fin n → StarOperation old missing) (k : ℕ) (i : Fin n)
    (fits : (publicSlots (ops i)).card ≤ k) : (slotSet ops k i).card = k := by
  let left := (publicSlots (ops i)).image (Sum.inl : OperationSlot V → Slot ops k)
  let right := (Finset.univ : Finset (Fin (privateSize ops k i))).image (fun j => (Sum.inr ⟨i,j⟩ : Slot ops k))
  have hdisj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro s hl hr
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨q, _, he⟩ := Finset.mem_image.mp hr
    cases he
  have hInj : Function.Injective (fun j : Fin (privateSize ops k i) => (Sum.inr ⟨i,j⟩ : Slot ops k)) := by
    intro s t he
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2
  change (left ∪ right).card = k
  rw [Finset.card_union_of_disjoint hdisj]
  dsimp only [left, right]
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ hInj,
    Finset.card_univ, Fintype.card_fin, privateSize]
  omega

/-- The base host pads every star's public slots by private slots of its own. -/
def host (ops : Fin n → StarOperation old missing) (k : ℕ) (positive : 0 < k)
    (fits : ∀ i, (publicSlots (ops i)).card ≤ k) : MultiHypergraph (Slot ops k) (Fin n) := by
  letI := slotFintype ops k
  exact {
    slots := (Finset.univ : Finset (Slot ops k)).toList
    items := List.finRange n
    slots_nodup := Finset.nodup_toList _
    items_nodup := List.nodup_finRange _
    mem_slots := fun s => Finset.mem_toList.mpr (Finset.mem_univ s)
    mem_items := fun _ => by simp
    contains := fun i s => decide (s ∈ slotSet ops k i)
    nonempty_item := fun i => by
      have hCard : 0 < (slotSet ops k i).card := by rwa [slotSet_card ops k i (fits i)]
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hCard
      exact ⟨s, decide_eq_true hs⟩
  }

theorem host_contains_iff (ops : Fin n → StarOperation old missing) (k : ℕ) (positive : 0 < k)
    (fits : ∀ i, (publicSlots (ops i)).card ≤ k) (i : Fin n) (s : Slot ops k) :
    (host ops k positive fits).contains i s = true ↔ s ∈ slotSet ops k i := by
  change decide (s ∈ slotSet ops k i) = true ↔ _
  exact @decide_eq_true_iff (s ∈ slotSet ops k i) _

theorem host_uniform (ops : Fin n → StarOperation old missing) (k : ℕ) (positive : 0 < k)
    (fits : ∀ i, (publicSlots (ops i)).card ≤ k) : (host ops k positive fits).IsUniform k := by
  let H := host ops k positive fits
  intro i
  have hSet : (H.slots.filter (H.contains i)).toFinset = slotSet ops k i := by
    ext s
    rw [List.mem_toFinset, List.mem_filter, host_contains_iff]
    exact ⟨fun h => h.2, fun h => ⟨H.mem_slots s, h⟩⟩
  have hCard := List.toFinset_card_of_nodup (H.slots_nodup.filter (H.contains i))
  rw [hSet, slotSet_card ops k i (fits i)] at hCard
  exact hCard.symm

def publicVertex : OperationSlot V → V
  | .target x => x
  | .shared x => x

def vertexOf (ops : Fin n → StarOperation old missing) (k : ℕ) : Slot ops k → Option V :=
  Sum.elim (some ∘ publicVertex) (fun _ => none)

def leaves (op : StarOperation old missing) : Finset V := Finset.univ.image op.leaf

abbrev neighbors (G : Graph V) (v : V) : Finset V := GraphFinsets.neighbors G v

theorem mem_leaves (op : StarOperation old missing) (v : V) :
    v ∈ leaves op ↔ ∃ j, op.leaf j = v := by simp [leaves, Finset.mem_image]

theorem mem_neighbors (G : Graph V) (x y : V) : y ∈ neighbors G x ↔ G.Adj x y :=
  GraphFinsets.mem_neighbors G x y

theorem neighbors_card (G : Graph V) (x : V) : (neighbors G x).card = G.degree x :=
  GraphFinsets.neighbors_card G x

theorem common_neighbors_card (G : Graph V) (x y : V) :
    (neighbors G x ∩ neighbors G y).card = G.codegree x y :=
  GraphFinsets.common_neighbors_card G x y

theorem publicSlots_same_vertex (op : StarOperation old missing) {s t : OperationSlot V}
    (hs : s ∈ publicSlots op) (ht : t ∈ publicSlots op) (eq : publicVertex s = publicVertex t) : s = t := by
  cases s with
  | target x =>
    cases t with
    | target y => exact congrArg OperationSlot.target eq
    | shared y =>
      change x = y at eq
      subst y
      exact (target_shared_no_overlap op x hs ht).elim
  | shared x =>
    cases t with
    | target y =>
      change x = y at eq
      subst y
      exact (target_shared_no_overlap op x ht hs).elim
    | shared y => exact congrArg OperationSlot.shared eq

theorem public_vertex_mem_touched (op : StarOperation old missing) {s : OperationSlot V}
    (hs : s ∈ publicSlots op) : publicVertex s ∈ insert op.center (leaves op) := by
  cases s with
  | target v =>
    obtain ⟨i, hi, _⟩ := (target_mem_publicSlots op v).mp hs
    exact Finset.mem_insert.mpr (Or.inr ((mem_leaves op v).mpr ⟨i, hi⟩))
  | shared v =>
    rcases (shared_mem_publicSlots op v).mp hs with hc | ⟨i, hi, _⟩
    · exact Finset.mem_insert.mpr (Or.inl hc.2.symm)
    · exact Finset.mem_insert.mpr (Or.inr ((mem_leaves op v).mpr ⟨i, hi⟩))

theorem host_private_degree_le_one (ops : Fin n → StarOperation old missing) (k : ℕ) (positive : 0 < k)
    (fits : ∀ i, (publicSlots (ops i)).card ≤ k) (p : Σ i : Fin n, Fin (privateSize ops k i)) :
    (host ops k positive fits).degree (Sum.inr p) ≤ 1 := by
  let H := host ops k positive fits
  have hSub : H.incident (Sum.inr p) ⊆ [p.1] := by
    intro i hi
    have hContains := (List.mem_filter.mp hi).2
    have hSlot := (host_contains_iff ops k positive fits i (Sum.inr p)).mp hContains
    have hi' := (private_mem_slotSet ops k i p.1 p.2).mp hSlot
    simpa only [List.mem_singleton] using hi'
  exact ((H.items_nodup.filter _).length_le_of_subset hSub)

/-- The star host inherits the codegree cap supplied by graph codegrees and the
number of operations through a center–leaf position. -/
theorem host_codegree_le (ops : Fin n → StarOperation old missing) (k : ℕ) (positive : 0 < k)
    (fits : ∀ i, (publicSlots (ops i)).card ≤ k) (Q D₂ : ℕ)
    (hPosition : ∀ v x, (CandidateGeometry.atPosition (fun i => (ops i).center) (fun i => leaves (ops i)) v x).card ≤ Q)
    (hCodegree : ∀ v w, v ≠ w → G.codegree v w ≤ D₂)
    (s t : Slot ops k) (hne : s ≠ t) :
    (host ops k positive fits).codegree s t ≤ max 1 (Q * (D₂ + 2)) := by
  let H := host ops k positive fits
  let touch := CandidateGeometry.touched (fun i => (ops i).center) (fun i => leaves (ops i))
  apply H.codegree_le_of_slot_projection (vertexOf ops k) touch (Q * (D₂ + 2)) _ _ _ _ s t hne
  · intro s hs
    cases s with
    | inl p => contradiction
    | inr p => exact host_private_degree_le_one ops k positive fits p
  · intro s v i hs hc
    cases s with
    | inr p => contradiction
    | inl p =>
      have hv : publicVertex p = v := Option.some.inj hs
      rw [← hv]
      exact public_vertex_mem_touched (ops i)
        ((public_mem_slotSet ops k i p).mp ((host_contains_iff ops k positive fits i _).mp hc))
  · intro s t v i ne hs ht hc
    apply Bool.eq_false_iff.mpr
    intro hT
    cases s with
    | inr p => contradiction
    | inl p =>
      cases t with
      | inr q => contradiction
      | inl q =>
        have hp : p ∈ publicSlots (ops i) :=
          (public_mem_slotSet ops k i p).mp ((host_contains_iff ops k positive fits i _).mp hc)
        have hq : q ∈ publicSlots (ops i) :=
          (public_mem_slotSet ops k i q).mp ((host_contains_iff ops k positive fits i _).mp hT)
        exact ne (congrArg Sum.inl (publicSlots_same_vertex (ops i) hp hq (Option.some.inj (hs.trans ht.symm))))
  · intro v w ne
    refine CandidateGeometry.touched_pair_count_le _ _ (neighbors G) Q D₂ ?_ hPosition v w ne ?_
    · intro i x hx
      obtain ⟨j, hLeaf⟩ := (mem_leaves (ops i) x).mp hx
      rw [← hLeaf]
      exact (mem_neighbors G _ _).mpr (G.adj_symm ((ops i).leaf_adj j))
    · rw [common_neighbors_card]
      exact hCodegree v w ne

end
end WeakTotalColoring.StarCandidateSlots

import WeakTotalColoringMathlib.WeightedStarMeans

namespace WeakTotalColoring.WeightedStars

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}
variable {old : EdgeColoring G C} {missing : V → C} {n : Nat}
variable (family : WeightedStars old missing n)

noncomputable section
open scoped Classical BigOperators
open StarCandidateSlots StarTrialLayout CandidateGeometry

def pathCenterWeight (v : V) : Rat :=
  ∑ i ∈ Finset.univ.filter (fun i => (family.operations i).center = v ∧ IsPath (family.operations i)),
    family.weight i

def auxiliaryLeafWeight (v : V) : Rat :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ p, (family.operations i).leaf p = v ∧ ¬ (family.operations i).isTarget p),
    family.weight i

def internalLeafWeight (v : V) : Rat :=
  ∑ i ∈ Finset.univ.filter (fun i => family.targetRole i v = true), family.weight i

def arcCount (op : StarOperation old missing) : Nat :=
  (Finset.univ.filter (fun i => (op.next i).isSome = true)).card

def arcCenterWeight (v : V) : Rat :=
  ∑ i ∈ Finset.univ.filter (fun i => (family.operations i).center = v),
    family.weight i * (arcCount (family.operations i) : Rat)

theorem arcs_and_path_eq_size (i : Fin n) :
    let op := family.operations i
    arcCount op + (if IsPath op then 1 else 0) = op.size := by
  let op := family.operations i
  let terminal := (Finset.univ : Finset (Fin op.size)).filter (fun j => op.next j = none)
  have both := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin op.size)))
    (fun j => (op.next j).isSome = true)
  have second : (Finset.univ.filter (fun j => ¬ (op.next j).isSome = true)) = terminal := by
    ext j
    cases h : op.next j <;> simp [terminal, h]
  rw [second] at both
  have hLe : terminal.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    exact family.oneTerminal i x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hPath : terminal.card = if IsPath op then 1 else 0 := by
    by_cases path : IsPath op
    · obtain ⟨j, last⟩ := path
      have positive : 0 < terminal.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, last⟩⟩
      rw [if_pos ⟨j,last⟩]
      omega
    · rw [if_neg path]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        (fun j hj => path ⟨j, (Finset.mem_filter.mp hj).2⟩))
  rw [hPath, Finset.card_univ, Fintype.card_fin] at both
  exact both

theorem leaves_card_eq_size (op : StarOperation old missing) : (leaves op).card = op.size := by
  rw [leaves, Finset.card_image_of_injective _ (fun _ _ h => op.leaf_injective h),
    Finset.card_univ, Fintype.card_fin]

theorem sum_positionWeight_at_center [Fintype V] (v : V) :
    (∑ x : V, family.positionWeight v x) = family.arcCenterWeight v + family.pathCenterWeight v := by
  unfold positionWeight atPosition arcCenterWeight pathCenterWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let op := family.operations i
  change (∑ x, if op.center = v ∧ x ∈ leaves op then family.weight i else 0) =
      (if op.center = v then family.weight i * (arcCount op : Rat) else 0) +
        (if op.center = v ∧ IsPath op then family.weight i else 0)
  by_cases center : op.center = v
  · simp only [center, true_and, if_true]
    rw [← Finset.sum_filter]
    have all : Finset.univ.filter (fun x => x ∈ leaves op) = leaves op := by ext x; simp
    rw [all, Finset.sum_const, nsmul_eq_mul, leaves_card_eq_size]
    have size := family.arcs_and_path_eq_size i
    change arcCount op + (if IsPath op then 1 else 0) = op.size at size
    rw [← size, Nat.cast_add, add_mul, mul_comm (arcCount op : Rat)]
    split <;> simp
  · simp [center]

theorem sharedWeight_eq_path_plus_auxiliary (v : V) :
    ((family.host.incident (family.sharedSlot v)).map family.weight).sum =
      family.pathCenterWeight v + family.auxiliaryLeafWeight v := by
  let row := family.host.incident (family.sharedSlot v)
  have nodup : row.Nodup := family.host.items_nodup.filter _
  rw [← List.sum_toFinset _ nodup]
  have rows : row.toFinset = Finset.univ.filter (fun i =>
      (IsPath (family.operations i) ∧ (family.operations i).center = v) ∨
      ∃ p, (family.operations i).leaf p = v ∧ ¬ (family.operations i).isTarget p) := by
    ext i
    rw [List.mem_toFinset, Finset.mem_filter]
    exact ((family.public_incident_iff _ i).trans (shared_mem_publicSlots (family.operations i) v)).trans
      (by simp)
  rw [rows]
  unfold pathCenterWeight auxiliaryLeafWeight
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let op := family.operations i
  change (if (IsPath op ∧ op.center=v) ∨ (∃ p, op.leaf p=v ∧ ¬op.isTarget p) then family.weight i else 0) =
    (if op.center=v ∧ IsPath op then family.weight i else 0) +
      (if ∃ p, op.leaf p=v ∧ ¬op.isTarget p then family.weight i else 0)
  by_cases atPath : IsPath op ∧ op.center=v
  · have noAux : ¬ ∃ p, op.leaf p=v ∧ ¬op.isTarget p := by
      rintro ⟨p, atLeaf, _⟩
      exact leaf_ne_center op p (atLeaf.trans atPath.2.symm)
    simp [atPath, noAux]
  · have noPath : ¬ (op.center=v ∧ IsPath op) := fun bad => atPath ⟨bad.2,bad.1⟩
    simp [atPath, noPath]

/-- Sum weights at a fixed leaf over any family of centers. Each
operation is counted at its single center. -/
theorem sum_positions_at_leaf (x : V) (centers : Finset V) :
    (∑ v ∈ centers, family.positionWeight v x) =
      ∑ i : Fin n, if (family.operations i).center ∈ centers ∧ x ∈ leaves (family.operations i)
        then family.weight i else 0 := by
  unfold positionWeight atPosition
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let op := family.operations i
  change (∑ v ∈ centers, if op.center=v ∧ x∈leaves op then family.weight i else 0) =
    if op.center∈centers ∧ x∈leaves op then family.weight i else 0
  by_cases leaf : x ∈ leaves op
  · simp only [leaf, and_true]
    by_cases belongs : op.center ∈ centers
    · rw [if_pos belongs, Finset.sum_eq_single op.center]
      · simp
      · intro v _ ne
        simp [Ne.symm ne]
      · exact fun absent => (absent belongs).elim
    · rw [if_neg belongs]
      apply Finset.sum_eq_zero
      intro v hv
      have ne : op.center ≠ v := fun eq => belongs (eq ▸ hv)
      simp [ne]
  · simp [leaf]

theorem targetWeight_eq_position_sum [Fintype V] (allowed : V → V → Prop)
    (target : ∀ i j, (family.operations i).isTarget j ↔
      allowed (family.operations i).center ((family.operations i).leaf j)) (x : V) :
    ((family.host.incident (family.targetSlot x)).map family.weight).sum =
      ∑ v ∈ Finset.univ.filter (fun v => allowed v x), family.positionWeight v x := by
  let row := family.host.incident (family.targetSlot x)
  have nodup : row.Nodup := family.host.items_nodup.filter _
  rw [← List.sum_toFinset _ nodup, family.sum_positions_at_leaf]
  have rows : row.toFinset = Finset.univ.filter (fun i =>
      (family.operations i).center ∈ Finset.univ.filter (fun v => allowed v x) ∧ x ∈ leaves (family.operations i)) := by
    ext i
    rw [List.mem_toFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, mem_leaves]
    change i ∈ family.host.incident (Sum.inl (.target x)) ↔
      allowed (family.operations i).center x ∧ ∃ j, (family.operations i).leaf j = x
    rw [family.public_incident_iff (.target x) i, target_mem_publicSlots]
    constructor
    · rintro ⟨p, eq, has⟩
      exact ⟨eq ▸ (target i p).mp has, p, eq⟩
    · rintro ⟨ok, p, eq⟩
      exact ⟨p, eq, (target i p).mpr (eq.symm ▸ ok)⟩
  rw [rows, Finset.sum_filter]

theorem auxiliaryWeight_eq_position_sum [Fintype V] (allowed : V → V → Prop)
    (target : ∀ i j, (family.operations i).isTarget j ↔
      allowed (family.operations i).center ((family.operations i).leaf j)) (x : V) :
    family.auxiliaryLeafWeight x =
      ∑ v ∈ Finset.univ.filter (fun v => ¬ allowed v x), family.positionWeight v x := by
  rw [family.sum_positions_at_leaf]
  unfold auxiliaryLeafWeight
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_leaves]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨p, eq, absent⟩
    exact ⟨eq ▸ (not_congr (target i p)).mp absent, p, eq⟩
  · rintro ⟨bad, p, eq⟩
    exact ⟨p, eq, (not_congr (target i p)).mpr (eq.symm ▸ bad)⟩

theorem internalWeight_eq_targetRow (x : V) :
    family.internalLeafWeight x = ((family.targetRow x true).map family.weight).sum := by
  let row := family.targetRow x true
  have nodup : row.Nodup := (family.host.items_nodup.filter _).filter _
  rw [← List.sum_toFinset _ nodup]
  unfold internalLeafWeight
  congr 1
  ext i
  rw [Finset.mem_filter, List.mem_toFinset]
  simp only [Finset.mem_univ, true_and]
  unfold row targetRow
  rw [List.mem_filter]
  constructor
  · intro role
    have cover : i ∈ family.host.incident (family.targetSlot x) := by
      apply (family.public_incident_iff (.target x) i).mpr
      apply (target_mem_publicSlots _ _).mpr
      obtain ⟨j, leaf, active⟩ := of_decide_eq_true role
      cases h : (family.operations i).next j with
      | none => simp [h] at active
      | some q => exact ⟨j, leaf, (family.operations i).internal_target h⟩
    exact ⟨cover, by simp [role]⟩
  · intro included
    simpa using included.2

def internalPositionWeight (v x : V) : Rat :=
  ∑ i ∈ Finset.univ.filter (fun i => (family.operations i).center = v ∧ family.targetRole i x = true),
    family.weight i

theorem sum_internalPosition_at_leaf [Fintype V] (x : V) :
    (∑ v : V, family.internalPositionWeight v x) = family.internalLeafWeight x := by
  unfold internalPositionWeight internalLeafWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let op := family.operations i
  by_cases role : family.targetRole i x = true
  · simp only [role, and_true, if_true]
    rw [Finset.sum_eq_single op.center]
    · simp [op]
    · intro v _ hv
      have ne : (family.operations i).center ≠ v := Ne.symm hv
      simp [ne]
    · simp
  · simp [role]

theorem sum_internalPosition_at_center [Fintype V] (v : V) :
    (∑ x : V, family.internalPositionWeight v x) = family.arcCenterWeight v := by
  unfold internalPositionWeight arcCenterWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let op := family.operations i
  by_cases atCenter : op.center = v
  · change (∑ x, if op.center=v ∧ family.targetRole i x=true then family.weight i else 0) =
      if op.center=v then family.weight i*(arcCount op : Rat) else 0
    simp only [atCenter, true_and, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    let A : Finset (Fin op.size) := Finset.univ.filter (fun p => (op.next p).isSome = true)
    have eq : (Finset.univ.filter (fun x => family.targetRole i x = true)) = A.image op.leaf := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A]
      exact ⟨fun role => by
        obtain ⟨p, hp, next⟩ := of_decide_eq_true role
        exact ⟨p, next, hp⟩, fun ⟨p, next, hp⟩ => decide_eq_true ⟨p,hp,next⟩⟩
    rw [eq, Finset.card_image_of_injective A (fun _ _ h => op.leaf_injective h)]
    exact mul_comm _ _
  · have falseCenter : ¬ (family.operations i).center=v := atCenter
    simp [falseCenter]

end
end WeakTotalColoring.WeightedStars

import WeakTotalColoringMathlib.WeightedStarMeans

namespace WeakTotalColoring.WeightedStars

universe u v

noncomputable section
open scoped Classical
open StarTrialLayout StarCandidateSlots CandidateGeometry StarRoleTrials MainOperationExperiment

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
    {n r : ℕ} (family : WeightedStars old missing n)

def centers (i : Fin n) : V := (family.operations i).center

def leafSets (i : Fin n) : Finset V := leaves (family.operations i)

def touchedItems (x : V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x ∈ touched family.centers family.leafSets i)

def permissionItems (k : Fin (size G.vertices.length)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => k ∈ PermissionMask.reads (mainMask G.vertexIndex (family.operations i)))

theorem leaf_adj_both {i : Fin n} {x : V} (h : x ∈ family.leafSets i) :
    family.centers i ∈ neighbors G x ∧ x ∈ neighbors G (family.centers i) := by
  obtain ⟨j, hj⟩ := (mem_leaves (family.operations i) x).mp h
  rw [← hj]
  exact ⟨(mem_neighbors G _ _).mpr (G.adj_symm ((family.operations i).leaf_adj j)),
    (mem_neighbors G _ _).mpr ((family.operations i).leaf_adj j)⟩

theorem touchedItems_card_le (D : ℕ) (hDegree : ∀ x, G.degree x ≤ D) (x : V) :
    (family.touchedItems x).card ≤ 2 * positionCap * D := by
  apply touched_count_le family.centers family.leafSets (neighbors G) positionCap D
  · intro i
    let j : Fin (family.operations i).size := ⟨0, family.nonempty i⟩
    exact ⟨(family.operations i).leaf j, (mem_leaves _ _).mpr ⟨j, rfl⟩⟩
  · intro i y hy
    exact family.leaf_adj_both hy
  · exact family.position_le
  · rw [neighbors_card]
    exact hDegree x

theorem touched_pair_le (D₂ : ℕ) (hCodegree : ∀ v w, v ≠ w → G.codegree v w ≤ D₂)
    (x y : V) (hxy : x ≠ y) : (family.touchedItems x ∩ family.touchedItems y).card ≤ positionCap * (D₂ + 2) := by
  have hEq : family.touchedItems x ∩ family.touchedItems y =
      Finset.univ.filter (fun i => x ∈ touched family.centers family.leafSets i ∧
        y ∈ touched family.centers family.leafSets i) := by
    ext i
    simp [touchedItems]
  rw [hEq]
  apply touched_pair_count_le family.centers family.leafSets (neighbors G) positionCap D₂
     (fun _ _ h => (family.leaf_adj_both h).1) family.position_le x y hxy
  rw [common_neighbors_card]
  exact hCodegree x y hxy

theorem public_incident_subset_touched (s : OperationSlot V) :
    (family.host.incident (Sum.inl s)).toFinset ⊆ family.touchedItems (publicVertex s) := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, public_vertex_mem_touched _ ((family.public_incident_iff s i).mp
    (List.mem_toFinset.mp hi))⟩

theorem public_row_le (D : ℕ) (hDegree : ∀ x, G.degree x ≤ D) (s : OperationSlot V) :
    family.host.degree (Sum.inl s) ≤ 2 * positionCap * D := by
  unfold MultiHypergraph.degree
  have nodup : (family.host.incident (Sum.inl s)).Nodup := family.host.items_nodup.filter _
  rw [← List.toFinset_card_of_nodup nodup]
  exact (Finset.card_le_card (family.public_incident_subset_touched s)).trans
    (family.touchedItems_card_le D hDegree (publicVertex s))

theorem permission_role_subset_touched (x : V) :
    family.permissionItems (roleSite (G := G) x) ⊆ family.touchedItems x := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert.mpr
    (mainMask_role_support G.vertexIndex (family.operations i) x (Finset.mem_filter.mp hi).2)⟩

theorem permission_mark_subset_touched (x : V) :
    family.permissionItems (markSite (G := G) x) ⊆ family.touchedItems x := by
  intro i hi
  have h := mainMask_mark_support G.vertexIndex (family.operations i) x (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert.mpr (h.imp id (fun ⟨j, hj, _⟩ =>
    (mem_leaves _ _).mpr ⟨j, hj⟩))⟩

theorem permission_edge_le (e : Fin (G.vertices.length * G.vertices.length)) :
    (family.permissionItems (edge G.vertices.length e)).card ≤ 2 * positionCap := by
  by_cases hUse : ∃ x y : V, edgePair (G.vertexIndex x) (G.vertexIndex y) = e
  · obtain ⟨x, y, hEdge⟩ := hUse
    refine (Finset.card_le_card (t := atPosition family.centers family.leafSets x y ∪
      atPosition family.centers family.leafSets y x) ?_).trans (oriented_edge_use_le _ _ _ family.position_le x y)
    intro i hi
    obtain ⟨j, hj⟩ := mainMask_edge_support G.vertexIndex (family.operations i) e (Finset.mem_filter.mp hi).2
    rcases edgePair_eq_of_same (hj.trans hEdge.symm) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.vertexIndex.injective h.1,
        (mem_leaves _ _).mpr ⟨j, G.vertexIndex.injective h.2⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.vertexIndex.injective h.1,
        (mem_leaves _ _).mpr ⟨j, G.vertexIndex.injective h.2⟩⟩)
  · have hEmpty : family.permissionItems (edge G.vertices.length e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j, hj⟩ := mainMask_edge_support G.vertexIndex (family.operations i) e (Finset.mem_filter.mp hi).2
      exact hUse ⟨(family.operations i).center, (family.operations i).leaf j, hj⟩
    simp [hEmpty]

theorem permissionItems_le (D : ℕ) (hD : 1 ≤ D) (hDegree : ∀ x, G.degree x ≤ D)
    (k : Fin (size G.vertices.length)) : (family.permissionItems k).card ≤ 2 * positionCap * D := by
  let m := G.vertices.length
  refine Fin.addCases (fun c => ?_) (fun e => Fin.addCases (fun c => ?_) (fun j => ?_) e) k
  · change (family.permissionItems (role m c)).card ≤ _
    rw [← G.vertexIndex.apply_symm_apply c]
    exact (Finset.card_le_card (family.permission_role_subset_touched _)).trans (family.touchedItems_card_le D hDegree _)
  · change (family.permissionItems (mark m c)).card ≤ _
    rw [← G.vertexIndex.apply_symm_apply c]
    exact (Finset.card_le_card (family.permission_mark_subset_touched _)).trans (family.touchedItems_card_le D hDegree _)
  · exact (family.permission_edge_le _).trans (Nat.le_mul_of_pos_right _ hD)

/-- The role at the tested vertex is a parameter. The mark there is
either a shared-slot parameter or unused by every incident target operation. -/
theorem public_permission_overlap_le (D₂ : ℕ) (hCodegree : ∀ v w, v ≠ w → G.codegree v w ≤ D₂)
    (s : OperationSlot V) (k : Fin (size G.vertices.length))
    (outside : k ∉ family.slotParameters (Sum.inl s)) :
    (((family.host.incident (Sum.inl s)).toFinset).filter (fun i =>
      k ∈ PermissionMask.reads (mainMask G.vertexIndex (family.operations i)))).card ≤ positionCap * (D₂ + 2) := by
  let m := G.vertices.length
  let row := (family.host.incident (Sum.inl s)).toFinset
  let x := publicVertex s
  have hIntersect (k : Fin (size m)) (y : V) (hne : x ≠ y)
      (sub : family.permissionItems k ⊆ family.touchedItems y) :
      (row.filter (fun i => k ∈ PermissionMask.reads (mainMask G.vertexIndex (family.operations i)))).card ≤
        positionCap * (D₂ + 2) := by
    apply (Finset.card_le_card (t := family.touchedItems x ∩ family.touchedItems y) ?_).trans
      (family.touched_pair_le D₂ hCodegree x y hne)
    intro i hi
    obtain ⟨hRow, hRead⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_inter.mpr ⟨family.public_incident_subset_touched s hRow,
      sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRead⟩)⟩
  have hRoleParam : roleSite (G := G) x ∈ family.slotParameters (Sum.inl s) := by
    cases s <;> simp [slotParameters, x, publicVertex]
  revert outside
  refine Fin.addCases (fun c => ?_) (fun e => Fin.addCases (fun c => ?_) (fun j => ?_) e) k
  · change role m c ∉ family.slotParameters (Sum.inl s) → _
    rw [← G.vertexIndex.apply_symm_apply c]
    intro hOutside
    have hne : x ≠ G.vertexIndex.symm c := by
      intro he
      exact hOutside (he ▸ hRoleParam)
    exact hIntersect _ _ hne (family.permission_role_subset_touched _)
  · change mark m c ∉ family.slotParameters (Sum.inl s) → _
    rw [← G.vertexIndex.apply_symm_apply c]
    intro hOutside
    by_cases he : x = G.vertexIndex.symm c
    · have hMissing : markSite (G := G) x ∉ family.slotParameters (Sum.inl s) := by
        rw [he]
        exact hOutside
      have hEmpty : row.filter (fun i => markSite (G := G) x ∈
          PermissionMask.reads (mainMask G.vertexIndex (family.operations i))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hRow, hRead⟩ := Finset.mem_filter.mp hi
        cases s with
        | shared z => exact hMissing (by simp [slotParameters, x, publicVertex])
        | target z =>
          exact mainMask_does_not_read_target_mark G.vertexIndex (family.operations i) z
            ((family.public_incident_iff _ _).mp (List.mem_toFinset.mp hRow)) hRead
      change (row.filter (fun i => markSite (G := G) (G.vertexIndex.symm c) ∈
        PermissionMask.reads (mainMask G.vertexIndex (family.operations i)))).card ≤ _
      rw [← he, hEmpty]
      simp
    · exact hIntersect _ _ he (family.permission_mark_subset_touched _)
  · intro _
    change (row.filter (fun i => edge m j ∈ PermissionMask.reads (mainMask G.vertexIndex (family.operations i)))).card ≤ _
    apply (Finset.card_le_card (t := family.permissionItems (edge m j)) ?_).trans
      ((family.permission_edge_le j).trans ?_)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)

theorem parameterSites {s : family.Slots} {k : Fin (size G.vertices.length)}
    (hk : k ∈ family.slotParameters s) :
    ∃ x, (s = family.targetSlot x ∨ s = family.sharedSlot x) ∧
      (k = roleSite (G := G) x ∨ k = markSite (G := G) x) := by
  cases s with
  | inr p => simp [slotParameters] at hk
  | inl p =>
    cases p with
    | target x =>
      exact ⟨x, Or.inl rfl, Or.inl (by simpa only [slotParameters, Finset.mem_singleton] using hk)⟩
    | shared x =>
      exact ⟨x, Or.inr rfl, by simpa only [slotParameters, Finset.mem_insert, Finset.mem_singleton] using hk⟩

theorem parameterRow_count_le (trials : StarRoleTrials V) (theta : Rat) (hTheta : 0 ≤ theta)
    (hProposal : ∀ i, theta * family.weight i ≤ 1) (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    (j : Fin (size G.vertices.length + (n + n))) :
    let data := family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent
    (data.tests.rows.filter (fun row => j ∈ data.tests.parameters row)).card ≤ 2 := by
  let m := G.vertices.length
  let data := family.candidateData (trials.ambient G) theta hTheta hProposal reserves absent
  let rows := data.tests.rows.filter (fun row => j ∈ data.tests.parameters row)
  let a := ambientIndex (size m) n
  have hIndex : Function.Injective a := by
    intro x y h
    have hValue := congrArg (fun w : Fin (size m + (n + n)) => w.val) h
    exact Fin.ext hValue
  have hRow (row : family.Slots ⊕ Fin r) (hr : row ∈ rows) :
      ∃ x, (row = Sum.inl (family.targetSlot x) ∨ row = Sum.inl (family.sharedSlot x)) ∧
        (j = a (roleSite (G := G) x) ∨ j = a (markSite (G := G) x)) := by
    have h := (Finset.mem_filter.mp hr).2
    cases row with
    | inr t =>
      change j ∈ (∅ : Finset (Fin (size m + (n + n)))) at h
      exact (Finset.notMem_empty j h).elim
    | inl s =>
      change j ∈ (family.slotParameters s).image a at h
      obtain ⟨k, hk, hSite⟩ := Finset.mem_image.mp h
      obtain ⟨x, hs, hCoord⟩ := family.parameterSites hk
      refine ⟨x, hs.imp (congrArg Sum.inl) (congrArg Sum.inl), ?_⟩
      exact hCoord.imp (fun eq => hSite.symm.trans (congrArg a eq)) (fun eq => hSite.symm.trans (congrArg a eq))
  change rows.card ≤ 2
  by_cases hempty : rows = ∅
  · simp [hempty]
  · obtain ⟨row, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨x, _, hx⟩ := hRow row hr
    let s : Finset (family.Slots ⊕ Fin r) := {Sum.inl (family.targetSlot x), Sum.inl (family.sharedSlot x)}
    have hSub : rows ⊆ s := by
      intro row' hr'
      obtain ⟨y, hy, hy'⟩ := hRow row' hr'
      have he : x = y := by
        rcases hx with hx | hx <;> rcases hy' with hy' | hy'
        · exact G.vertexIndex.injective (role_injective m (hIndex (hx.symm.trans hy')))
        · exact (role_ne_mark _ _ (hIndex (hx.symm.trans hy'))).elim
        · exact (role_ne_mark _ _ (hIndex (hy'.symm.trans hx))).elim
        · exact G.vertexIndex.injective (mark_injective m (hIndex (hx.symm.trans hy')))
      subst y
      exact Finset.mem_insert.mpr (hy.imp id Finset.mem_singleton.mpr)
    have hBound : s.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_le_card hSub).trans hBound

end
end WeakTotalColoring.WeightedStars

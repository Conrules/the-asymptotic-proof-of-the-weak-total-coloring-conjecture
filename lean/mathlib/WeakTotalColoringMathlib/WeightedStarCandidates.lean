import WeakTotalColoringMathlib.StarReserveMasks

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical BigOperators
open StarTrialLayout StarCandidateSlots CandidateGeometry MainOperationExperiment

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}

theorem MainOperationExperiment.mem_labelRow_iff {n : ℕ} {Label : Type u} {Ambient : Type v}
    (E : MainOperationExperiment n Label Ambient) (label : Label) (i : Fin n) :
    i ∈ E.labelRow label ↔ label ∈ E.labels i := by
  classical
  simp [labelRow]

namespace StarOperation

def labelAt (op : StarOperation old missing) (i : Fin op.size) : V × C :=
  (op.leaf i, old.color op.center (op.leaf i) (op.leaf_adj i))

def targetLabels (op : StarOperation old missing) : List (V × C) :=
  ((List.finRange op.size).filter fun i => decide (op.isTarget i)).map op.labelAt

theorem mem_targetLabels (op : StarOperation old missing) (b : V × C) :
    b ∈ op.targetLabels ↔ ∃ i, op.isTarget i ∧ op.labelAt i = b := by
  simp [targetLabels, List.mem_map, and_comm]

theorem targetLabels_length_le (op : StarOperation old missing) : op.targetLabels.length ≤ op.size := by
  rw [targetLabels, List.length_map]
  simpa only [List.length_finRange] using List.length_filter_le (fun i => decide (op.isTarget i)) (List.finRange op.size)

/-- A color label at a leaf determines the center of its operation. -/
theorem center_eq_of_labelAt {P Q : StarOperation old missing} {i : Fin P.size} {j : Fin Q.size}
    (eq : P.labelAt i = Q.labelAt j) : P.center = Q.center := by
  have hLeaf := congrArg Prod.fst eq
  have hColor := congrArg Prod.snd eq
  change P.leaf i = Q.leaf j at hLeaf
  change old.color P.center (P.leaf i) (P.leaf_adj i) = old.color Q.center (Q.leaf j) (Q.leaf_adj j) at hColor
  by_contra he
  obtain ⟨x, hxi, hxj⟩ : ∃ x : V, P.leaf i = x ∧ Q.leaf j = x := ⟨P.leaf i, rfl, hLeaf.symm⟩
  have ha : G.Adj x P.center := hxi ▸ G.adj_symm (P.leaf_adj i)
  have hb : G.Adj x Q.center := hxj ▸ G.adj_symm (Q.leaf_adj j)
  apply old.proper x P.center Q.center ha hb he
  calc
    _ = old.color P.center (P.leaf i) (P.leaf_adj i) := by
      subst x
      exact old.symm _ _ _
    _ = old.color Q.center (Q.leaf j) (Q.leaf_adj j) := hColor
    _ = old.color x Q.center hb := by
      have hReverse {a b v : V} (hab : a = b) (hva : G.Adj v a) (hbv : G.Adj b v) :
          old.color v a hva = old.color b v hbv := by
        subst b
        exact (old.symm _ _ _).symm
      exact hReverse hxj (Q.leaf_adj j) hb

end StarOperation

/-- The finite weighted family entering §11. The path and size premises are
the properties of the star shapes; the weights are those of the fractional construction. -/
structure WeightedStars (old : EdgeColoring G C) (missing : V → C) (n : ℕ) where
  operations : Fin n → StarOperation old missing
  nonempty : ∀ i, 0 < (operations i).size
  size_le : ∀ i, (operations i).size ≤ 2000
  oneTerminal : ∀ i j k, (operations i).next j = none → (operations i).next k = none → j = k
  weight : Fin n → Rat
  weight_nonneg : ∀ i, 0 ≤ weight i
  position_le : ∀ v x,
    (atPosition (fun i => (operations i).center) (fun i => leaves (operations i)) v x).card ≤ positionCap

namespace WeightedStars

variable {n r : ℕ} (family : WeightedStars old missing n)

abbrev Slots := Slot family.operations 2001

theorem public_fits (i : Fin n) : (publicSlots (family.operations i)).card ≤ 2001 := by
  have h := family.size_le i
  rw [publicSlots_card]
  split <;> omega

def host : MultiHypergraph family.Slots (Fin n) :=
  StarCandidateSlots.host family.operations 2001 (by decide) family.public_fits

theorem hostUniform : family.host.IsUniform 2001 :=
  host_uniform family.operations 2001 (by decide) family.public_fits

theorem hostCodegree (D₂ : ℕ) (hCodegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂) (s t : family.Slots)
    (distinct : s ≠ t) : family.host.codegree s t ≤ max 1 (positionCap * (D₂ + 2)) :=
  host_codegree_le family.operations 2001 (by decide) family.public_fits positionCap D₂ family.position_le
    hCodegree s t distinct

def targetSlots : Finset family.Slots := G.vertices.toFinset.image (fun x => Sum.inl (.target x))

def sharedSlots : Finset family.Slots := G.vertices.toFinset.image (fun x => Sum.inl (.shared x))

def slotParameters : family.Slots → Finset (Fin (size G.vertices.length))
  | .inl (.target x) => {role G.vertices.length (G.vertexIndex x)}
  | .inl (.shared x) => {role G.vertices.length (G.vertexIndex x), mark G.vertices.length (G.vertexIndex x)}
  | .inr _ => ∅

def experiment (ambient : Fin (size G.vertices.length) → FiniteProbability Bool)
    (theta : Rat) (theta_nonneg : 0 ≤ theta) (proposal_le_one : ∀ i, theta * family.weight i ≤ 1) :
    MainOperationExperiment n (V × C) (Bits G.vertices.length) where
  labels i := (family.operations i).targetLabels
  weight := family.weight
  weight_nonneg := family.weight_nonneg
  theta := theta
  theta_nonneg := theta_nonneg
  proposal_le_one := proposal_le_one
  ambient := FiniteProbability.independentTrials ambient
  permitted i := PermissionMask.event (mainMask G.vertexIndex (family.operations i))

variable (ambient : Fin (size G.vertices.length) → FiniteProbability Bool)
    (theta : Rat) (theta_nonneg : 0 ≤ theta) (proposal_le_one : ∀ i, theta * family.weight i ≤ 1)

theorem labelRow_subset_position (label : V × C) (j : Fin n)
    (present : label ∈ (family.operations j).targetLabels) :
    ((family.experiment ambient theta theta_nonneg proposal_le_one).labelRow label).toFinset ⊆
      atPosition (fun i => (family.operations i).center) (fun i => leaves (family.operations i))
        (family.operations j).center label.1 := by
  obtain ⟨l, _, hl⟩ := ((family.operations j).mem_targetLabels label).mp present
  intro i hi
  have hLabel : label ∈ (family.operations i).targetLabels :=
    ((family.experiment ambient theta theta_nonneg proposal_le_one).mem_labelRow_iff label i).mp
      (List.mem_toFinset.mp hi)
  obtain ⟨k, _, hk⟩ := ((family.operations i).mem_targetLabels label).mp hLabel
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, StarOperation.center_eq_of_labelAt (hk.trans hl.symm),
    (mem_leaves _ _).mpr ⟨k, congrArg Prod.fst hk⟩⟩

theorem labelRow_le (label : V × C) :
    ((family.experiment ambient theta theta_nonneg proposal_le_one).labelRow label).length ≤ positionCap := by
  let E := family.experiment ambient theta theta_nonneg proposal_le_one
  let row := E.labelRow label
  by_cases h : row = []
  · change row.length ≤ _
    simp [h]
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil row h
    have hLabel₀ : label ∈ (family.operations j).targetLabels := by
      simpa [row, E, labelRow, experiment] using hj
    have hSub := family.labelRow_subset_position ambient theta theta_nonneg proposal_le_one label j hLabel₀
    have nodup : row.Nodup := (List.nodup_finRange n).filter _
    change row.length ≤ _
    rw [← List.toFinset_card_of_nodup nodup]
    exact (Finset.card_le_card hSub).trans (family.position_le _ _)

def positionWeight (v x : V) : Rat :=
  ∑ i ∈ atPosition (fun i => (family.operations i).center) (fun i => leaves (family.operations i)) v x,
    family.weight i

theorem weight_le_positionWeight (i : Fin n) (j : Fin (family.operations i).size) :
    family.weight i ≤ family.positionWeight (family.operations i).center ((family.operations i).leaf j) := by
  unfold positionWeight
  apply Finset.single_le_sum (f := family.weight) (fun k _ => family.weight_nonneg k)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (mem_leaves _ _).mpr ⟨j, rfl⟩⟩

theorem weight_le_of_positionWeight_le (cap : Rat) (hCap : ∀ v x, family.positionWeight v x ≤ cap) (i : Fin n) :
    family.weight i ≤ cap :=
  (family.weight_le_positionWeight i ⟨0, family.nonempty i⟩).trans (hCap _ _)

theorem labelWeight_le_of_positionWeight_le (cap : Rat) (hCap₀ : 0 ≤ cap)
    (hCap : ∀ v x, family.positionWeight v x ≤ cap) (label : V × C) :
    (family.experiment ambient theta theta_nonneg proposal_le_one).labelWeight label ≤ cap := by
  let E := family.experiment ambient theta theta_nonneg proposal_le_one
  let row := E.labelRow label
  change (row.map family.weight).sum ≤ _
  by_cases h : row = []
  · simpa only [h, List.map_nil, List.sum_nil] using hCap₀
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil row h
    have hLabel : label ∈ (family.operations j).targetLabels := by
      simpa [row, E, labelRow, experiment] using hj
    have hSub := family.labelRow_subset_position ambient theta theta_nonneg proposal_le_one label j hLabel
    have nodup : row.Nodup := (List.nodup_finRange n).filter _
    have hSum : (row.map family.weight).sum = ∑ i ∈ row.toFinset, family.weight i := by
      exact (List.sum_toFinset _ nodup).symm
    rw [hSum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => family.weight_nonneg i)).trans (hCap _ _)

theorem competitors_le (i : Fin n) :
    ((family.experiment ambient theta theta_nonneg proposal_le_one).competitors i).length ≤ 2000 * positionCap :=
  (family.experiment ambient theta theta_nonneg proposal_le_one).competitors_length_le_of_label_caps
    i 2000 positionCap (((family.operations i).targetLabels_length_le).trans (family.size_le i))
    (fun label _ => family.labelRow_le ambient theta theta_nonneg proposal_le_one label)

def candidateData (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) :
    CandidateHostData (family.experiment ambient theta theta_nonneg proposal_le_one) family.Slots
      (Fin r) reserves.options.Choice where
  host := family.host
  testedSlots := family.targetSlots ∪ family.sharedSlots
  slotParameters := family.slotParameters
  reserveTargets := Finset.univ
  reserves := Finset.univ
  targetOf o := o.1
  permission i := mainMask G.vertexIndex (family.operations i)
  permission_eq _ := rfl
  legality o := reserves.legalityMask G.vertexIndex o absent

theorem mainRead_le (i : Fin n) :
    PermissionMask.testsUsed (mainMask G.vertexIndex (family.operations i)) ≤ 2 * 2000 + 3 := by
  have h := mainMask_testsUsed_le G.vertexIndex (family.operations i) (family.oneTerminal i)
  have hs := family.size_le i
  omega

theorem different_from_public_is_private (s : family.Slots)
    (ht : s ∉ family.targetSlots) (hs : s ∉ family.sharedSlots) : family.host.degree s ≤ 1 := by
  cases s with
  | inr p => exact host_private_degree_le_one family.operations 2001 _ family.public_fits p
  | inl p =>
    cases p with
    | target x => exact (ht (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (G.mem_vertices x), rfl⟩)).elim
    | shared x => exact (hs (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (G.mem_vertices x), rfl⟩)).elim

end WeightedStars
end
end WeakTotalColoring

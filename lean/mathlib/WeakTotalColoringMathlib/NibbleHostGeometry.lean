import WeakTotalColoring.FillLowSlots
import WeakTotalColoring.IndexHypergraph
import WeakTotalColoringMathlib.NibbleSeededStability

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical
open Nibble

universe u v

variable {S : Type u} {I : Type v}

variable (H : MultiHypergraph S I)

/-- Enumerate the actual item identities of the host without
collapsing parallel hyperedges. -/
abbrev indexedItem (i : Fin H.items.length) : I := H.itemAtIndex i

theorem indexedItem_injective : Function.Injective (indexedItem H) :=
  fun _ _ eq => H.itemAtIndex_injective eq

theorem indexedItem_surjective : Function.Surjective (indexedItem H) :=
  fun i => List.get_of_mem (H.mem_items i)

/-- Reindex the host by positions in its exhaustive item list. -/
abbrev indexedHost : MultiHypergraph S (Fin H.items.length) := H.indexed

def indexedIncident (i : Fin H.items.length) (z : S) : Prop := H.contains (indexedItem H i) z = true

def indexedItemSlots (i : Fin H.items.length) : Finset S :=
  (H.slots.filter (H.contains (indexedItem H i))).toFinset

theorem mem_indexedItemSlots (i : Fin H.items.length) (z : S) :
    z ∈ indexedItemSlots H i ↔ indexedIncident H i z := by
  simp [indexedItemSlots, indexedIncident, H.mem_slots]

theorem indexedItemSlots_card {k : Nat} (uniform : H.IsUniform k) (i : Fin H.items.length) :
    (indexedItemSlots H i).card = k := by
  unfold indexedItemSlots
  rw [List.toFinset_card_of_nodup (H.slots_nodup.filter _)]
  exact uniform (indexedItem H i)

theorem indexedHost_uniform {k : Nat} (uniform : H.IsUniform k) : (indexedHost H).IsUniform k :=
  H.indexed_isUniform uniform

variable (C : ItemConflicts I)

abbrev indexedConflicts : ItemConflicts (Fin H.items.length) := H.indexedConflicts C

/-- The item relations on the index type used by the seed arrays. -/
def indexedRelations : Relations (Fin H.items.length) :=
  (indexedHost H).nibbleRelations (indexedConflicts H C)

theorem indexed_filter_length (test : I → Bool) :
    ((Finset.univ.filter (fun i : Fin H.items.length => test (indexedItem H i) = true)).card) =
      (H.items.filter test).length := by
  let indices := Finset.univ.filter (fun i : Fin H.items.length => test (indexedItem H i) = true)
  have image : indices.image (indexedItem H) = (H.items.filter test).toFinset := by
    ext i
    rw [Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨H.mem_items _, (Finset.mem_filter.mp hj).2⟩
    · intro hi
      obtain ⟨j, rfl⟩ := indexedItem_surjective H i
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
  change indices.card = _
  rw [← List.toFinset_card_of_nodup (H.items_nodup.filter _), ← image,
    Finset.card_image_of_injective _ (indexedItem_injective H)]

theorem indexedHost_degree_eq (z : S) : (indexedHost H).degree z = H.degree z := H.indexed_degree z

/-- A matching on the indexed host denotes the same chosen items and
covers the same slots after the index map. -/
theorem transfer_indexed_matching (chosen : List (Fin H.items.length))
    (matching : (indexedHost H).IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => (indexedConflicts H C).adjacent i j = false)) :
    H.IsMatching (chosen.map (indexedItem H)) ∧
      (chosen.map (indexedItem H)).Pairwise (fun i j => C.adjacent i j = false) ∧
      ∀ z, (indexedHost H).Covers chosen z ↔ H.Covers (chosen.map (indexedItem H)) z := by
  obtain ⟨matched, noConflict, covered⟩ := H.indexed_matching_projects C chosen matching compatible
  exact ⟨matched, noConflict, fun z => (covered z).symm⟩

/-- An ordinary common-neighbor uniqueness formulation of the absence
of a quadrilateral in an irreflexive symmetric conflict graph. -/
theorem common_neighbor_unique_of_noFourCycle
    (noFour : ∀ cycle : Fin 4 → I, Function.Injective cycle →
      (∀ j : Fin 4, C.adjacent (cycle j) (cycle ⟨(j.val+1)%4, by omega⟩) = true) → False)
    {a b x y : I} (ab : a ≠ b)
    (ax : C.adjacent a x = true) (xb : C.adjacent x b = true)
    (ay : C.adjacent a y = true) (yb : C.adjacent y b = true) : x = y := by
  by_contra xy
  have edge_ne {r s : I} (h : C.adjacent r s = true) : r ≠ s := by
    rintro rfl
    rw [C.irreflexive] at h
    contradiction
  have axne := edge_ne ax
  have xbne := edge_ne xb
  have ayne := edge_ne ay
  have ybne := edge_ne yb
  let cycle : Fin 4 → I := ![a,x,b,y]
  have finFour (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    exact h.imp Fin.ext (fun h => h.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext))
  have distinct : Function.Injective cycle := by
    intro i j eq
    rcases finFour i with rfl|rfl|rfl|rfl <;> rcases finFour j with rfl|rfl|rfl|rfl
    all_goals first
      | rfl
      | exact (ab eq).elim
      | exact (ab eq.symm).elim
      | exact (xy eq).elim
      | exact (xy eq.symm).elim
      | exact (axne eq).elim
      | exact (axne eq.symm).elim
      | exact (xbne eq).elim
      | exact (xbne eq.symm).elim
      | exact (ayne eq).elim
      | exact (ayne eq.symm).elim
      | exact (ybne eq).elim
      | exact (ybne eq.symm).elim
  apply noFour cycle distinct
  intro j
  rcases finFour j with rfl|rfl|rfl|rfl
  · exact ax
  · exact xb
  · exact (C.symmetric b y).trans yb
  · exact (C.symmetric y a).trans ay

variable {k ℓ : Nat}

private theorem mem_inter_classical {A : Type v} {a : A} {s t : Finset A} :
    a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Finset.mem_inter

/-- Static hypotheses of a filled host yield the round geometry for
every live subset. -/
theorem geometry_of_indexed_host (uniform : H.IsUniform k)
    (codegree : ∀ s t, s ≠ t → H.codegree s t ≤ 3)
    (mixed : ∀ i z, ((H.items.filter (C.adjacent i)).filter (fun j => H.contains j z)).length ≤ ℓ)
    (disjoint : ∀ i j, C.adjacent i j = true → ∀ z, H.contains i z = true → H.contains j z = false)
    (noFour : ∀ cycle : Fin 4 → I, Function.Injective cycle →
      (∀ j : Fin 4, C.adjacent (cycle j) (cycle ⟨(j.val+1)%4, by omega⟩) = true) → False)
    (state : State (indexedRelations H C)) :
    RoundHostGeometry state Finset.univ (indexedIncident H) (indexedItemSlots H) k ℓ := by
  refine ⟨fun _ => Finset.mem_univ _, mem_indexedItemSlots H, indexedItemSlots_card H uniform,
    fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j conflict z hit hitJ
    exact Bool.false_ne_true ((disjoint _ _ conflict _ hit).symm.trans hitJ)
  · intro i conflict
    exact Bool.false_ne_true ((C.irreflexive _).symm.trans conflict)
  · intro z s different
    let yes := fun i : I => H.contains i z && H.contains i s
    have filterCount := indexed_filter_length H yes
    have eqLength : (H.items.filter yes).length = H.codegree z s := by
      unfold MultiHypergraph.codegree MultiHypergraph.incident
      rw [List.filter_filter]
      simp only [yes, Bool.and_comm]
    apply le_trans (Finset.card_le_card (t := Finset.univ.filter (fun i => yes (indexedItem H i) = true)) ?_)
      ((filterCount.trans eqLength).le.trans (codegree z s different))
    intro i hi
    obtain ⟨atZ, atS⟩ := mem_inter_classical.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr
      ⟨(Finset.mem_filter.mp atZ).2.2, (Finset.mem_filter.mp atS).2.2⟩⟩
  · intro i z
    let yes := fun j : I => C.adjacent (indexedItem H i) j && H.contains j z
    have filterCount := indexed_filter_length H yes
    have eqLength : (H.items.filter yes).length =
        ((H.items.filter (C.adjacent (indexedItem H i))).filter (fun j => H.contains j z)).length := by
      rw [List.filter_filter]
      simp only [yes, Bool.and_comm]
    apply le_trans (Finset.card_le_card (t := Finset.univ.filter (fun j => yes (indexedItem H j) = true)) ?_)
      ((filterCount.trans eqLength).le.trans (mixed (indexedItem H i) z))
    intro j hj
    obtain ⟨inConflicts, atZ⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr
      ⟨(Finset.mem_filter.mp inConflicts).2.2, atZ⟩⟩
  · intro a b x y ab ax xb ay yb
    exact indexedItem_injective H (common_neighbor_unique_of_noFourCycle C noFour
      (fun eq => ab (indexedItem_injective H eq)) ax xb ay yb)

theorem initial_liveThrough_card (z : S) :
    (liveThrough (State.initial (R := indexedRelations H C) fun _ => True) Finset.univ
      (indexedIncident H) z).card = H.degree z := by
  have sets : liveThrough (State.initial (R := indexedRelations H C) fun _ => True) Finset.univ
      (indexedIncident H) z = Finset.univ.filter (fun i => H.contains (indexedItem H i) z = true) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, (Finset.mem_filter.mp hi).2⟩
  rw [sets]
  exact indexed_filter_length H (fun i => H.contains i z)

theorem initial_conflictRow_card (i : Fin H.items.length) :
    (conflictRow (State.initial (R := indexedRelations H C) fun _ => True) Finset.univ i).card =
      (H.items.filter (C.adjacent (indexedItem H i))).length := by
  have sets : conflictRow (State.initial (R := indexedRelations H C) fun _ => True) Finset.univ i =
      Finset.univ.filter (fun j => C.adjacent (indexedItem H i) (indexedItem H j) = true) := by
    ext j
    constructor
    · intro hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
    · intro hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, (Finset.mem_filter.mp hj).2⟩
  rw [sets]
  exact indexed_filter_length H (C.adjacent (indexedItem H i))

/-- The complete conflict list used to select the degree-dependent
trial from the rational seed. -/
def indexedConflictNeighbors (i : Fin H.items.length) : List (Fin H.items.length) :=
  (List.finRange H.items.length).filter (fun j => C.adjacent (indexedItem H i) (indexedItem H j))

theorem mem_indexedConflictNeighbors (i j : Fin H.items.length) :
    j ∈ indexedConflictNeighbors H C i ↔ (indexedRelations H C).conflicts i j := by
  simp [indexedConflictNeighbors, indexedRelations, MultiHypergraph.nibbleRelations,
    MultiHypergraph.indexedConflicts]

theorem indexedConflictNeighbors_nodup (i : Fin H.items.length) :
    (indexedConflictNeighbors H C i).Nodup := (List.nodup_finRange _).filter _

theorem indexedConflictNeighbors_length (i : Fin H.items.length) :
    (indexedConflictNeighbors H C i).length = (H.items.filter (C.adjacent (indexedItem H i))).length := by
  rw [← List.toFinset_card_of_nodup (indexedConflictNeighbors_nodup H C i)]
  have lists : (indexedConflictNeighbors H C i).toFinset =
      Finset.univ.filter (fun j => C.adjacent (indexedItem H i) (indexedItem H j) = true) := by
    ext j
    simp only [List.mem_toFinset, mem_indexedConflictNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [lists]
  exact indexed_filter_length H (C.adjacent (indexedItem H i))

/-- The static intersection-or-conflict list used for dependence
and for bounding the number of tests in a neighborhood. -/
def indexedNeighbors (i : Fin H.items.length) : List (Fin H.items.length) :=
  (List.finRange H.items.length).filter (fun j => decide ((indexedRelations H C).Neighbor i j))

theorem mem_indexedNeighbors (i j : Fin H.items.length) :
    j ∈ indexedNeighbors H C i ↔ (indexedRelations H C).Neighbor i j := by
  simp [indexedNeighbors]

theorem indexedNeighbors_nodup (i : Fin H.items.length) :
    (indexedNeighbors H C i).Nodup := (List.nodup_finRange _).filter _

theorem indexedNeighbors_length_le (uniform : H.IsUniform k) {slotCap conflictCap : Nat}
    (degree : ∀ z, H.degree z ≤ slotCap)
    (conflictDegree : ∀ i, (H.items.filter (C.adjacent i)).length ≤ conflictCap)
    (i : Fin H.items.length) : (indexedNeighbors H C i).length ≤ k*slotCap+conflictCap := by
  let F := (indexedConflictNeighbors H C i).toFinset
  let init := State.initial (R := indexedRelations H C) (fun _ => True)
  let atSlot := fun z => liveThrough init Finset.univ (indexedIncident H) z
  let A := (indexedItemSlots H i).biUnion atSlot
  rw [← List.toFinset_card_of_nodup (indexedNeighbors_nodup H C i)]
  have sub : (indexedNeighbors H C i).toFinset ⊆ A ∪ F := by
    intro j hj
    have near := (mem_indexedNeighbors H C i j).mp (List.mem_toFinset.mp hj)
    apply Finset.mem_union.mpr
    rcases near with ⟨z, hi, hj⟩ | conflict
    · exact .inl (Finset.mem_biUnion.mpr ⟨z, (mem_indexedItemSlots H i z).mpr hi,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, hj⟩⟩)
    · exact .inr (List.mem_toFinset.mpr ((mem_indexedConflictNeighbors H C i j).mpr conflict))
  have A_bound : A.card ≤ k*slotCap := by
    have each (z : S) (_ : z ∈ indexedItemSlots H i) : (atSlot z).card ≤ slotCap := by
      change (liveThrough init Finset.univ (indexedIncident H) z).card ≤ _
      rw [initial_liveThrough_card]
      exact degree z
    have h := Finset.card_biUnion_le_card_mul (indexedItemSlots H i) atSlot slotCap each
    rwa [indexedItemSlots_card H uniform i] at h
  have F_bound : F.card ≤ conflictCap := by
    unfold F
    rw [List.toFinset_card_of_nodup (indexedConflictNeighbors_nodup H C i), indexedConflictNeighbors_length]
    exact conflictDegree _
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add A_bound F_bound))

theorem indexed_anchor_exists (z : S) (degree : 0 < H.degree z) :
    ∃ i, z ∈ indexedItemSlots H i := by
  obtain ⟨item, hitem⟩ := List.length_filter_pos_iff.mp degree
  obtain ⟨i, rfl⟩ := indexedItem_surjective H item
  exact ⟨i, (mem_indexedItemSlots H i z).mpr hitem.2⟩

/-- The initial band hypotheses can be read straight from the filled
host's slot degrees and conflict counts. -/
theorem indexed_initialGood {h γ w : ℝ}
    (degree : ∀ z, h*(1-γ) ≤ (H.degree z : ℝ) ∧ (H.degree z : ℝ) ≤ h*(1+γ))
    (degreeC : ∀ i, ((H.items.filter (C.adjacent i)).length : ℝ) ≤ w*h)
    (test : DegreeTest H.items.length S) :
    test.Passes (indexedIncident H) h γ w (State.initial (R := indexedRelations H C) fun _ => True) := by
  cases test with
  | slot z =>
    right
    rw [initial_liveThrough_card]
    exact degree z
  | item i =>
    right
    rw [initial_conflictRow_card]
    exact degreeC _

open DegreeCompletion in
/-- Both completions and the conflict cleanup supply every structural
hypothesis for the indexed matching rounds. -/
theorem geometry_of_filled_host (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat) (uniform : H.IsUniform k)
    (disjoint : ∀ i j, d.conflict.adjacent i j = true → ∀ z,
      H.contains i z = true → H.contains j z = false)
    (state : State (indexedRelations (d.filledHost zero targetDegree threshold)
      (d.filledConflicts zero targetDegree threshold))) :
    RoundHostGeometry state Finset.univ (indexedIncident (d.filledHost zero targetDegree threshold))
      (indexedItemSlots (d.filledHost zero targetDegree threshold)) k d.mixedLimit := by
  apply geometry_of_indexed_host _ _ (d.filledHost_uniform zero targetDegree threshold uniform)
    (fun _ _ ne => d.filledHost_codegree_le zero targetDegree threshold ne)
    (d.filledHost_mixed_degree_le zero targetDegree threshold)
  · intro i j near z hit
    exact completed_conflicts_disjoint (zero := zero) d.retained
      (d.fillDeficit_le targetDegree threshold) d.retainedConflicts
      (fun {a b} hab s ha => disjoint a.val b.val hab s ha) near z hit
  · intro cycle distinct edges
    exact d.filledHost_no_short_conflict_cycle zero targetDegree threshold
      (by decide) (by decide) (by decide) cycle (fun {_ _} h => distinct h) edges

end
end WeakTotalColoring.Talagrand.NibbleConcentration

import WeakTotalColoringMathlib.ModerateStageOutput
import WeakTotalColoringMathlib.PairNarrowPinned

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] [Fintype B]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}
variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
variable (omitted : B → Finset (Fin (D+1))) (lightCap initialLoss : Nat)
variable {s : PairLayout.ComplementUnit pairs → Option (Fin (D+1))}

variable (valid : (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).Valid (beforePairs blocks pairs width apart narrow) s)
variable {t : (ModerateUnit narrow legal omitted lightCap initialLoss valid) → Option V} (selected : ((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).Valid (beforeModerate narrow legal omitted lightCap initialLoss valid) t)

include selected in
theorem moderateArc_geometry (b : B) (x z : V) (inside : x ∈ blocks b) (arc : ((SelectionPlan.chosen (ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old) (beforeModerate narrow legal omitted lightCap initialLoss valid) selected)).HasArc x z) :
    z ∈ blocks b ∧ x ∉ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b ∧ z ∉ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b ∧
      x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).usedEndpoints old t b ∧ z ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).usedEndpoints old t b := by
  obtain ⟨v,y,picked,partArc⟩ := (((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).chosen_arc (beforeModerate narrow legal omitted lightCap initialLoss valid) selected x z).mp arc
  have good := (selected.allowed v y picked).1
  obtain ⟨rfl,cell⟩ := ((moderateLayout narrow legal omitted lightCap initialLoss valid).part_arc good x z).mp partArc
  obtain ⟨row,free,h,atBlock,headFree,_,actual⟩ := good
  have owns : (moderateLayout narrow legal omitted lightCap initialLoss valid).owner v=b := by
    by_contra ne
    exact Finset.disjoint_left.mp (apart ne) ((moderateLayout narrow legal omitted lightCap initialLoss valid).rowsInside _ row) inside
  have same := old.headCell_unique_head actual cell
  subst h
  have atEnds := (moderateLayout narrow legal omitted lightCap initialLoss valid).subset_usedEndpoints (old := old) picked
  have eq := (moderateLayout narrow legal omitted lightCap initialLoss valid).endpoints_eq cell
  have first := atEnds (show x ∈ NarrowCells.endpoints old ((moderateLayout narrow legal omitted lightCap initialLoss valid).pickedCell v x) by rw [eq]; simp)
  have second := atEnds (show z ∈ NarrowCells.endpoints old ((moderateLayout narrow legal omitted lightCap initialLoss valid).pickedCell v x) by rw [eq]; simp)
  exact owns ▸ ⟨atBlock,free,headFree,first,second⟩

include selected in
theorem localModerate_disjointEnds (b : B) : DisjointEnds (localArcs (SelectionPlan.chosen (ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old) (beforeModerate narrow legal omitted lightCap initialLoss valid) selected) (blocks b)) := by
  intro e he f hf x atE atF
  have first := (mem_localArcs _ _ _ _).mp he |>.2.2
  have other := (mem_localArcs _ _ _ _).mp hf |>.2.2
  obtain ⟨u,y,picked,arc⟩ := (((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).chosen_arc (beforeModerate narrow legal omitted lightCap initialLoss valid) selected e.1 e.2).mp first
  obtain ⟨v,z,otherPick,otherArc⟩ := (((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).chosen_arc (beforeModerate narrow legal omitted lightCap initialLoss valid) selected f.1 f.2).mp other
  obtain ⟨row,cell⟩ := ((moderateLayout narrow legal omitted lightCap initialLoss valid).part_arc (selected.allowed u y picked).1 e.1 e.2).mp arc
  obtain ⟨otherRow,otherCell⟩ := ((moderateLayout narrow legal omitted lightCap initialLoss valid).part_arc (selected.allowed v z otherPick).1 f.1 f.2).mp otherArc
  subst y
  subst z
  by_cases same : u=v
  · subst v
    have exactRow := Option.some.inj (picked.symm.trans otherPick)
    have exactHead := arc_head_eq (SelectionPlan.chosen (ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old) (beforeModerate narrow legal omitted lightCap initialLoss valid) selected) first (exactRow.symm ▸ other)
    exact Prod.ext exactRow exactHead
  · have apart := (selected.pairwise same picked otherPick).2
    have inFirst : x ∈ NarrowCells.endpoints old ((moderateLayout narrow legal omitted lightCap initialLoss valid).pickedCell u e.1) := by
      rw [(moderateLayout narrow legal omitted lightCap initialLoss valid).endpoints_eq cell]
      simpa [DenseAssignments.IsEnd,eq_comm] using atE
    have inOther : x ∈ NarrowCells.endpoints old ((moderateLayout narrow legal omitted lightCap initialLoss valid).pickedCell v f.1) := by
      rw [(moderateLayout narrow legal omitted lightCap initialLoss valid).endpoints_eq otherCell]
      simpa [DenseAssignments.IsEnd,eq_comm] using atF
    exact False.elim (Finset.disjoint_left.mp apart inFirst inOther)

def preNeutralPinnedSites (b : B) : Finset V :=
  (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b ∪ (moderateLayout narrow legal omitted lightCap initialLoss valid).usedEndpoints old t b

include selected in
theorem exists_preNeutral_pins (b : B) :
    ∃ pins : V → Option Bool, (∀ x, (pins x).isSome = true ↔
      x ∈ preNeutralPinnedSites narrow legal omitted lightCap initialLoss valid (t := t) b) ∧
    ∀ x z, (beforeNeutral narrow legal omitted lightCap initialLoss valid selected).HasArc x z →
      x ∈ blocks b → z ∈ blocks b ∧ (sparse.HasArc x z ∨
        ∃ v w, pins x=some v ∧ pins z=some w ∧ v≠w) := by
  obtain ⟨bit₀,pairSources,pairHeads,narrowEdges⟩ :=
    exists_paired_narrow_bit narrow legal omitted lightCap initialLoss valid b
  let more := localArcs (SelectionPlan.chosen (ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old) (beforeModerate narrow legal omitted lightCap initialLoss valid) selected) (blocks b)
  have fresh (e : V×V) (listed : e ∈ more) (x : V) (endpoint : DenseAssignments.IsEnd e x) :
      x ∉ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b := by
    obtain ⟨inside,_,arc⟩ := (mem_localArcs _ _ _ _).mp listed
    have geometry := moderateArc_geometry narrow legal omitted lightCap initialLoss valid selected b e.1 e.2 inside arc
    exact endpoint.elim (fun eq => eq.symm ▸ geometry.2.1) (fun eq => eq.symm ▸ geometry.2.2.1)
  obtain ⟨bit,preserved,columnEdges⟩ := exists_column_cut_extension ((moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b) bit₀ more fresh
    (fun e h => arc_ne (SelectionPlan.chosen (ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old) (beforeModerate narrow legal omitted lightCap initialLoss valid) selected) ((mem_localArcs _ _ _ _).mp h).2.2)
    (localModerate_disjointEnds narrow legal omitted lightCap initialLoss valid selected b)
  let sites := preNeutralPinnedSites narrow legal omitted lightCap initialLoss valid (t := t) b
  let pins (x : V) := if x ∈ sites then some (bit x) else none
  have fixedPin (x : V) (h : x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b) : pins x = some (bit₀ x) := by
    rw [show pins x = some (bit x) from if_pos (Finset.mem_union_left _ h), preserved x h]
  have modPin (x : V) (h : x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).usedEndpoints old t b) : pins x = some (bit x) :=
    if_pos (Finset.mem_union_right _ h)
  refine ⟨pins,fun x => by by_cases h : x ∈ sites <;> simp [pins,h,sites],?_⟩
  intro x z arc inside
  change (((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).merge (beforeModerate narrow legal omitted lightCap initialLoss valid) selected).HasArc x z at arc
  rcases (((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).merge_arc (beforeModerate narrow legal omitted lightCap initialLoss valid) selected x z).mp arc with earlier | late
  · change ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge (beforePairs blocks pairs width apart narrow) valid).HasArc x z at earlier
    rcases ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge_arc (beforePairs blocks pairs width apart narrow) valid x z).mp earlier with early | pair
    · change (sparse.merge narrow.selection narrow.compatible_early).HasArc x z at early
      rcases (Selection.merge_hasArc narrow.compatible_early x z).mp early with original | arcNarrow
      · exact False.elim (narrow.early_outside x (sparse.head_colored original) b inside)
      · obtain ⟨j,row,head⟩ := (narrow.selection_head x z).mp arcNarrow
        have own : j.1=b := by
          by_contra ne
          exact Finset.disjoint_left.mp (apart ne)
            (row ▸ narrow.endpoints_in j (row_mem_endpoints old _)) inside
        have there := own ▸ narrow.endpoints_in j ((mem_endpoints old _ _).mpr (.inr head))
        have listed := (mem_localArcs _ _ _ _).mpr ⟨inside,there,arcNarrow⟩
        have ends := (localNarrow_endpoints narrow b (x,z) listed).2
        have xFixed : x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (ends x (.inl rfl)))
        have zFixed : z ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (ends z (.inr rfl)))
        exact ⟨there,.inr ⟨bit₀ x,bit₀ z,fixedPin x xFixed,fixedPin z zFixed,narrowEdges _ listed⟩⟩
    · have pairArc := ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).chosen_arc (beforePairs blocks pairs width apart narrow) valid x z).mpr pair
      obtain ⟨u,c,picked,source,cell⟩ :=
        ((pairLayout blocks pairs width apart narrow legal omitted).chosen_arc_iff (beforePairs blocks pairs width apart narrow) lightCap initialLoss valid x z).mp pairArc
      have allowed := (valid.allowed u c picked).1
      have own : (pairLayout blocks pairs width apart narrow legal omitted).owner u=b := by
        by_contra ne
        exact Finset.disjoint_left.mp (apart ne) ((pairLayout blocks pairs width apart narrow legal omitted).sources_inside u source) inside
      have there := own ▸ (pairLayout blocks pairs width apart narrow legal omitted).part_head_inside old (beforePairs blocks pairs width apart narrow) lightCap initialLoss allowed
        (((pairLayout blocks pairs width apart narrow legal omitted).part_arc old (beforePairs blocks pairs width apart narrow) lightCap initialLoss allowed x z).mpr ⟨source,cell⟩)
      have head := (pairLayout blocks pairs width apart narrow legal omitted).chosen_head_mem_usedHeads (beforePairs blocks pairs width apart narrow) lightCap initialLoss valid b x z pairArc there
      have atPair : x ∈ ComplementMatching.used (pairs u.1) := by
        rw [PairLayout.ofComplementMatching_sources blocks pairs legal apart (pairFixed blocks pairs width apart narrow)
          (pairUnavailable blocks pairs width apart narrow omitted)]
        exact Finset.mem_biUnion.mpr ⟨u.2,Finset.mem_attach _ _,source⟩
      have atPair' : x ∈ ComplementMatching.used (pairs b) := own ▸ atPair
      have xFixed : x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b := Finset.mem_union_left _ (Finset.mem_union_left _ atPair')
      have zFixed : z ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).fixed b := Finset.mem_union_right _ head
      have contrast : bit₀ x ≠ bit₀ z := by rw [pairSources x atPair',pairHeads z head]; decide
      exact ⟨there,.inr ⟨bit₀ x,bit₀ z,fixedPin x xFixed,fixedPin z zFixed,contrast⟩⟩
  · have actual := (((ModerateLayout.plan (moderateLayout narrow legal omitted lightCap initialLoss valid) old)).chosen_arc (beforeModerate narrow legal omitted lightCap initialLoss valid) selected x z).mpr late
    obtain ⟨there,_,_,first,second⟩ :=
      moderateArc_geometry narrow legal omitted lightCap initialLoss valid selected b x z inside actual
    have cross := columnEdges (x,z) ((mem_localArcs _ _ _ _).mpr ⟨inside,there,actual⟩)
    exact ⟨there,.inr ⟨bit x,bit z,modPin x first,modPin z second,cross⟩⟩

end
end WeakTotalColoring.DenseAssignments

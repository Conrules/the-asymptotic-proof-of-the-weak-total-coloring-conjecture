import WeakTotalColoringMathlib.RainbowBlockState
import WeakTotalColoringMathlib.RainbowBlockFootprints
import WeakTotalColoring.RainbowCutExterior

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection DenseAssignments GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [DecidableEq V] [DecidableEq C] [Fintype B]
variable {G : Graph V} {old : EdgeColoring G C}
variable (blocks : B → Finset V) (data : B → BlockData V C)
variable (owner : V → B) (s : B → Option (Value V C))

def exterior (b : B) (r : (data b).Row) : List V :=
  (neighbors G r.val \ blocks b).toList

def storedColor (b : B) (x : V) : Option (data b).Column :=
  (currentLabel owner s x).bind fun c =>
    if present : c ∈ (data b).colors then some ⟨c,present⟩ else none

omit [DecidableEq V] [Fintype B] in
theorem storedColor_iff (b : B) (x : V) (c : (data b).Column) :
    storedColor data owner s b x = some c ↔ currentLabel owner s x = some c.val := by
  cases present : currentLabel owner s x with
  | none => simp [storedColor,present]
  | some val =>
    constructor
    · intro good
      by_cases atPalette : val ∈ (data b).colors
      · have eq : (⟨val,atPalette⟩ : (data b).Column) = c := by
          simpa [storedColor,present,atPalette] using good
        exact congrArg (fun y : (data b).Column => some y.val) eq
      · simp [storedColor,present,atPalette] at good
    · intro same
      obtain rfl := Option.some.inj same
      simp [storedColor,present,c.property]

omit [DecidableEq C] [Fintype B] in
theorem exterior_length (b : B) (r : (data b).Row) :
    (exterior (G := G) blocks data b r).length = (neighbors G r.val \ blocks b).card :=
  Finset.length_toList _

private theorem countP_toList_nat {X : Type*} [DecidableEq X] (s : Finset X) (f : X → Bool) :
    s.toList.countP f = (s.filter fun x => f x).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (s.nodup_toList.filter f),
    List.toFinset_filter, Finset.toList_toFinset]

variable {data owner s}

private theorem current_footprint_eq {bit : B → V → Bool} (legal : Valid old data bit s)
    (inside : ∀ b x, x ∈ (data b).rows → owner x = b)
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)) (b : B) (c : C) :
    (∑ x ∈ G.vertices.toFinset,
      if currentLabel owner s x = some c then exteriorWeight G (blocks b) x else 0) =
        footprint G blocks (fun d => (data d).rows) s (b,c) := by
  let rows (d : B) := (data d).rows
  let all := Finset.univ.biUnion rows
  have disjoint : (↑(Finset.univ : Finset B) : Set B).PairwiseDisjoint rows := by
    intro d _ e _ different
    exact (apart different).mono (rowsInside d) (rowsInside e)
  have grows : all ⊆ G.vertices.toFinset := fun x _ => List.mem_toFinset.mpr (G.mem_vertices x)
  have support (x : V) (_ : x ∈ G.vertices.toFinset) (outside : x ∉ all) :
      (if currentLabel owner s x = some c then exteriorWeight G (blocks b) x else 0) = 0 := by
    have noColor : currentLabel owner s x ≠ some c := by
      intro label
      have found := Option.bind_eq_some_iff.mp label
      obtain ⟨f,chosen,hasColor⟩ := found
      exact outside (Finset.mem_biUnion.mpr
        ⟨owner x,Finset.mem_univ _,valid_row old data bit legal chosen hasColor⟩)
    simp [noColor]
  rw [← Finset.sum_subset grows support, Finset.sum_biUnion disjoint]
  unfold footprint
  apply Finset.sum_congr rfl
  intro d _
  cases found : s d with
  | none =>
    apply Finset.sum_eq_zero
    intro x hx
    simp [currentLabel,inside d x hx,found]
  | some val =>
    apply Finset.sum_congr rfl
    intro x hx
    simp [currentLabel,inside d x hx,found]

/-- The true column loss after exterior pruning is bounded by the
current entropy score, via the row–exterior edge incidences. -/
theorem exterior_footprint_le {bit : B → V → Bool} (legal : Valid old data bit s)
    (inside : ∀ b x, x ∈ (data b).rows → owner x = b)
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (b : B) (c : (data b).Column) :
    Matrix.exteriorFootprint (exterior (G := G) blocks data b) (storedColor data owner s b) (data b).shape c ≤
      footprint G blocks (fun d => (data d).rows) s (b,c.val) := by
  let col := c.val
  let rows := (data b).rows
  let eWeight (x y : V) : Nat := if G.Adj x y ∧ y ∉ blocks b ∧ currentLabel owner s y = some col then 1 else 0
  have rowCount (r : (data b).Row) :
      (exterior (G := G) blocks data b r).countP (fun y => decide (storedColor data owner s b y = some c)) =
        ∑ y ∈ G.vertices.toFinset, eWeight r.val y := by
    unfold exterior
    rw [countP_toList_nat]
    let nearby := neighbors G r.val \ blocks b
    have all : nearby ⊆ G.vertices.toFinset := fun y _ => List.mem_toFinset.mpr (G.mem_vertices y)
    have form : (nearby.filter (fun y => decide (storedColor data owner s b y = some c) = true)).card =
        ∑ y ∈ nearby, if currentLabel owner s y = some col then 1 else 0 := by
      rw [Finset.sum_boole (R := Nat)]
      congr 1
      ext y
      simp [storedColor_iff,col]
    rw [form, ← Finset.sum_subset all (f := fun y => eWeight r.val y) (fun y _ absent => ?_)]
    · apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨neigh,outside⟩ := Finset.mem_sdiff.mp hy
      simp [eWeight,(mem_neighbors G r.val y).mp neigh,outside]
    · have missing : ¬ (G.Adj r.val y ∧ y ∉ blocks b ∧ currentLabel owner s y = some col) :=
        fun cond => absent (Finset.mem_sdiff.mpr ⟨(mem_neighbors G r.val y).mpr cond.1,cond.2.1⟩)
      simp [eWeight,missing]
  unfold Matrix.exteriorFootprint BlockData.shape
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  simp_rw [rowCount]
  rw [Finset.sum_coe_sort rows (fun x => ∑ y ∈ G.vertices.toFinset, eWeight x y),
    Finset.sum_comm,← current_footprint_eq blocks legal inside rowsInside apart]
  apply Finset.sum_le_sum
  intro y _
  change (∑ x ∈ rows, eWeight x y) ≤
    if currentLabel owner s y = some col then exteriorWeight G (blocks b) y else 0
  by_cases color : currentLabel owner s y = some col
  · by_cases outside : y ∉ blocks b
    · have eq : (∑ x ∈ rows, eWeight x y) = (rows.filter (fun x => G.Adj x y)).card := by
        calc
          _ = ∑ x ∈ rows, if G.Adj x y then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            simp [eWeight,outside,color]
          _ = _ := Finset.sum_boole (R := Nat) (fun x => G.Adj x y) rows
      rw [eq]
      rw [if_pos color, exteriorWeight, if_pos outside]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨here,near⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨(mem_neighbors G y x).mpr (G.adj_symm near),rowsInside b here⟩
    · simp [eWeight,color,outside,exteriorWeight]
  · simp [eWeight,color]

end
end WeakTotalColoring.Rainbow.BlockReplay

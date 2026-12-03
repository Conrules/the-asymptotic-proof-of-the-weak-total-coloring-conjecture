import WeakTotalColoringMathlib.SparseScoreTotals
import WeakTotalColoringMathlib.SparseStartupLaw

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices OptionTable GraphFinsets NarrowCells VirtualColoring

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (sparse block : Finset (Fin n)) (light : Fin n → Prop) (missing : Fin n → Fin (D+1))

abbrev BoundaryEdge (n : ℕ) := Fin n × Fin n

def rawFootprintPool (score : SparseScore (D+1)) : Finset (BoundaryEdge n) :=
  (sparseBoundary G sparse block).filter fun edge => match score with
    | .lightColor _ => light edge.1
    | .incomingHead | .missingColor => True

def neutralFootprintPool (score : SparseScore (D+1)) : Finset (BoundaryEdge n) :=
  (rawFootprintPool (G := G) sparse block light score).filter fun edge => match score with
    | .incomingHead => False
    | .lightColor c => missing edge.1 = c
    | .missingColor => missing edge.1 = missing edge.2

theorem mem_rawFootprintPool (score : SparseScore (D+1)) (edge : BoundaryEdge n) :
    edge ∈ rawFootprintPool (G := G) sparse block light score ↔ edge ∈ sparseBoundary G sparse block ∧
      match score with | .lightColor _ => light edge.1 | .incomingHead | .missingColor => True :=
  Finset.mem_filter

theorem mem_neutralFootprintPool (score : SparseScore (D+1)) (edge : BoundaryEdge n) :
    edge ∈ neutralFootprintPool (G := G) sparse block light missing score ↔
      edge ∈ rawFootprintPool (G := G) sparse block light score ∧
      match score with
      | .incomingHead => False
      | .lightColor c => missing edge.1 = c
      | .missingColor => missing edge.1 = missing edge.2 :=
  Finset.mem_filter

def hitsRawFootprint (score : SparseScore (D+1)) (x : Fin n) (draw : NarrowDraw G bits M x)
    (edge : BoundaryEdge n) : Prop :=
  edge.1 = x ∧ match score with
    | .incomingHead => drawnHead bits x draw.1 = edge.2
    | .lightColor c => drawnColor old bits x draw.1 = c
    | .missingColor => drawnColor old bits x draw.1 = missing edge.2

def hitsNeutralFootprint (x : Fin n) (draw : NarrowDraw G bits M x) (edge : BoundaryEdge n) : Prop :=
  edge.1 = x ∧ draw.2 = true

def footprintValue (score : SparseScore (D+1)) (x : Fin n) (draw : NarrowDraw G bits M x) : ℕ :=
  cellHitCount (rawFootprintPool (G := G) sparse block light score) sparse (hitsRawFootprint old bits missing score) x draw +
    cellHitCount (neutralFootprintPool (G := G) sparse block light missing score) sparse (hitsNeutralFootprint bits) x draw

private theorem mem_boundary_pool {x y : Fin n} (hx : x ∈ sparse) (hy : y ∈ block) (adj : G.Adj x y) :
    (x,y) ∈ sparseBoundary G sparse block :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,adj⟩

/-- The actual initial head or color score is dominated pointwise by the
raw proposals and independent thinning coins, before any retention test. -/
theorem sparseSelectionScore_le_footprint (score : SparseScore (D+1)) (early : Selection old)
    (ω : (x : Fin n) → NarrowDraw G bits M x)
    (origins : Layout.EarlyOrigins old sparse (proposalsOf old bits (fun x => (ω x).1)) missing (fun x => (ω x).2) early) :
    sparseSelectionScore early block light missing score ≤
      ∑ x, footprintValue old bits sparse block light missing score x (ω x) := by
  apply Finset.sum_le_sum
  intro x _
  cases assigned : early.colors.color x with
  | none => simp
  | some c =>
    have hx := origins.sparse_only x ⟨c,assigned⟩
    let rawHits := (rawFootprintPool (G := G) sparse block light score).filter (hitsRawFootprint old bits missing score x (ω x))
    let neutralHits := (neutralFootprintPool (G := G) sparse block light missing score).filter (hitsNeutralFootprint bits x (ω x))
    have rawOrNeutral := origins.color_origin x c assigned
    have injective : Function.Injective (fun y : Fin n => (x,y)) := fun _ _ eq => congrArg Prod.snd eq
    have maps : Set.MapsTo (fun y : Fin n => (x,y))
        (sparseCellIncidences block light missing G score x c (early.head x) : Set (Fin n)) (rawHits ∪ neutralHits : Finset (BoundaryEdge n)) := by
      intro y hy
      cases score with
      | incomingHead =>
        have headed : early.head x = some y ∧ y ∈ block := by
          cases head : early.head x with
          | none => simp [sparseCellIncidences,head] at hy
          | some v =>
            by_cases inside : v ∈ block
            · have h : y = v := by simpa [sparseCellIncidences,head,inside] using hy
              exact ⟨congrArg some h.symm,h.symm ▸ inside⟩
            · simp [sparseCellIncidences,head,inside] at hy
        have eq : drawnHead bits x (ω x).1 = y := origins.head_origin x y headed.1
        have adj : G.Adj x y := eq ▸ (drawnCell old bits x (ω x).1).1
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(mem_rawFootprintPool sparse block light .incomingHead (x,y)).mpr
          ⟨mem_boundary_pool sparse block hx headed.2 adj,trivial⟩,rfl,eq⟩)
      | lightColor wanted =>
        have hcolor : c = wanted ∧ light x := by
          by_contra no
          simp [sparseCellIncidences,no] at hy
        have bounds : y ∈ neighbors G x ∩ block := by simpa [sparseCellIncidences,hcolor] using hy
        have pair := (Finset.mem_inter.mp bounds)
        have listed : (x,y) ∈ rawFootprintPool (G := G) sparse block light (.lightColor wanted) :=
          (mem_rawFootprintPool sparse block light (.lightColor wanted) (x,y)).mpr
            ⟨mem_boundary_pool sparse block hx pair.2 ((mem_neighbors G x y).mp pair.1),hcolor.2⟩
        rcases rawOrNeutral with eq | ⟨coin,eq⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨listed,rfl,eq.trans hcolor.1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_neutralFootprintPool sparse block light missing
            (.lightColor wanted) (x,y)).mpr ⟨listed,eq.trans hcolor.1⟩,rfl,coin⟩)
      | missingColor =>
        have pair := Finset.mem_filter.mp hy
        have bounds := Finset.mem_inter.mp pair.1
        have listed : (x,y) ∈ rawFootprintPool (G := G) sparse block light (.missingColor (q := D+1)) :=
          (mem_rawFootprintPool sparse block light .missingColor (x,y)).mpr
            ⟨mem_boundary_pool sparse block hx bounds.2 ((mem_neighbors G x y).mp bounds.1),trivial⟩
        rcases rawOrNeutral with eq | ⟨coin,eq⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨listed,rfl,eq.trans pair.2.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_neutralFootprintPool sparse block light missing
            .missingColor (x,y)).mpr ⟨listed,eq.trans pair.2.symm⟩,rfl,coin⟩)
    change (sparseCellIncidences block light missing G score x c (early.head x)).card ≤
      footprintValue old bits sparse block light missing score x (ω x)
    rw [footprintValue,cellHitCount,cellHitCount,if_pos hx,if_pos hx]
    exact (Finset.card_le_card_of_injOn _ maps injective.injOn).trans (Finset.card_union_le _ _)

theorem rawFootprintPool_card_le (score : SparseScore (D+1)) :
    (rawFootprintPool (G := G) sparse block light score).card ≤ (sparseBoundary G sparse block).card :=
  Finset.card_filter_le _ _

/-- A neutral light color only uses boundary sites of that missing color.
The neutral missing-color score only uses equal missing-color incidences.
Both therefore have at most K eligible incoming sparse sites per block row. -/
theorem neutralFootprintPool_card_le (score : SparseScore (D+1)) (K : ℕ)
    (localMissing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ K) :
    (neutralFootprintPool (G := G) sparse block light missing score).card ≤ block.card*K := by
  let wanted (y : Fin n) := match score with
    | .incomingHead => missing y
    | .lightColor c => c
    | .missingColor => missing y
  let incoming (y : Fin n) := ((neighbors G y).filter (fun x => missing x = wanted y)).image (fun x => (x,y))
  have cover : neutralFootprintPool (G := G) sparse block light missing score ⊆ block.biUnion incoming := by
    intro e he
    have raw := (Finset.mem_filter.mp he).1
    have ne := (Finset.mem_filter.mp he).2
    have edge := Finset.mem_filter.mp (Finset.mem_filter.mp raw).1
    have listed := Finset.mem_product.mp edge.1
    have matchColor : missing e.1 = wanted e.2 := by
      cases score with
      | incomingHead => exact False.elim ne
      | lightColor c => exact ne
      | missingColor => exact ne
    exact Finset.mem_biUnion.mpr ⟨e.2,listed.2,Finset.mem_image.mpr ⟨e.1,
      Finset.mem_filter.mpr ⟨(mem_neighbors G e.2 e.1).mpr (G.adj_symm edge.2),matchColor⟩,Prod.eta _⟩⟩
  calc
    _ ≤ (block.biUnion incoming).card := Finset.card_le_card cover
    _ ≤ ∑ y ∈ block, (incoming y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ block, K := Finset.sum_le_sum (fun y _ => Finset.card_image_le.trans (localMissing y (wanted y)))
    _ = _ := by simp

private theorem raw_hits_card_le (score : SparseScore (D+1)) (x : Fin n) (draw : NarrowDraw G bits M x) :
    ((rawFootprintPool (G := G) sparse block light score).filter (hitsRawFootprint old bits missing score x draw)).card ≤
      (sparseCellIncidences block light missing G score x (drawnColor old bits x draw.1)
        (some (drawnHead bits x draw.1))).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro edge he
    obtain ⟨listed,hit⟩ := Finset.mem_filter.mp he
    obtain ⟨source,kind⟩ := hit
    obtain ⟨inBorder,nearLight⟩ := (mem_rawFootprintPool sparse block light score edge).mp listed
    obtain ⟨pair,adj⟩ := Finset.mem_filter.mp inBorder
    have inside := (Finset.mem_product.mp pair).2
    have near : edge.2 ∈ neighbors G x ∩ block :=
      Finset.mem_inter.mpr ⟨(mem_neighbors G x edge.2).mpr (source ▸ adj),inside⟩
    cases score with
    | incomingHead =>
      have eq : drawnHead bits x draw.1 = edge.2 := kind
      simp [sparseCellIncidences,eq,inside]
    | lightColor c =>
      have eq : drawnColor old bits x draw.1 = c := kind
      have hx : light x := source ▸ nearLight
      simpa [sparseCellIncidences,eq,hx] using near
    | missingColor =>
      exact Finset.mem_filter.mpr ⟨near,kind.symm⟩
  · intro e he f hf target
    have a : e.1 = x := (Finset.mem_filter.mp he).2.1
    have b : f.1 = x := (Finset.mem_filter.mp hf).2.1
    exact Prod.ext (a.trans b.symm) target

private theorem neutral_hits_card_le (score : SparseScore (D+1)) (x : Fin n) (draw : NarrowDraw G bits M x) :
    ((neutralFootprintPool (G := G) sparse block light missing score).filter (hitsNeutralFootprint bits x draw)).card ≤
      (sparseCellIncidences block light missing G score x (missing x) none).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro edge he
    obtain ⟨listed,source,_⟩ := Finset.mem_filter.mp he
    obtain ⟨raw,kind⟩ := (mem_neutralFootprintPool sparse block light missing score edge).mp listed
    obtain ⟨inBorder,nearLight⟩ := (mem_rawFootprintPool sparse block light score edge).mp raw
    obtain ⟨pair,adj⟩ := Finset.mem_filter.mp inBorder
    have inside := (Finset.mem_product.mp pair).2
    have near : edge.2 ∈ neighbors G x ∩ block :=
      Finset.mem_inter.mpr ⟨(mem_neighbors G x edge.2).mpr (source ▸ adj),inside⟩
    cases score with
    | incomingHead => exact False.elim kind
    | lightColor c =>
      have hc : missing x = c := source ▸ kind
      have hx : light x := source ▸ nearLight
      simpa [sparseCellIncidences,hc,hx] using near
    | missingColor =>
      have hc : missing x = missing edge.2 := source ▸ kind
      exact Finset.mem_filter.mpr ⟨near,hc.symm⟩
  · intro e he f hf target
    have a : e.1 = x := (Finset.mem_filter.mp he).2.1
    have b : f.1 = x := (Finset.mem_filter.mp hf).2.1
    exact Prod.ext (a.trans b.symm) target

def footprintCap (score : SparseScore (D+1)) (Klight Kmiss : ℕ) : ℕ :=
  max 1 (match score with
    | .incomingHead => 1
    | .lightColor _ => 2*Klight
    | .missingColor => 2*Kmiss)

theorem footprintValue_le_cap (score : SparseScore (D+1)) (Klight Kmiss : ℕ)
    (lightDegree : ∀ x, light x → (neighbors G x ∩ block).card ≤ Klight)
    (localMissing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ Kmiss)
    (x : Fin n) (draw : NarrowDraw G bits M x) :
    footprintValue old bits sparse block light missing score x draw ≤ footprintCap score Klight Kmiss := by
  by_cases hx : x ∈ sparse
  · simp only [footprintValue,cellHitCount,if_pos hx]
    have h := Nat.add_le_add (raw_hits_card_le old bits sparse block light missing score x draw)
      (neutral_hits_card_le bits sparse block light missing score x draw)
    apply h.trans
    cases score with
    | incomingHead =>
      simp only [footprintCap,sparseCellIncidences,Finset.card_empty,Nat.add_zero]
      split <;> simp
    | lightColor c =>
      have forOne (color : Fin (D+1)) (head : Option (Fin n)) :
          (sparseCellIncidences block light missing G (.lightColor c) x color head).card ≤ Klight := by
        simp only [sparseCellIncidences]
        split
        · rename_i yes
          exact lightDegree x yes.2
        · simp
      exact ((Nat.add_le_add (forOne _ _) (forOne _ _)).trans_eq (Nat.two_mul _).symm).trans (le_max_right ..)
    | missingColor =>
      have forOne (color : Fin (D+1)) (head : Option (Fin n)) :
          (sparseCellIncidences block light missing G .missingColor x color head).card ≤ Kmiss := by
        apply le_trans _ (localMissing x color)
        apply Finset.card_le_card
        intro y hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1,(Finset.mem_filter.mp hy).2⟩
      exact ((Nat.add_le_add (forOne _ _) (forOne _ _)).trans_eq (Nat.two_mul _).symm).trans (le_max_right ..)
  · simp [footprintValue,cellHitCount,hx]

end
end WeakTotalColoring.SparseStartup

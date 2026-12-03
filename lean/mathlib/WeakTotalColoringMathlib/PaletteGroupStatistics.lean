import WeakTotalColoringMathlib.PaletteGroupSplits
import WeakTotalColoringMathlib.ReserveMissingLoad
import WeakTotalColoring.KempeComponents

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

universe u

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)

def colorVertices (colors : Finset (Fin (D + 1))) : Finset V :=
  G.vertices.toFinset.filter (fun x => old.missingColor regular x ∈ colors)

theorem mem_colorVertices (colors : Finset (Fin (D + 1))) (x : V) :
    x ∈ colorVertices old regular colors ↔ old.missingColor regular x ∈ colors := by
  simp [colorVertices, G.mem_vertices]

def offDiagonalCodegree (G : Graph V) (x y : V) : ℕ := if x = y then 0 else G.codegree x y

def codegreeSum (colors : Finset (Fin (D + 1))) (x : V) : ℕ :=
  ∑ y ∈ colorVertices old regular colors, offDiagonalCodegree G x y

def neighborCount (colors : Finset (Fin (D + 1))) (x : V) : ℕ :=
  (neighbors G x ∩ colorVertices old regular colors).card

theorem codegreeSum_eq_neighbor_excess (colors : Finset (Fin (D + 1))) (x : V)
    (inGroup : old.missingColor regular x ∈ colors) :
    codegreeSum old regular colors x = ∑ v ∈ neighbors G x, (neighborCount old regular colors v - 1) := by
  let tag (y : V) : V := if old.missingColor regular y ∈ colors then x else y
  have hTag (y : V) : tag y = x ↔ old.missingColor regular y ∈ colors := by
    by_cases h : old.missingColor regular y ∈ colors
    · simp [tag,h]
    · have hne : y ≠ x := fun he => h (he.symm ▸ inGroup)
      simp [tag,h,hne]
  have hx : tag x = x := (hTag x).mpr inGroup
  have h := ReserveTargetTests.missingLoad_eq_codegreeSum (G := G) tag x
  rw [hx] at h
  have hRow (v : V) : (ReserveTargetTests.missingRow (G := G) tag v x).length =
      neighborCount old regular colors v := by
    rw [ReserveTargetTests.missingRow_length_eq_filter_card]
    congr 1
    ext y
    simp [hTag, colorVertices, G.mem_vertices, Finset.mem_inter]
  have hCount : (G.vertices.toFinset.filter (fun y => y ≠ x ∧ tag y = x)) =
      (colorVertices old regular colors).filter (fun y => x ≠ y) := by
    ext y
    simp [hTag, colorVertices, G.mem_vertices, ne_comm, and_comm]
  simp_rw [hRow] at h
  rw [hCount] at h
  unfold codegreeSum offDiagonalCodegree
  rw [h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases same : x = y <;> simp [same]

theorem neighborCount_univ (x : V) :
    neighborCount old regular (Finset.univ : Finset (Fin (D + 1))) x = D := by
  have h : neighbors G x ∩ colorVertices old regular Finset.univ = neighbors G x := by
    ext y
    simp [mem_colorVertices]
  rw [neighborCount, h, neighbors_card, regular]

theorem codegreeSum_univ (x : V) :
    codegreeSum old regular (Finset.univ : Finset (Fin (D + 1))) x = D * (D - 1) := by
  rw [codegreeSum_eq_neighbor_excess old regular _ x (Finset.mem_univ _)]
  simp only [neighborCount_univ old regular, Finset.sum_const, neighbors_card, nsmul_eq_mul]
  rw [regular x]
  rfl

def orderedLeafPairs (colors : Finset (Fin (D + 1))) (center : V) : Finset (V × V) :=
  let s := neighbors G center ∩ colorVertices old regular colors
  (s.product s).filter (fun xy => xy.1 ≠ xy.2)

theorem orderedLeafPairs_card (colors : Finset (Fin (D + 1))) (center : V) :
    (orderedLeafPairs old regular colors center).card =
      neighborCount old regular colors center * (neighborCount old regular colors center - 1) := by
  let s := neighbors G center ∩ colorVertices old regular colors
  let distinct := (s.product s).filter (fun xy => xy.1 ≠ xy.2)
  let diag := s.image (fun x => (x,x))
  have hPartition : distinct ∪ diag = s.product s := by
    ext xy
    obtain ⟨x,y⟩ := xy
    by_cases h : x = y
    · subst y
      simp [distinct, diag]
    · simp [distinct, diag, Finset.mem_image, h, Ne.symm h]
  have hDisjoint : Disjoint distinct diag := by
    apply Finset.disjoint_left.mpr
    intro xy hm hd
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_filter.mp hm).2 rfl
  have hDiag : diag.card = s.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hCard : distinct.card + s.card = s.card * s.card := by
    calc
      _ = distinct.card + diag.card := by rw [hDiag]
      _ = (distinct ∪ diag).card := (Finset.card_union_of_disjoint hDisjoint).symm
      _ = _ := hPartition ▸ Finset.card_product s s
  change distinct.card = s.card * (s.card - 1)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

end
end WeakTotalColoring.PaletteGroups

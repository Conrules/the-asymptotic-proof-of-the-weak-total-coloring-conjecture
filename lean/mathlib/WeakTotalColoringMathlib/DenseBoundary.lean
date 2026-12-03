import WeakTotalColoringMathlib.DenseUnitFootprints
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V]
variable (G : Graph V)

/-- Both forms count each edge crossing the block boundary once. -/
theorem exteriorWeight_sum_boundary (T : Finset V) :
    (∑ x ∈ G.vertices.toFinset, exteriorWeight G T x) =
      ∑ y ∈ T, (neighbors G y \ T).card := by
  let edge (x y : V) : Nat := if x ∉ T ∧ G.Adj x y then 1 else 0
  have fromOutside (x : V) : exteriorWeight G T x = ∑ y ∈ T, edge x y := by
    by_cases outside : x ∉ T
    · rw [exteriorWeight,if_pos outside]
      have rows : T.filter (G.Adj x) = neighbors G x ∩ T := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_inter,mem_neighbors]
        exact and_comm
      calc
        _ = (T.filter (G.Adj x)).card := by rw [rows]
        _ = ∑ y ∈ T, if G.Adj x y then 1 else 0 :=
          (Finset.sum_boole (R := Nat) (G.Adj x) T).symm
        _ = _ := Finset.sum_congr rfl fun _ _ => by simp [edge,outside]
    · simp [exteriorWeight,edge,outside]
  have fromInside (y : V) : (∑ x ∈ G.vertices.toFinset, edge x y) = (neighbors G y \ T).card := by
    have across : G.vertices.toFinset.filter (fun x => x ∉ T ∧ G.Adj x y) = neighbors G y \ T := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_sdiff,mem_neighbors,List.mem_toFinset,G.mem_vertices,true_and]
      exact ⟨fun h => ⟨G.adj_symm h.2,h.1⟩,fun h => ⟨h.2,G.adj_symm h.1⟩⟩
    exact (Finset.sum_boole (R := Nat) (fun x => x ∉ T ∧ G.Adj x y) G.vertices.toFinset).trans
      (congrArg Finset.card across)
  simp_rw [fromOutside]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => fromInside y

def heavyVertices (T : Finset V) (lightCap : Nat) : Finset V :=
  G.vertices.toFinset.filter (fun x => lightCap < exteriorWeight G T x)

theorem heavyVertices_card_mul_le (T : Finset V) (lightCap : Nat) :
    (heavyVertices G T lightCap).card*(lightCap+1) ≤ ∑ x ∈ T, (neighbors G x \ T).card := by
  rw [← exteriorWeight_sum_boundary G T]
  calc
    _ = ∑ _ ∈ heavyVertices G T lightCap, (lightCap+1) := by simp
    _ ≤ ∑ x ∈ heavyVertices G T lightCap, exteriorWeight G T x :=
      Finset.sum_le_sum fun x h => (Finset.mem_filter.mp h).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Fintype B]
variable (blocks : B → Finset V)

def heavyBlocks (x : V) (lightCap : Nat) : Finset B :=
  Finset.univ.filter (fun b => lightCap < exteriorWeight G (blocks b) x)

theorem heavyBlocks_card_mul_le (x : V) (lightCap : Nat)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)) :
    (heavyBlocks G blocks x lightCap).card*(lightCap+1) ≤ G.degree x := by
  have disjoint : (↑(Finset.univ : Finset B) : Set B).PairwiseDisjoint
      (fun b => neighbors G x ∩ blocks b) := by
    intro b _ d _ ne
    exact (apart ne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    _ = ∑ _ ∈ heavyBlocks G blocks x lightCap, (lightCap+1) := by simp
    _ ≤ ∑ b ∈ heavyBlocks G blocks x lightCap, exteriorWeight G (blocks b) x :=
      Finset.sum_le_sum fun b h => (Finset.mem_filter.mp h).2
    _ ≤ ∑ b : B, exteriorWeight G (blocks b) x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ b : B, (neighbors G x ∩ blocks b).card := by
      apply Finset.sum_le_sum
      intro b _
      by_cases outside : x ∉ blocks b <;> simp [exteriorWeight,outside]
    _ = (Finset.univ.biUnion (fun b => neighbors G x ∩ blocks b)).card := (Finset.card_biUnion disjoint).symm
    _ ≤ _ := by
      rw [← neighbors_card G x]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨b,_,inside⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_inter.mp inside).1

omit [Fintype B] in
theorem external_weight_le_exterior_degree {b d : B} (x : V)
    (apart : Disjoint (blocks b) (blocks d)) :
    exteriorWeight G (blocks d) x ≤ (neighbors G x \ blocks b).card := by
  by_cases outside : x ∉ blocks d
  · rw [exteriorWeight,if_pos outside]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨edge,atD⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_sdiff.mpr ⟨edge,fun atB => Finset.disjoint_left.mp apart atB atD⟩
  · simp [exteriorWeight,outside]

end
end WeakTotalColoring.DenseAssignments

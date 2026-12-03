import WeakTotalColoringMathlib.SparseOptionScores
import Mathlib.Data.Finset.Union

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

universe u
variable {B : Type u} [Fintype B] {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}
    (A : OptionTable old) (blocks : B → Finset (Fin n))
    (disjoint : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (light : B → Fin n → Prop) (missing : Fin n → Fin q)

include disjoint

private theorem adjacentBlocks_card_le_degree (x : Fin n) :
    ((Finset.univ : Finset B).filter (fun b => ∃ y ∈ blocks b, G.Adj x y)).card ≤ G.degree x := by
  let adjBlocks := (Finset.univ : Finset B).filter (fun b => ∃ y ∈ blocks b, G.Adj x y)
  let chosen (b : B) := if h : ∃ y ∈ blocks b, G.Adj x y then Classical.choose h else x
  have hChosen (b) (listed : b ∈ adjBlocks) : chosen b ∈ blocks b ∧ G.Adj x (chosen b) := by
    have yes := (Finset.mem_filter.mp listed).2
    simpa only [chosen,dif_pos yes] using Classical.choose_spec yes
  refine (Finset.card_le_card_of_injOn chosen (t := neighbors G x) ?_ ?_).trans ((neighbors_card G x).le)
  · intro b hb
    exact (mem_neighbors G _ _).mpr (hChosen b hb).2
  · intro b hb d hd eq
    by_contra different
    exact Finset.disjoint_left.mp (disjoint different) (hChosen b hb).1 (eq.symm ▸ (hChosen d hd).1)

private theorem containingBlocks_card_le_one (y : Fin n) :
    ((Finset.univ : Finset B).filter (fun b => y ∈ blocks b)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb d hd
  by_contra different
  exact Finset.disjoint_left.mp (disjoint different) (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hd).2

/-- One option can contribute to one block head test, to the light test
for its own old color at a neighboring block, or to a neighboring block's
missing-color test. -/
theorem sparseScore_test_incidence_le (tested : Finset (B × SparseScore q)) (e : A.Id) :
    (tested.filter (fun t => 0 < A.sparseScore (blocks t.1) (light t.1) missing t.2 e)).card ≤
      1+2*G.degree (A.source e) := by
  let headBlocks := (Finset.univ : Finset B).filter (fun b => A.head e ∈ blocks b)
  let adjBlocks := (Finset.univ : Finset B).filter (fun b => ∃ y ∈ blocks b, G.Adj (A.source e) y)
  let headTests : Finset (B × SparseScore q) := headBlocks.image (fun b => (b,.incomingHead))
  let lightTests : Finset (B × SparseScore q) := adjBlocks.image (fun b => (b,.lightColor (A.color e)))
  let missingTests : Finset (B × SparseScore q) := adjBlocks.image (fun b => (b,.missingColor))
  have covered : tested.filter (fun t => 0 < A.sparseScore (blocks t.1) (light t.1) missing t.2 e) ⊆
      headTests ∪ lightTests ∪ missingTests := by
    intro t ht
    have positive := (Finset.mem_filter.mp ht).2
    obtain ⟨b,kind⟩ := t
    obtain ⟨y,hy⟩ := Finset.card_pos.mp positive
    change y ∈ sparseCellIncidences (blocks b) (light b) missing G kind (A.source e) (A.color e) (some (A.head e)) at hy
    cases kind with
    | incomingHead =>
      have inside : A.head e ∈ blocks b := by
        by_contra outside
        simp [sparseCellIncidences,outside] at hy
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ b,inside⟩,rfl⟩))
    | lightColor color =>
      have exactColor : A.color e = color ∧ light b (A.source e) := by
        by_contra no
        simp [sparseCellIncidences,no] at hy
      have near : y ∈ neighbors G (A.source e) ∩ blocks b := by simpa [sparseCellIncidences,exactColor] using hy
      have hs := Finset.mem_inter.mp near
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ b,y,hs.2,(mem_neighbors G _ _).mp hs.1⟩,
          congrArg (fun c => (b,SparseScore.lightColor c)) exactColor.1⟩))
    | missingColor =>
      have hs := Finset.mem_inter.mp (Finset.mem_filter.mp hy).1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ b,y,hs.2,(mem_neighbors G _ _).mp hs.1⟩,rfl⟩)
  have hHead : headTests.card ≤ 1 := Finset.card_image_le.trans (containingBlocks_card_le_one blocks disjoint _)
  have hLight : lightTests.card ≤ G.degree (A.source e) :=
    Finset.card_image_le.trans (adjacentBlocks_card_le_degree (G := G) blocks disjoint _)
  have hMissing : missingTests.card ≤ G.degree (A.source e) :=
    Finset.card_image_le.trans (adjacentBlocks_card_le_degree (G := G) blocks disjoint _)
  have h := (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hHead hLight)) hMissing))
  omega

end
end WeakTotalColoring.OptionTable

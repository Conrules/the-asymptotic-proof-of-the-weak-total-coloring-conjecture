import WeakTotalColoringMathlib.NarrowFootprintGeometry
import WeakTotalColoringMathlib.NarrowScoreIncidence

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

/-- Tests for the two ways narrow cells block sparse options and the two
families of contributions from outside a fixed block. -/
def scoreTests (B : Type w) (C : Type v) [Fintype B] [Fintype C] (sparse : Finset V) :
    Finset (ScoreTest B V C) :=
  sparse.image ScoreTest.blockedColor ∪ sparse.image ScoreTest.occupiedHead ∪
    (Finset.univ : Finset (B × C)).image (fun p => ScoreTest.lightFootprint p.1 p.2) ∪
      (Finset.univ : Finset B).image ScoreTest.missingFootprint

private theorem filter_image_eq {X : Type _} {Y : Type _} [DecidableEq Y]
    (s : Finset X) (f : X → Y) (p : Y → Prop) [DecidablePred p] :
    (s.image f).filter p = (s.filter (fun x => p (f x))).image f := by
  ext y
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,hp⟩,rfl⟩
  · rintro ⟨x,⟨hx,hp⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hp⟩

private def touchedBlocks (x : V) : Finset B :=
  Finset.univ.filter (fun b => (neighbors G x ∩ L.block b).Nonempty)

omit [DecidableEq C] [Fintype V] [Fintype C] in
private theorem touchedBlocks_card_le (x : V) :
    (L.touchedBlocks (G := G) x).card ≤ (neighbors G x).card := by
  let touched := L.touchedBlocks (G := G) x
  have hN (b : ↥touched) : (neighbors G x ∩ L.block b.val).Nonempty := (Finset.mem_filter.mp b.property).2
  let rep (b : ↥touched) := Classical.choose (hN b)
  have hM (b : ↥touched) : rep b ∈ neighbors G x ∩ L.block b.val := Classical.choose_spec (hN b)
  have hMap : Set.MapsTo rep (touched.attach : Set ↥touched) (neighbors G x) :=
    fun b _ => (Finset.mem_inter.mp (hM b)).1
  have hInj : (touched.attach : Set ↥touched).InjOn rep := by
    intro a _ b _ equal
    apply Subtype.ext
    by_contra different
    have hA := (Finset.mem_inter.mp (hM a)).2
    have hB := (Finset.mem_inter.mp (hM b)).2
    exact Finset.disjoint_left.mp (L.blocks_disjoint different) hA (equal.symm ▸ hB)
  have result := Finset.card_le_card_of_injOn rep hMap hInj
  rwa [Finset.card_attach] at result

/-- One possible cell has a positive coefficient in at most four
maximum-degree-many tests. For the two footprint families, disjoint
blocks inject into the neighbors of the cell's row. -/
theorem positive_scoreTests_card_le (sparse : Finset V) (missing : V → C)
    (cell : Cell V C) (D : ℕ) (degree : ∀ x, G.degree x ≤ D) :
    ((scoreTests B C sparse).filter (fun t => 0 < L.cellScore old missing t cell)).card ≤ 4*D := by
  let positive (t : ScoreTest B V C) := 0 < L.cellScore old missing t cell
  let insertedRows := (sparse.image (ScoreTest.blockedColor : V → ScoreTest B V C)).filter positive
  let insertedHeads := (sparse.image (ScoreTest.occupiedHead : V → ScoreTest B V C)).filter positive
  let colors := ((Finset.univ : Finset (B × C)).image (fun p => ScoreTest.lightFootprint p.1 p.2)).filter positive
  let absent := ((Finset.univ : Finset B).image (ScoreTest.missingFootprint : B → ScoreTest B V C)).filter positive
  let touched := L.touchedBlocks (G := G) cell.1
  have neighbor_bound (x : V) : (neighbors G x).card ≤ D := (neighbors_card G x).trans_le (degree x)
  have cover : (scoreTests B C sparse).filter positive = insertedRows ∪ insertedHeads ∪ colors ∪ absent := by
    ext t
    simp only [scoreTests, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, insertedRows,insertedHeads,colors,absent]
    constructor
    · rintro ⟨((h | h) | h) | h,p⟩
      · exact .inl (.inl (.inl ⟨h,p⟩))
      · exact .inl (.inl (.inr ⟨h,p⟩))
      · exact .inl (.inr ⟨h,p⟩)
      · exact .inr ⟨h,p⟩
    · rintro (((⟨h,p⟩ | ⟨h,p⟩) | ⟨h,p⟩) | ⟨h,p⟩)
      · exact ⟨.inl (.inl (.inl h)),p⟩
      · exact ⟨.inl (.inl (.inr h)),p⟩
      · exact ⟨.inl (.inr h),p⟩
      · exact ⟨.inr h,p⟩
  have hRows : insertedRows.card ≤ D := by
    unfold insertedRows
    rw [filter_image_eq]
    refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans (neighbor_bound cell.1))
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    by_cases adj : G.Adj v cell.1
    · exact (mem_neighbors G _ _).mpr (G.adj_symm adj)
    · simp [positive,cellScore,adj] at h
  have hHeads : insertedHeads.card ≤ D := by
    unfold insertedHeads
    rw [filter_image_eq]
    cases hHead : head old cell with
    | none =>
      have hEmpty : (sparse.filter (fun x => positive (.occupiedHead x))).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        simp [positive,cellScore,hHead] at h
      exact Finset.card_image_le.trans (hEmpty.symm ▸ Nat.zero_le D)
    | some y =>
      refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans (neighbor_bound y))
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      by_cases adj : G.Adj v y
      · exact (mem_neighbors G _ _).mpr (G.adj_symm adj)
      · simp [positive,cellScore,hHead,adj] at h
  have hColors : colors.card ≤ D := by
    have hSub : colors ⊆ touched.image (fun b => (ScoreTest.lightFootprint b cell.2 : ScoreTest B V C)) := by
      intro t ht
      obtain ⟨hTest, hPos⟩ := Finset.mem_filter.mp ht
      obtain ⟨⟨b,c⟩,_,rfl⟩ := Finset.mem_image.mp hTest
      by_cases h : cell.1 ∉ L.block b ∧ cell.2 = c
      · have cardPos : 0 < (neighbors G cell.1 ∩ L.block b).card := by
          simpa [positive,cellScore,h] using hPos
        exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mp cardPos⟩,
          congrArg (ScoreTest.lightFootprint b) h.2⟩
      · simp [positive,cellScore,h] at hPos
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans
      ((L.touchedBlocks_card_le (G := G) cell.1).trans (neighbor_bound cell.1)))
  have hAbsent : absent.card ≤ D := by
    have hSub : absent ⊆ touched.image (ScoreTest.missingFootprint : B → ScoreTest B V C) := by
      intro t ht
      obtain ⟨listed,hPos⟩ := Finset.mem_filter.mp ht
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp listed
      by_cases h : cell.1 ∈ L.block b
      · simp [positive,cellScore,h] at hPos
      · have cardPos : 0 < ((neighbors G cell.1 ∩ L.block b).filter (fun y => missing y = cell.2)).card := by
          simpa [positive,cellScore,h] using hPos
        obtain ⟨y,hy⟩ := Finset.card_pos.mp cardPos
        exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,(Finset.mem_filter.mp hy).1⟩⟩,rfl⟩
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans
      ((L.touchedBlocks_card_le (G := G) cell.1).trans (neighbor_bound cell.1)))
  change ((scoreTests B C sparse).filter positive).card ≤ _
  rw [cover]
  have h := (Finset.card_union_le (insertedRows ∪ insertedHeads ∪ colors) absent).trans
    (Nat.add_le_add ((Finset.card_union_le (insertedRows ∪ insertedHeads) colors).trans
      (Nat.add_le_add ((Finset.card_union_le insertedRows insertedHeads).trans (Nat.add_le_add hRows hHeads)) hColors)) hAbsent)
  omega

theorem relevant_paperScoreBands_card_le (sparse : Finset V) (missing : V → C)
    (bands : ScoreTest B V C → Finset ℕ) (D : ℕ) (degree : ∀ x, G.degree x ≤ D) (j : L.Slot) :
    (L.relevantScoreBands old early (scoreTests B C sparse) bands
      (fun i e => L.cellScore old missing i e.2) j).card ≤ (L.eligible old early j.1).card*(4*D) :=
  L.relevantScoreBands_card_le_of_incidence old early (scoreTests B C sparse) bands
    (fun i e => L.cellScore old missing i e.2) (4*D) (fun e _ =>
      L.positive_scoreTests_card_le old sparse missing e.2 D degree) j

end
end WeakTotalColoring.NarrowCells.Layout

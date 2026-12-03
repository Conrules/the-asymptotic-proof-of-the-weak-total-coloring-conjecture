import WeakTotalColoringMathlib.OptionExposureCaps
import WeakTotalColoringMathlib.GraphFinsets
import WeakTotalColoring.NibbleLocality

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
open GraphFinsets Nibble
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

private theorem source_adj_head (e : A.Id) : G.Adj (A.source e) (A.head e) := by
  obtain ⟨adj,_⟩ := A.headCell e
  exact adj

theorem sourceOptions_card_le_degree (x : Fin n) : (A.sourceOptions x).card ≤ G.degree x := by
  rw [← neighbors_card]
  apply Finset.card_le_card_of_injOn A.head
  · intro e mem
    have atSource := A.mem_sourceOptions.mp mem
    apply (mem_neighbors _ _ _).mpr
    rw [← atSource]
    exact A.source_adj_head e
  · intro e em f fm eq
    exact A.eq_of_source_head ((A.mem_sourceOptions.mp em).trans (A.mem_sourceOptions.mp fm).symm) eq

theorem headOptions_card_le_degree (y : Fin n) : (A.headOptions y).card ≤ G.degree y := by
  rw [← neighbors_card]
  apply Finset.card_le_card_of_injOn A.source
  · intro e mem
    have atHead := A.mem_headOptions.mp mem
    apply (mem_neighbors _ _ _).mpr
    rw [← atHead]
    exact G.adj_symm (A.source_adj_head e)
  · intro e em f fm eq
    exact A.eq_of_source_head eq ((A.mem_headOptions.mp em).trans (A.mem_headOptions.mp fm).symm)

theorem colorNeighbors_card_le_degree (x : Fin n) (c : Fin q) : (A.colorNeighbors J x c).card ≤ J.degree x := by
  rw [← neighbors_card]
  apply Finset.card_le_card_of_injOn A.source
  · intro e mem
    exact (mem_neighbors _ _ _).mpr (A.mem_colorNeighbors.mp mem).1
  · intro e em f fm eq
    exact A.eq_of_source_color eq ((A.mem_colorNeighbors.mp em).2.trans (A.mem_colorNeighbors.mp fm).2.symm)

theorem testedOptions_card_le_degrees (test : NarrowingTest n q) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) :
    (A.testedOptions J test).card ≤ D := by
  cases test with
  | source x => exact (A.sourceOptions_card_le_degree x).trans (dG x)
  | head y => exact (A.headOptions_card_le_degree y).trans (dG y)
  | color x c => exact (A.colorNeighbors_card_le_degree J x c).trans (dJ x)

theorem competitors_card_le_degrees (e : A.Id) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) :
    (A.competitors J e).card ≤ 2*D := by
  have sub : A.competitors J e ⊆ A.headOptions (A.head e) ∪ A.colorNeighbors J (A.source e) (A.color e) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2.2 with h | h
    · exact Finset.mem_union_left _ (A.mem_headOptions.mpr h.symm)
    · exact Finset.mem_union_right _ (A.mem_colorNeighbors.mpr ⟨h.1,h.2.symm⟩)
  calc
    _ ≤ (A.headOptions (A.head e) ∪ A.colorNeighbors J (A.source e) (A.color e)).card := Finset.card_le_card sub
    _ ≤ (A.headOptions (A.head e)).card + (A.colorNeighbors J (A.source e) (A.color e)).card := Finset.card_union_le _ _
    _ ≤ D+D := Nat.add_le_add ((A.headOptions_card_le_degree _).trans (dG _))
      ((A.colorNeighbors_card_le_degree J _ _).trans (dJ _))
    _ = _ := by omega

theorem touchedCompetitors_card_le (test : NarrowingTest n q) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) :
    (A.touchedCompetitors J (A.testedAcceptances J test)).card ≤ D*(2*D)^2 := by
  have term (e : A.Id) : (A.termAcceptances J test e).card ≤ 2*D := by
    have s := (A.sourceOptions_card_le_degree (A.source e)).trans (dG _)
    have h := (A.headOptions_card_le_degree (A.head e)).trans (dG _)
    have c := (A.colorNeighbors_card_le_degree J (A.source e) (A.color e)).trans (dJ _)
    cases test
    · exact (Finset.card_union_le _ _).trans (by omega)
    · exact (Finset.card_union_le _ _).trans (by omega)
    · exact (Finset.card_union_le _ _).trans (by omega)
  have accepted : (A.testedAcceptances J test).card ≤ (A.testedOptions J test).card * (2*D) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => term e)
  have touched : (A.touchedCompetitors J (A.testedAcceptances J test)).card ≤
      (A.testedAcceptances J test).card*(2*D) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => A.competitors_card_le_degrees J e dG dJ)
  calc
    _ ≤ ((A.testedOptions J test).card*(2*D))*(2*D) := touched.trans (Nat.mul_le_mul_right _ accepted)
    _ ≤ D*(2*D)*(2*D) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (A.testedOptions_card_le_degrees J test dG dJ))
    _ = _ := by ring

/-- The union of the old-edge graph and the source-conflict graph,
with self steps to extend a local walk to a fixed radius. -/
def optionRelations (G J : Graph (Fin n)) : Relations (Fin n) where
  intersects := fun x y => x = y ∨ G.Adj x y
  conflicts := J.Adj
  intersects_refl := fun _ => .inl rfl
  intersects_symm := fun h => h.elim (fun e => .inl e.symm) (fun a => .inr (G.adj_symm a))
  conflicts_symm := J.adj_symm

def optionNeighborList (G J : Graph (Fin n)) (x : Fin n) : List (Fin n) :=
  x :: (neighbors G x).toList ++ (neighbors J x).toList

theorem optionNeighborList_iff (G J : Graph (Fin n)) (x y : Fin n) :
    y ∈ optionNeighborList G J x ↔ (optionRelations G J).Neighbor x y := by
  simp [optionNeighborList, Relations.Neighbor, optionRelations, mem_neighbors, eq_comm, or_assoc]

theorem optionNeighborList_length_le (G J : Graph (Fin n)) (x : Fin n) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) :
    (optionNeighborList G J x).length ≤ 2*D+1 := by
  simp only [optionNeighborList, List.length_cons, List.length_append, Finset.length_toList, neighbors_card]
  have h := dG x
  have h' := dJ x
  omega

def NarrowingTest.root : NarrowingTest n q → Fin n
  | .source x | .color x _ => x
  | .head y => y

private theorem near_source_of_option (test : NarrowingTest n q) (e : A.Id) (em : e ∈ A.testedOptions J test) :
    (optionRelations G J).Within 1 test.root (A.source e) := by
  refine ⟨A.source e, ?_, rfl⟩
  cases test with
  | source x => exact .inl (.inl (A.mem_sourceOptions.mp em).symm)
  | head y =>
    have he := A.mem_headOptions.mp em
    exact .inl (.inr (he ▸ G.adj_symm (A.source_adj_head e)))
  | color x c => exact .inr (A.mem_colorNeighbors.mp em).1

theorem headOfOption_neighbor (e : A.Id) :
    (optionRelations G J).Neighbor (A.source e) (A.head e) :=
  .inl (.inr (A.source_adj_head e))

theorem sameHead_within_two (e f : A.Id) (same : A.head e = A.head f) :
    (optionRelations G J).Within 2 (A.source e) (A.source f) := by
  apply (optionRelations G J).within_two (A.headOfOption_neighbor J e)
  exact .inl (.inr (same.symm ▸ G.adj_symm (A.source_adj_head f)))

private theorem near_termAcceptances (test : NarrowingTest n q) (e f : A.Id)
    (mem : f ∈ A.termAcceptances J test e) :
    (optionRelations G J).Within 2 (A.source e) (A.source f) := by
  let R := optionRelations G J
  have head (m : f ∈ A.headOptions (A.head e)) :=
    A.sameHead_within_two J e f (A.mem_headOptions.mp m).symm
  have color (m : f ∈ A.colorNeighbors J (A.source e) (A.color e)) :
      R.Within 2 (A.source e) (A.source f) :=
    R.within_two (.inr (A.mem_colorNeighbors.mp m).1) (R.neighbor_refl _)
  have row (m : f ∈ A.sourceOptions (A.source e)) :
      R.Within 2 (A.source e) (A.source f) :=
    (A.mem_sourceOptions.mp m).symm ▸ R.within_self 2 (A.source e)
  cases test
  · exact (Finset.mem_union.mp mem).elim head color
  · exact (Finset.mem_union.mp mem).elim row color
  · exact (Finset.mem_union.mp mem).elim row head

theorem near_testedAcceptance (test : NarrowingTest n q) (g : A.Id) (gm : g ∈ A.testedAcceptances J test) :
    (optionRelations G J).Within 3 test.root (A.source g) := by
  obtain ⟨e,em,fg⟩ := Finset.mem_biUnion.mp gm
  exact (optionRelations G J).within_join (A.near_source_of_option J test e em) (A.near_termAcceptances J test e g fg)

theorem near_competitor (g f : A.Id) (mem : f ∈ A.competitors J g) :
    (optionRelations G J).Within 2 (A.source g) (A.source f) := by
  rcases (Finset.mem_filter.mp mem).2.2 with head | ⟨near,_⟩
  · exact A.sameHead_within_two J g f head
  · exact (optionRelations G J).within_two (.inr near) ((optionRelations G J).neighbor_refl _)

theorem near_testedProposalSite (test : NarrowingTest n q) (x : Fin n)
    (mem : x ∈ A.acceptanceRead J (A.testedAcceptances J test)) :
    (optionRelations G J).Within 5 test.root x := by
  let R := optionRelations G J
  obtain ⟨e,em,rfl⟩ := Finset.mem_image.mp mem
  rcases Finset.mem_union.mp em with early | late
  · exact R.within_join (A.near_testedAcceptance J test e early) (R.within_self 2 (A.source e))
  · obtain ⟨g,gm,hit⟩ := Finset.mem_biUnion.mp late
    exact R.within_join (A.near_testedAcceptance J test g gm) (A.near_competitor J g e hit)

theorem near_testedHeadSite (test : NarrowingTest n q) (y : Fin n) (mem : y ∈ A.testedHeads J test) :
    (optionRelations G J).Within 2 test.root y := by
  obtain ⟨e,em, ym⟩ := Finset.mem_biUnion.mp mem
  have ay : y = A.head e := by
    cases test
    · exact Finset.mem_singleton.mp ym
    · exact False.elim (Finset.notMem_empty _ ym)
    · exact Finset.mem_singleton.mp ym
  rw [ay]
  exact (optionRelations G J).within_join (A.near_source_of_option J test e em)
    (show (optionRelations G J).Within 1 (A.source e) (A.head e) from
      ⟨A.head e, A.headOfOption_neighbor J e, rfl⟩)

theorem near_testedColorSite (test : NarrowingTest n q) (g : A.Id) (mem : g ∈ A.testedColors J test) :
    (optionRelations G J).Within 1 test.root (A.source g) := by
  obtain ⟨e,em,gm⟩ := Finset.mem_biUnion.mp mem
  have eq : g = e := by
    cases test
    · exact Finset.mem_singleton.mp gm
    · exact Finset.mem_singleton.mp gm
    · exact False.elim (Finset.notMem_empty _ gm)
  rw [eq]
  exact A.near_source_of_option J test e em

end

end WeakTotalColoring.OptionTable


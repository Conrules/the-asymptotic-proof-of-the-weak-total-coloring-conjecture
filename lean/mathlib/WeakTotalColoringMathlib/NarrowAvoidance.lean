import WeakTotalColoringMathlib.NarrowResult
import WeakTotalColoringMathlib.ReplacementAvoidance
import WeakTotalColoringMathlib.AtomicWitnessBudget

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices SlotReplacement

universe u v w t
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

abbrev SlotCell := Σ _ : L.Slot, Cell V C

def eligibleChoices : Finset L.SlotCell :=
  Finset.univ.sigma (fun j : L.Slot => L.eligible old early j.1)

omit [DecidableEq C] [DecidableEq B] [Fintype V] [Fintype C] in
theorem mem_eligibleChoices (p : L.SlotCell) :
    p ∈ L.eligibleChoices old early ↔ p.2 ∈ L.eligible old early p.1.1 := by
  simp [eligibleChoices]

def atomScope (cells : Finset L.SlotCell) : Finset L.Slot :=
  AtomicWitnessBudget.atomRead Sigma.fst cells

def atomChoices (fallback : L.Assignment) (cells : Finset L.SlotCell) (j : L.Slot) : Cell V C :=
  if h : ∃ e ∈ cells, e.1 = j then (Classical.choose h).2 else fallback j

omit [DecidableEq V] [DecidableEq C] [Fintype B] [Fintype V] [Fintype C] in
private theorem atomChoices_at (fallback : L.Assignment) (cells : Finset L.SlotCell)
    (injective : (cells : Set L.SlotCell).InjOn Sigma.fst) {e : L.SlotCell} (listed : e ∈ cells) :
    L.atomChoices fallback cells e.1 = e.2 := by
  have h : ∃ f ∈ cells, f.1 = e.1 := ⟨e,listed,rfl⟩
  have chosen := Classical.choose_spec h
  have equal := injective chosen.1 listed chosen.2
  rw [atomChoices,dif_pos h,equal]

omit [DecidableEq V] [DecidableEq C] [Fintype B] [Fintype V] [Fintype C] in
theorem prescribed_atom_eq_true (fallback : L.Assignment) (cells : Finset L.SlotCell)
    (injective : (cells : Set L.SlotCell).InjOn Sigma.fst) (choice : L.Assignment) :
    prescribed (L.atomScope cells) (L.atomChoices fallback cells) choice = true ↔
      ∀ e ∈ cells, choice e.1 = e.2 := by
  rw [prescribed_eq_true]
  constructor
  · intro h e he
    have hh := h e.1 (Finset.mem_image_of_mem _ he)
    exact hh.trans (L.atomChoices_at fallback cells injective he)
  · intro h j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    exact (h e he).trans (L.atomChoices_at fallback cells injective he).symm

def CrossConflict (p q : L.SlotCell) : Prop :=
  p.1.1 ≠ q.1.1 ∧ G.Adj p.2.1 q.2.1 ∧ p.2.2 = q.2.2

omit [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
theorem crossConflict_symm {p q : L.SlotCell} (h : L.CrossConflict (G := G) p q) :
    L.CrossConflict (G := G) q p :=
  ⟨h.1.symm,G.adj_symm h.2.1,h.2.2.symm⟩

def crossPairs : Finset (L.SlotCell × L.SlotCell) :=
  (L.eligibleChoices old early ×ˢ L.eligibleChoices old early).filter
    (fun p => L.CrossConflict (G := G) p.1 p.2)

omit [DecidableEq C] [DecidableEq B] [Fintype V] [Fintype C] in
theorem mem_crossPairs (p : L.SlotCell × L.SlotCell) :
    p ∈ L.crossPairs old early ↔ p.1 ∈ L.eligibleChoices old early ∧
      p.2 ∈ L.eligibleChoices old early ∧ L.CrossConflict (G := G) p.1 p.2 := by
  simp [crossPairs,Finset.mem_product,and_assoc]

def pairCells (p : L.SlotCell × L.SlotCell) : Finset L.SlotCell := {p.1,p.2}

omit [Fintype B] [Fintype V] [Fintype C] in
theorem pairCells_injOn (p : L.SlotCell × L.SlotCell) (different : p.1.1 ≠ p.2.1) :
    (L.pairCells p : Set L.SlotCell).InjOn Sigma.fst := by
  intro a ha b hb eq
  have find (x : L.SlotCell) (hx : x ∈ L.pairCells p) : x = p.1 ∨ x = p.2 := by simpa [pairCells] using hx
  rcases find _ ha with rfl | rfl <;> rcases find _ hb with rfl | rfl
  · rfl
  · exact (different eq).elim
  · exact (different eq.symm).elim
  · rfl

omit [Fintype B] [Fintype V] [Fintype C] in
theorem pairScope (p : L.SlotCell × L.SlotCell) :
    L.atomScope (L.pairCells p) = {p.1.1,p.2.1} := by
  simp [atomScope, AtomicWitnessBudget.atomRead, pairCells]

theorem pairParameter (cap : L.Capacity old early) (p : L.SlotCell × L.SlotCell)
    (different : p.1.1 ≠ p.2.1) :
    (L.replacementLaw old early cap).atomParameter (L.atomScope (L.pairCells p)) =
      (2/(cap.minimum p.1.1.1:ℚ)) * (2/(cap.minimum p.2.1.1:ℚ)) := by
  rw [pairScope, Law.atomParameter,
    Finset.prod_insert (by simpa only [Finset.mem_singleton] using different),Finset.prod_singleton]
  rfl

/-- Fix the narrow cells simultaneously under the combined budgets for
cross-block color conflicts and further prescribed sets of choices. -/
theorem exists_result_with_atoms (cap : L.Capacity old early)
    (early_outside : ∀ x, early.Domain x → ∀ b, x ∉ L.block b)
    {I : Type t} (aux : Finset I) (witness : I → Finset L.SlotCell)
    (nonempty : ∀ i ∈ aux, (witness i).Nonempty)
    (inj : ∀ i ∈ aux, (witness i : Set L.SlotCell).InjOn Sigma.fst)
    (budget : ∀ j,
      (∑ p ∈ (L.crossPairs old early).filter (fun p => j ∈ L.atomScope (L.pairCells p)),
        (L.replacementLaw old early cap).atomParameter (L.atomScope (L.pairCells p))) +
      (∑ i ∈ aux.filter (fun i => j ∈ L.atomScope (witness i)),
        (L.replacementLaw old early cap).atomParameter (L.atomScope (witness i))) ≤ 1/4) :
    ∃ result : L.Result old early, ∀ i ∈ aux, ¬ ∀ e ∈ witness i, result.choice e.1 = e.2 := by
  let law := L.replacementLaw old early cap
  let pairs := L.crossPairs old early
  let tests := pairs.disjSum aux
  let cells := Sum.elim L.pairCells witness
  let read := fun t => L.atomScope (cells t)
  let fallback := Classical.choose law.nonempty
  let request := fun t => L.atomChoices fallback (cells t)
  have hReads (t : (L.SlotCell × L.SlotCell) ⊕ I) (ht : t ∈ tests) : (read t).Nonempty := by
    cases t with
    | inl p => exact ⟨p.1.1,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
    | inr i =>
      obtain ⟨e,he⟩ := nonempty i (Finset.inr_mem_disjSum.mp ht)
      exact ⟨e.1,Finset.mem_image_of_mem _ he⟩
  have hBudget (j : L.Slot) :
      (∑ t ∈ tests.filter (fun t => j ∈ read t), law.atomParameter (read t)) ≤ 1/4 := by
    have eq : tests.filter (fun t => j ∈ read t) =
        (pairs.filter (fun p => j ∈ L.atomScope (L.pairCells p))).disjSum
          (aux.filter (fun i => j ∈ L.atomScope (witness i))) := by
      ext t
      cases t <;> simp [read,cells,tests]
    rw [eq,Finset.sum_disjSum]
    exact budget j
  obtain ⟨choice,valid,avoids⟩ := law.exists_avoiding_prescriptions tests read request hReads hBudget
  have local_valid := (L.mem_localAssignments old early choice).mp valid
  have cross_proper : L.CrossProper (G := G) choice := by
    intro j k blocks edge color
    let p : L.SlotCell × L.SlotCell := (⟨j,choice j⟩,⟨k,choice k⟩)
    have hListed : p ∈ pairs := (L.mem_crossPairs old early p).mpr
      ⟨(L.mem_eligibleChoices old early p.1).mpr (L.locallyValid_cell old early local_valid j),
       (L.mem_eligibleChoices old early p.2).mpr (L.locallyValid_cell old early local_valid k),
       blocks,edge,color⟩
    have hNe : p.1.1 ≠ p.2.1 := fun same => blocks (congrArg Sigma.fst same)
    have bad : prescribed (L.atomScope (L.pairCells p)) (L.atomChoices fallback (L.pairCells p)) choice = true :=
      (L.prescribed_atom_eq_true fallback (L.pairCells p) (L.pairCells_injOn p hNe) choice).mpr (by
        intro e he
        have h : e = p.1 ∨ e = p.2 := by simpa [pairCells] using he
        rcases h with rfl | rfl <;> rfl)
    have good := avoids (.inl p) (Finset.inl_mem_disjSum.mpr hListed)
    exact Bool.noConfusion (bad.symm.trans good)
  refine ⟨⟨choice,local_valid,cross_proper,early_outside⟩, ?_⟩
  intro i hi all
  have bad := (L.prescribed_atom_eq_true fallback (witness i) (inj i hi) choice).mpr all
  have good := avoids (.inr i) (Finset.inr_mem_disjSum.mpr hi)
  exact Bool.noConfusion (bad.symm.trans good)

end
end WeakTotalColoring.NarrowCells.Layout

import WeakTotalColoringMathlib.NarrowCapacity
import WeakTotalColoringMathlib.SlotReplacement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

abbrev Assignment := L.Slot → Cell V C

def LocallyValidOn (picked : Finset L.Slot) (choice : L.Assignment) : Prop :=
  (∀ j ∈ picked, choice j ∈ L.eligible old early j.1) ∧
    ∀ j ∈ picked, ∀ k ∈ picked, j ≠ k → j.1 = k.1 → Compatible old (choice j) (choice k)

omit [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
theorem locallyValidOn_mono {subset larger : Finset L.Slot} (included : subset ⊆ larger)
    {choice : L.Assignment} (valid : L.LocallyValidOn old early larger choice) :
    L.LocallyValidOn old early subset choice :=
  ⟨fun j hj => valid.1 j (included hj), fun j hj k hk => valid.2 j (included hj) k (included hk)⟩

omit [DecidableEq C] [Fintype B] [Fintype V] [Fintype C] in
theorem update_locallyValidOn {picked : Finset L.Slot} {j : L.Slot} (fresh : j ∉ picked)
    {choice : L.Assignment} (valid : L.LocallyValidOn old early picked choice)
    {cell : Cell V C} (available : cell ∈ L.availableAt old early picked choice j) :
    L.LocallyValidOn old early (insert j picked) (Function.update choice j cell) := by
  have hCan := (L.mem_availableAt old early picked choice j cell).mp available
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa only [Function.update_self] using hCan.1
    · have different : x ≠ j := fun eq => fresh (eq ▸ hx)
      simpa only [Function.update_of_ne different] using valid.1 x hx
  · intro x hx y hy different block
    rcases Finset.mem_insert.mp hx with atNew | hxOld
    · subst x
      have hyOld := (Finset.mem_insert.mp hy).resolve_left (Ne.symm different)
      simpa only [Function.update_self, Function.update_of_ne (Ne.symm different)] using hCan.2 y hyOld block.symm
    · rcases Finset.mem_insert.mp hy with atNew | hyOld
      · subst y
        simpa only [Function.update_self, Function.update_of_ne different] using
          compatible_symm old (hCan.2 x hxOld block)
      · have xNe : x ≠ j := fun eq => fresh (eq ▸ hxOld)
        have yNe : y ≠ j := fun eq => fresh (eq ▸ hyOld)
        simpa only [Function.update_of_ne xNe,Function.update_of_ne yNe] using valid.2 x hxOld y hyOld different block

def LocallyValid (choice : L.Assignment) : Prop := L.LocallyValidOn old early Finset.univ choice

omit [DecidableEq C] [DecidableEq B] [Fintype V] [Fintype C] in
theorem locallyValid_cell {choice : L.Assignment} (valid : L.LocallyValid old early choice) (j : L.Slot) :
    choice j ∈ L.eligible old early j.1 :=
  valid.1 j (Finset.mem_univ _)

omit [DecidableEq C] [DecidableEq B] [Fintype V] [Fintype C] in
theorem locallyValid_compatible {choice : L.Assignment} (valid : L.LocallyValid old early choice)
    {j k : L.Slot} (different : j ≠ k) (same : j.1 = k.1) :
    Compatible old (choice j) (choice k) :=
  valid.2 j (Finset.mem_univ _) k (Finset.mem_univ _) different same

omit [Fintype V] [Fintype C] in
/-- The coordinates sharing a block can be filled greedily under the
same capacity that guarantees enough alternatives for resampling. -/
theorem exists_locallyValid (cap : L.Capacity old early) :
    ∃ choice : L.Assignment, L.LocallyValid old early choice := by
  by_cases inhabited : Nonempty L.Slot
  · let j := Classical.choice inhabited
    have positive := cap.positive j.1 (Nat.zero_lt_of_lt j.2.isLt)
    have hEnough := cap.ample j.1 (Nat.zero_lt_of_lt j.2.isLt)
    have hCard : 0 < (L.eligible old early j.1).card := by omega
    obtain ⟨someCell,_⟩ := Finset.card_pos.mp hCard
    have extend (picked : Finset L.Slot) : ∃ choice, L.LocallyValidOn old early picked choice := by
      induction picked using Finset.induction_on with
      | empty => exact ⟨fun _ => someCell, by simp [LocallyValidOn]⟩
      | @insert slot picked fresh ih =>
        obtain ⟨choice,valid⟩ := ih
        have hMin := cap.positive slot.1 (Nat.zero_lt_of_lt slot.2.isLt)
        have positive := hMin.trans_le (L.availableAt_card_ge old early cap picked choice slot)
        obtain ⟨cell,hCell⟩ := Finset.card_pos.mp positive
        exact ⟨_,L.update_locallyValidOn old early fresh valid hCell⟩
    exact extend Finset.univ
  · let choice : L.Assignment := fun j => (inhabited ⟨j⟩).elim
    exact ⟨choice,⟨fun j _ => (inhabited ⟨j⟩).elim, fun j _ => (inhabited ⟨j⟩).elim⟩⟩

def localAssignments : Finset L.Assignment := Finset.univ.filter (L.LocallyValid old early)

omit [DecidableEq C] in
theorem mem_localAssignments (choice : L.Assignment) :
    choice ∈ L.localAssignments old early ↔ L.LocallyValid old early choice := by
  simp [localAssignments]

/-- A uniform law on the valid ordered choices in every block. Holding
the other coordinates fixed leaves at least the block's supplied floor
of available cells for the chosen slot. -/
def replacementLaw (cap : L.Capacity old early) : SlotReplacement.Law L.Slot (Cell V C) where
  outcomes := L.localAssignments old early
  nonempty := by
    obtain ⟨a,h⟩ := L.exists_locallyValid old early cap
    exact ⟨a,(L.mem_localAssignments old early a).mpr h⟩
  alternatives j choice := L.availableAt old early (Finset.univ.erase j) choice j
  minimum j := cap.minimum j.1
  positive j := cap.positive j.1 (Nat.zero_lt_of_lt j.2.isLt)
  enough j choice _ := L.availableAt_card_ge old early cap (Finset.univ.erase j) choice j
  replace := by
    intro j choice hChoice cell listed
    apply (L.mem_localAssignments old early _).mpr
    have full := (L.mem_localAssignments old early choice).mp hChoice
    have narrowed := L.locallyValidOn_mono old early (Finset.erase_subset j Finset.univ) full
    have extended := L.update_locallyValidOn old early (Finset.notMem_erase j _) narrowed listed
    unfold LocallyValid
    simpa only [Finset.insert_erase (Finset.mem_univ j)] using extended

end
end WeakTotalColoring.NarrowCells.Layout

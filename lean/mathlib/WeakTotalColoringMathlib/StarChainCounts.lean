import WeakTotalColoring.StarPieceOperations
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace WeakTotalColoring.StarSegmentation

universe u
variable {X : Type u}

/-- Consecutive positions of the list follow the same partial successor. -/
def IsArcChain (next : X → Option X) (xs : List X) : Prop :=
  ∀ i, i+1 < xs.length → (xs[i]?).bind next = xs[i+1]?

theorem IsArcChain.eq_of_position
    {next : X → Option X}
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    {xs ys : List X} (hx : IsArcChain next xs) (hy : IsArcChain next ys)
    (lengths : xs.length = ys.length) {atIndex : Nat} (present : atIndex < xs.length)
    (same : xs[atIndex]? = ys[atIndex]?) : xs = ys := by
  have forward (i : Nat) (hi : i+1 < xs.length)
      (h : xs[i]? = ys[i]?) : xs[i+1]? = ys[i+1]? := by
    rw [← hx i hi, ← hy i (by omega), h]
  have backward (i : Nat) (hi : i+1 < xs.length)
      (h : xs[i+1]? = ys[i+1]?) : xs[i]? = ys[i]? := by
    have hx' := hx i hi
    have hy' := hy i (by omega)
    rw [List.getElem?_eq_getElem (by omega : i < xs.length),
      List.getElem?_eq_getElem (by omega : i+1 < xs.length)] at hx'
    rw [List.getElem?_eq_getElem (by omega : i < ys.length), ← h,
      List.getElem?_eq_getElem (by omega : i+1 < xs.length)] at hy'
    simp only [Option.bind_some] at hx' hy'
    rw [List.getElem?_eq_getElem (by omega : i < xs.length),
      List.getElem?_eq_getElem (by omega : i < ys.length)]
    exact congrArg some (injective hx' hy')
  have toRight (steps : Nat) (within : atIndex+steps < xs.length) :
      xs[atIndex+steps]? = ys[atIndex+steps]? := by
    induction steps with
    | zero => exact same
    | succ steps ih =>
      exact forward (atIndex+steps) within (ih (by omega))
  have toLeft (steps : Nat) (within : steps ≤ atIndex) :
      xs[atIndex-steps]? = ys[atIndex-steps]? := by
    induction steps with
    | zero => simpa using same
    | succ steps ih =>
      have index : atIndex-(steps+1)+1 = atIndex-steps := by omega
      apply backward (atIndex-(steps+1)) (by omega)
      rw [index]
      exact ih (by omega)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < xs.length
  · by_cases lr : atIndex ≤ i
    · have id : atIndex+(i-atIndex) = i := by omega
      simpa only [id] using toRight (i-atIndex) (by omega)
    · have id : atIndex-(atIndex-i) = i := by omega
      simpa only [id] using toLeft (atIndex-i) (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- An injective partial successor determines a bounded-length segment
by its length and the offset of a designated leaf. -/
theorem segment_count_containing_le [DecidableEq X] (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    (segments : Finset (List X)) (x : X) (L : Nat)
    (bounded : ∀ xs ∈ segments, xs.length ≤ L)
    (chains : ∀ xs ∈ segments, IsArcChain next xs) :
    (segments.filter (fun xs => x ∈ xs)).card ≤ L^2 := by
  let row := segments.filter (fun xs => x ∈ xs)
  let key := fun xs : List X => (xs.idxOf x, xs.length-1)
  have keyInj : Set.InjOn key row := by
    intro xs mx ys my same
    obtain ⟨hs, xmem⟩ := Finset.mem_filter.mp mx
    obtain ⟨ht, ymem⟩ := Finset.mem_filter.mp my
    have xLt := List.idxOf_lt_length_of_mem xmem
    have yLt := List.idxOf_lt_length_of_mem ymem
    have offsets : xs.idxOf x = ys.idxOf x := congrArg Prod.fst same
    have len : xs.length = ys.length := by
      have displacement : xs.length-1 = ys.length-1 := congrArg Prod.snd same
      omega
    apply IsArcChain.eq_of_position @injective (chains xs hs) (chains ys ht) len xLt
    rw [List.getElem?_eq_getElem xLt, List.getElem_idxOf, offsets, List.getElem?_eq_getElem yLt,
      List.getElem_idxOf]
  have contained : row.image key ⊆ (Finset.range L) ×ˢ (Finset.range L) := by
    intro p hp
    obtain ⟨xs, atRow, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨yes, atList⟩ := Finset.mem_filter.mp atRow
    have xLt := List.idxOf_lt_length_of_mem atList
    have size := bounded xs yes
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (by dsimp [key]; omega), Finset.mem_range.mpr (by dsimp [key]; omega)⟩
  calc
    row.card = (row.image key).card := (Finset.card_image_of_injOn keyInj).symm
    _ ≤ _ := Finset.card_le_card contained
    _ = L^2 := by simp [pow_two]

end WeakTotalColoring.StarSegmentation

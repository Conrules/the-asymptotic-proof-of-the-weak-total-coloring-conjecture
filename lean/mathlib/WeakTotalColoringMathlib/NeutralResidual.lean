import WeakTotalColoringMathlib.NeutralBlockTests

namespace WeakTotalColoring.NeutralSelection

open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : Graph V) (missing : V → C) (block : V → B) (eligible : Finset V)
variable (data : BlockData V C) (bits : Bits V)

def remainingRows : Finset V := data.rows \ keptRows G missing block eligible data.rows bits

def remainingColors : Finset C := data.colors \ keptColors G missing block eligible data.rows bits

omit [DecidableEq C] in
theorem remainingRows_card :
    (remainingRows G missing block eligible data bits).card =
      data.rows.card-(keptRows G missing block eligible data.rows bits).card :=
  Finset.card_sdiff_of_subset (Finset.filter_subset _ _)

omit [DecidableEq C] in
theorem keptColors_subset
    (available : ∀ x ∈ data.rows, x ∈ eligible → missing x ∈ data.colors) :
    keptColors G missing block eligible data.rows bits ⊆ data.colors := by
  intro c hc
  obtain ⟨x,row,rfl⟩ := (mem_keptColors G missing block eligible data.rows bits c).mp hc
  obtain ⟨localRow,kept⟩ := Finset.mem_filter.mp row
  exact available x localRow ((kept_eq_true G missing block eligible).mp kept).1

theorem remaining_balanced (b : B) (within : ∀ x ∈ data.rows, block x = b)
    (available : ∀ x ∈ data.rows, x ∈ eligible → missing x ∈ data.colors) :
    (remainingColors G missing block eligible data bits).card =
      (remainingRows G missing block eligible data bits).card := by
  rw [remainingColors, Finset.card_sdiff_of_subset (keptColors_subset G missing block eligible data bits available),
    remainingRows_card, data.balanced, keptColors_card G missing block eligible data.rows b within]

/-- Physically remove the selected rows and colors, and permit further
cell deletions for exterior labels chosen in the same neutral stage. -/
def residualBlock (b : B) (within : ∀ x ∈ data.rows, block x = b)
    (available : ∀ x ∈ data.rows, x ∈ eligible → missing x ∈ data.colors)
    (keptCell : V → C → Prop) : BlockData V C where
  rows := remainingRows G missing block eligible data bits
  colors := remainingColors G missing block eligible data bits
  heads := data.heads
  allowed x c := data.allowed x c ∧ keptCell x c
  balanced := remaining_balanced G missing block eligible data bits b within available

variable {G} (old : EdgeColoring G C)

theorem residual_head_card_le (b : B) (within : ∀ x ∈ data.rows, block x = b)
    (available : ∀ x ∈ data.rows, x ∈ eligible → missing x ∈ data.colors)
    (keptCell : V → C → Prop) (z : V) :
    let after := residualBlock G missing block eligible data bits b within available keptCell
    (headMatching G old after.rows after.colors z after.allowed).cells.card ≤
      (headMatching G old data.rows data.colors z data.allowed).survivors
        (kept G missing block eligible) (selectedColor G missing block eligible data.rows) bits := by
  intro after
  unfold HeadMatching.survivors
  apply Finset.card_le_card
  intro e present
  obtain ⟨inside, allowed, head⟩ := Finset.mem_filter.mp present
  obtain ⟨row, color⟩ := Finset.mem_product.mp inside
  obtain ⟨oldRow, noRow⟩ := Finset.mem_sdiff.mp (show e.1 ∈ data.rows \ keptRows G missing block eligible data.rows bits from row)
  obtain ⟨oldColor, noColor⟩ := Finset.mem_sdiff.mp
    (show e.2 ∈ data.colors \ keptColors G missing block eligible data.rows bits from color)
  have stillRow : kept G missing block eligible e.1 bits = false := by
    apply Bool.eq_false_iff.mpr
    intro chosen
    exact noRow (Finset.mem_filter.mpr ⟨oldRow,chosen⟩)
  have stillColor : selectedColor G missing block eligible data.rows e.2 bits = false :=
    Bool.eq_false_iff.mpr (fun h => noColor ((selectedColor_iff G missing block eligible data.rows e.2 bits).mp h))
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨oldRow,oldColor⟩,allowed.1,head⟩,by simp [stillRow,stillColor]⟩

end
end WeakTotalColoring.NeutralSelection

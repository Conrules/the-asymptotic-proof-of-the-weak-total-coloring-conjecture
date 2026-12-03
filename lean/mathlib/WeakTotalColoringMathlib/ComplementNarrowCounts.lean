import WeakTotalColoringMathlib.ComplementGoodRows
import WeakTotalColoringMathlib.DensePairLists

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C] {G : Graph V}

/-- A raw cell either has an internal old-edge head or has no head
because its color is absent. -/
def Raw (old : EdgeColoring G C) (T : Finset V) (x : V) (c : C) : Prop :=
  ∀ y, old.HeadCell x c y → y ∈ T

theorem raw_iff_not_blocked (old : EdgeColoring G C) (T : Finset V) (x : V) (c : C) :
    Raw old T x c ↔ c ∉ colorsAtBlockedHeads old x (neighbors G x \ T) := by
  rw [mem_colorsAtBlockedHeads]
  constructor
  · intro good
    rintro ⟨y,outside,head⟩
    exact (Finset.mem_sdiff.mp outside).2 (good y head)
  · intro good y head
    by_contra outside
    have adj := head.choose
    exact good ⟨y,Finset.mem_sdiff.mpr ⟨(mem_neighbors G x y).mpr adj,outside⟩,head⟩

def rawRow (old : EdgeColoring G C) (T : Finset V) (x : V) (columns : Finset C) : Finset C :=
  columns.filter (Raw old T x)

theorem rawRow_card_le_loss (old : EdgeColoring G C) (T : Finset V) (x : V) (columns : Finset C) :
    columns.card ≤ (rawRow old T x columns).card + (neighbors G x \ T).card := by
  let blocked := colorsAtBlockedHeads old x (neighbors G x \ T)
  have rawEq : rawRow old T x columns = columns \ (columns ∩ blocked) := by
    ext c
    simp [rawRow,raw_iff_not_blocked,blocked]
  rw [rawEq]
  have size := Finset.card_sdiff_add_card_eq_card
    (show columns ∩ blocked ⊆ columns from Finset.inter_subset_left)
  have cap : (columns ∩ blocked).card ≤ (neighbors G x \ T).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans (blocked_colors_card_le old x _)
  omega

def rawCells (old : EdgeColoring G C) (T rows : Finset V) (columns : Finset C) : Finset (V × C) :=
  (rows ×ˢ columns).filter (fun cell => Raw old T cell.1 cell.2)

theorem rawCells_card_eq (old : EdgeColoring G C) (T rows : Finset V) (columns : Finset C) :
    (rawCells old T rows columns).card = ∑ x ∈ rows, (rawRow old T x columns).card := by
  have eq : rawCells old T rows columns = rows.biUnion (fun x => (rawRow old T x columns).image (Prod.mk x)) := by
    ext cell
    rcases cell with ⟨x,c⟩
    simp [rawCells,rawRow,Finset.mem_biUnion,Finset.mem_image,Finset.mem_product,Finset.mem_filter]
    tauto
  rw [eq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)
  · intro x hx y hy distinct
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨c,_,eq⟩ := Finset.mem_image.mp hp
    obtain ⟨d,_,other⟩ := Finset.mem_image.mp hq
    exact distinct (congrArg Prod.fst (eq.trans other.symm))

/-- The good singleton rows provide at least
`(|T|-3m)(|B|-k)` eligible raw narrow cells. -/
theorem good_narrow_cells_lb {D : Nat} (regular : G.Regular D) (old : EdgeColoring G C)
    (T : Finset V) (pairs : Finset (V×V)) (best : maximum G T pairs) (columns : Finset C) :
    let k := D+1+pairs.card-T.card
    ((T.card-3*pairs.card)*(columns.card-k)) ≤
      (rawCells old T (goodRows G T pairs) columns).card := by
  let k := D+1+pairs.card-T.card
  let rows := goodRows G T pairs
  let h := columns.card-k
  have rowCount : T.card-3*pairs.card ≤ rows.card := by
    have enough := goodRows_card_lb G T pairs best
    change T.card ≤ rows.card+3*pairs.card at enough
    omega
  have every (x : V) (hx : x ∈ rows) : h ≤ (rawRow old T x columns).card := by
    have degree := goodRow_exterior_le G T pairs regular best hx
    have allowed := rawRow_card_le_loss old T x columns
    dsimp [h,k]
    omega
  change (T.card-3*pairs.card)*h ≤ (rawCells old T rows columns).card
  rw [rawCells_card_eq]
  calc
    _ ≤ rows.card*h := Nat.mul_le_mul_right _ rowCount
    _ = ∑ _ ∈ rows, h := by simp
    _ ≤ _ := Finset.sum_le_sum every

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

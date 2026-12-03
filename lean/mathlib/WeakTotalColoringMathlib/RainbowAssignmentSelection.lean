import WeakTotalColoring.PointChoices
import WeakTotalColoringMathlib.DenseBlockMatrix

namespace WeakTotalColoring.NeutralSelection.BlockData

open Rainbow
open scoped Classical
noncomputable section

universe u v
variable {V : Type u} {C : Type v}
variable {G : Graph V} {old : EdgeColoring G C}
variable (data : BlockData V C)
variable {present : data.Row → data.Column → V → Prop}
variable {bit : V → Bool}
variable (a : Assignment present (fun r => bit r.val) bit)

def assignmentColor (x : V) : Option C :=
  if row : x ∈ data.rows then some (a.color ⟨x,row⟩).val else none

def assignmentHead (x : V) : Option V :=
  if row : x ∈ data.rows then some (a.head ⟨x,row⟩) else none

theorem assignmentColor_iff (x : V) (c : C) :
    data.assignmentColor a x = some c ↔ ∃ row : x ∈ data.rows, (a.color ⟨x,row⟩).val = c := by
  by_cases row : x ∈ data.rows <;> simp [assignmentColor,row]

theorem assignmentHead_iff (x z : V) :
    data.assignmentHead a x = some z ↔ ∃ row : x ∈ data.rows, a.head ⟨x,row⟩ = z := by
  by_cases row : x ∈ data.rows <;> simp [assignmentHead,row]

variable (cells : ∀ r c z, present r c z → old.HeadCell r.val c.val z)

/-- A selected pair of rainbow matchings gives actual vertex colors
and directed uncolored edges on exactly the remaining rows. -/
def assignmentSelection : PointChoices.Selection old where
  colors := {
    color := data.assignmentColor a
    proper := by
      intro x y c edge hx hy
      obtain ⟨xr,xc⟩ := (data.assignmentColor_iff a x c).mp hx
      obtain ⟨yr,yc⟩ := (data.assignmentColor_iff a y c).mp hy
      have same := a.color_unique (Subtype.ext (xc.trans yc.symm))
      exact G.adj_ne edge (congrArg Subtype.val same) }
  head := data.assignmentHead a
  head_colored := by
    intro x z hz
    obtain ⟨row,_⟩ := (data.assignmentHead_iff a x z).mp hz
    exact ⟨(a.color ⟨x,row⟩).val,(data.assignmentColor_iff a _ _).mpr ⟨row,rfl⟩⟩
  head_spec := by
    intro x z c chosen
    obtain ⟨row,color⟩ := (data.assignmentColor_iff a x c).mp chosen
    let r : data.Row := ⟨x,row⟩
    have oldHead : old.HeadCell x c (a.head r) := color ▸ cells r (a.color r) (a.head r) (a.selected r)
    constructor
    · intro head
      obtain ⟨_,eq⟩ := (data.assignmentHead_iff a x z).mp head
      exact eq ▸ oldHead
    · intro head
      exact (data.assignmentHead_iff a x z).mpr ⟨row,old.headCell_unique_head oldHead head⟩
  incoming_unique := by
    intro x y z hx hy
    obtain ⟨xr,xz⟩ := (data.assignmentHead_iff a x z).mp hx
    obtain ⟨yr,yz⟩ := (data.assignmentHead_iff a y z).mp hy
    exact congrArg Subtype.val (a.head_unique (xz.trans yz.symm))

theorem assignmentSelection_domain (x : V) :
    (data.assignmentSelection a cells).Domain x ↔ x ∈ data.rows := by
  constructor
  · rintro ⟨c,hc⟩
    exact ((data.assignmentColor_iff a x c).mp hc).choose
  · intro row
    exact ⟨(a.color ⟨x,row⟩).val,(data.assignmentColor_iff a _ _).mpr ⟨row,rfl⟩⟩

theorem assignmentSelection_crosses {x z : V} (arc : (data.assignmentSelection a cells).HasArc x z) :
    bit x ≠ bit z := by
  obtain ⟨row,eq⟩ := (data.assignmentHead_iff a x z).mp arc
  exact Ne.symm (eq ▸ a.crosses ⟨x,row⟩)

theorem assignmentSelection_head_mem (inside : ∀ r c z, present r c z → z ∈ data.heads)
    {x z : V} (arc : (data.assignmentSelection a cells).HasArc x z) : z ∈ data.heads := by
  obtain ⟨row,eq⟩ := (data.assignmentHead_iff a x z).mp arc
  let r : data.Row := ⟨x,row⟩
  exact eq ▸ inside r (a.color r) (a.head r) (a.selected r)

theorem assignmentSelection_compatible (prior : PointChoices.Selection old)
    (fresh : ∀ x ∈ data.rows, ¬prior.Domain x)
    (heads : ∀ r c z, present r c z → ∀ x, ¬prior.HasArc x z)
    (safe : ∀ r c z, present r c z → ∀ x, G.Adj x r.val → prior.colors.color x ≠ some c.val) :
    prior.Compatibility (data.assignmentSelection a cells) where
  disjoint {x} previous current := fresh x ((data.assignmentSelection_domain a cells x).mp current) previous
  adjacent {x y c} edge previous current := by
    obtain ⟨row,eq⟩ := (data.assignmentColor_iff a y c).mp current
    let r : data.Row := ⟨y,row⟩
    exact safe r (a.color r) (a.head r) (a.selected r) x edge (eq.symm ▸ previous)
  heads {x y z} previous current := by
    obtain ⟨row,eq⟩ := (data.assignmentHead_iff a y z).mp current
    let r : data.Row := ⟨y,row⟩
    exact heads r (a.color r) (a.head r) (a.selected r) x (eq.symm ▸ previous)

end
end WeakTotalColoring.NeutralSelection.BlockData

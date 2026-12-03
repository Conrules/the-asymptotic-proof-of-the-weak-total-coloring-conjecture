import WeakTotalColoringMathlib.RainbowBlockExterior
import WeakTotalColoringMathlib.RainbowBlockCompletion

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection CutSampling GraphFinsets
open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B]
variable {G : Graph V} {old : EdgeColoring G C}

/-- The numerical and cut estimates for a block whose row–color
matrix is ready for the rainbow matching theorem. -/
structure CutInput (old : EdgeColoring G C) (data : BlockData V C) (bit : V → Bool)
    (exponent Q rowBudget colBudget : Nat) where
  colorBit : data.Column → Bool
  deviation : ℝ
  loss : Nat
  cap : Nat
  side : ∀ b, BalancedSide (data.presentation old) data.shape bit colorBit b deviation loss cap
  size : Nat
  gamma : Rat
  widerGamma : Rat
  p : Rat
  gammaPositive : UnitParameter widerGamma
  slack : UnitParameter p
  gamma_le : gamma ≤ widerGamma
  sizePositive : 0 < size
  sizeLower : (size : ℝ) ≤ (data.rows.card : ℝ)/2-deviation
  degreeMargin : 4*deviation+(loss:ℝ) ≤ (gamma:ℝ)*(size:ℝ)/4
  headMargin : (cap:ℝ)/4+3*deviation ≤ (1-(p:ℝ))*(size:ℝ)/2
  deletionMargin : ((2*max rowBudget colBudget : Nat):Rat) ≤ (widerGamma-gamma)*(size:Rat)/4
  sizeCondition : (exponent:Rat) ≤ (size:Rat)*widerGamma^exponent
  inputSmallP : widerGamma*(exponent:Rat) ≤ p^exponent
  inputSmallD : widerGamma*(exponent:Rat) ≤ (1/2:Rat)^exponent
  enough : Q ≤ matchingCount p size

/-- A block can supply the required number of disjoint matchings
after any exterior deletions within the row and column budgets. -/
def PrunedAssignmentSupply {old : EdgeColoring G C} (data : BlockData V C) (bit : V → Bool)
    (Q rowBudget colBudget : Nat) : Prop :=
  ∀ (external : data.Row → List V) (assigned : V → Option data.Column),
    (∀ r, (external r).length ≤ rowBudget) →
    (∀ c, Matrix.exteriorFootprint external assigned data.shape c ≤ colBudget) →
    ∃ f : Fin Q → Assignment ((data.matrix old).eraseExteriorConflicts external assigned).Cell
        (fun r => bit r.val) bit,
      ∀ i j, i ≠ j → ∀ r, (f i).color r ≠ (f j).color r

theorem CutInput.rows_nonempty {data : BlockData V C} {bit : V → Bool} {exponent Q W L : Nat}
    (cut : CutInput old data bit exponent Q W L) : data.rows.Nonempty := by
  have d0 : 0 ≤ cut.deviation := (abs_nonneg _).trans (cut.side false).size
  apply Finset.nonempty_iff_ne_empty.mpr
  intro noRows
  have zero : (data.rows.card:ℝ) = 0 := by simp [noRows]
  have n0 : 0 < (cut.size:ℝ) := by exact_mod_cast cut.sizePositive
  linarith only [d0,zero,n0,cut.sizeLower]

theorem CutInput.prunedAssignmentSupply {data : BlockData V C} {bit : V → Bool}
    {exponent Q W L : Nat} (cut : CutInput old data bit exponent Q W L)
    (find : MatchingBoundAtExponent.{u,v,u} exponent) :
    PrunedAssignmentSupply (old := old) data bit Q W L := by
  intro external assigned rowCap footprint
  obtain ⟨choices,separate⟩ := assignments_after_exterior (data.presentation old) data.shape
    cut.side (Nmin := cut.size) find cut.gammaPositive cut.slack cut.gamma_le cut.sizePositive
    (by simpa only [BlockData.shape_rows] using cut.sizeLower) cut.degreeMargin cut.headMargin cut.deletionMargin
    cut.sizeCondition cut.inputSmallP cut.inputSmallD external assigned rowCap footprint
  refine ⟨fun i => choices (Fin.castLE cut.enough i),?_⟩
  intro i j different r
  exact separate _ _ (fun h => different (Fin.ext (congrArg (fun k : Fin (matchingCount cut.p cut.size) => k.val) h))) r

variable (data : B → BlockData V C) (bit : B → V → Bool)
variable (blocks : B → Finset V) (owner : V → B)

/-- Each state admitting the current score bound supplies an admissible
family of new block colorings. The matching theorem remains an explicit
input here. -/
theorem exists_admissible_family_of_supply {Q rowBudget colBudget : Nat} (b : B)
    (provide : PrunedAssignmentSupply (old := old) (data b) (bit b) Q rowBudget colBudget)
    (nonempty : (data b).rows.Nonempty)
    (ownerRows : ∀ d x, x ∈ (data d).rows → owner x = d)
    (rowsInside : ∀ d, (data d).rows ⊆ blocks d)
    (apart : ∀ ⦃d e⦄, d ≠ e → Disjoint (blocks d) (blocks e))
    {s : B → Option (Value V C)} (legal : Valid old data bit s) (empty : s b = none)
    (rowCap : ∀ x ∈ (data b).rows, (neighbors G x \ blocks b).card ≤ rowBudget)
    (fp : ∀ c : C, footprint G blocks (fun d => (data d).rows) s (b,c) ≤ colBudget) :
    ∃ f : Family V C Q, ∀ i, Valid old data bit (writeValue s b (f.choice i)) := by
  let here := data b
  let M := here.matrix old
  let ext := exterior (G := G) blocks data b
  let assigned := storedColor data owner s b
  let after := M.eraseExteriorConflicts ext assigned
  obtain ⟨f,distinct⟩ := provide ext assigned
    (fun r => (exterior_length blocks data b r).trans_le (rowCap r.val r.property))
    (fun c => (exterior_footprint_le blocks legal ownerRows rowsInside apart b c).trans (fp c.val))
  let family := familyOfAssignments f distinct nonempty
  refine ⟨family,fun i => ?_⟩
  let full := liftAssignment (f i) (Matrix.erase_restricts M _)
  have safe (x y : V) (c : C) (edge : G.Adj x y)
      (color : here.assignmentColor full x = some c) : currentLabel owner s y ≠ some c := by
    intro conflict
    have xHas := (here.assignmentColor_iff full x c).mp color
    obtain ⟨row,label⟩ := xHas
    let r : here.Row := ⟨x,row⟩
    by_cases inBlock : y ∈ blocks b
    · obtain ⟨prior,chosen,hasColor⟩ := Option.bind_eq_some_iff.mp conflict
      have yRow := rowsInside (owner y) (valid_row old data bit legal chosen hasColor)
      have same : owner y = b := by
        by_contra ne
        exact Finset.disjoint_left.mp (apart ne) yRow inBlock
      rw [same,empty] at chosen
      cases chosen
    · have atExterior : y ∈ ext r := Finset.mem_toList.mpr
        (Finset.mem_sdiff.mpr ⟨(mem_neighbors G x y).mpr edge,inBlock⟩)
      have assigns : assigned y = some ((f i).color r) :=
        (storedColor_iff data owner s b y ((f i).color r)).mpr (label.symm ▸ conflict)
      have found : Matrix.exteriorConflict ext assigned r ((f i).color r) = true :=
        List.any_eq_true.mpr ⟨y,atExterior,decide_eq_true assigns⟩
      have selected := (f i).selected r
      change after.Cell r ((f i).color r) ((f i).head r) at selected
      simp [after,Matrix.Cell,Matrix.eraseExteriorConflicts,Matrix.erase,found] at selected
  exact write_valid ownerRows legal b full safe

theorem exists_admissible_matching_family {exponent Q rowBudget colBudget : Nat}
    (find : MatchingBoundAtExponent.{u,v,u} exponent) (b : B)
    (cut : CutInput old (data b) (bit b) exponent Q rowBudget colBudget)
    (ownerRows : ∀ d x, x ∈ (data d).rows → owner x = d)
    (rowsInside : ∀ d, (data d).rows ⊆ blocks d)
    (apart : ∀ ⦃d e⦄, d ≠ e → Disjoint (blocks d) (blocks e))
    {s : B → Option (Value V C)} (legal : Valid old data bit s) (empty : s b = none)
    (rowCap : ∀ x ∈ (data b).rows, (neighbors G x \ blocks b).card ≤ rowBudget)
    (fp : ∀ c : C, footprint G blocks (fun d => (data d).rows) s (b,c) ≤ colBudget) :
    ∃ f : Family V C Q, ∀ i, Valid old data bit (writeValue s b (f.choice i)) :=
  exists_admissible_family_of_supply data bit blocks owner b (cut.prunedAssignmentSupply find)
    cut.rows_nonempty ownerRows rowsInside apart legal empty rowCap fp

end
end WeakTotalColoring.Rainbow.BlockReplay

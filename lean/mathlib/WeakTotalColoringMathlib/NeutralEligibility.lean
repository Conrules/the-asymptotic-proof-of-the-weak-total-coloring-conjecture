import WeakTotalColoringMathlib.NeutralBlockChoice
import WeakTotalColoringMathlib.NeutralColoring
import WeakTotalColoringMathlib.DenseUnitFootprints

namespace WeakTotalColoring.NeutralSelection

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] {G : Graph V} {old : EdgeColoring G C}
variable (missing : V → C) (block : V → B) (data : B → BlockData V C)
variable (fixed : B → Finset V) (earlier : PointChoices.Selection old)

/-- A remaining row can take its missing color if that color is
available, the row is unpinned, and its prior neighbors allow it. -/
def eligibleRows : Finset V :=
  Finset.univ.filter fun x =>
    let b := block x
    x ∈ (data b).rows ∧ missing x ∈ (data b).colors ∧ x ∉ fixed b ∧
      ∀ y, G.Adj y x → earlier.colors.color y ≠ some (missing x)

theorem mem_eligibleRows {x : V} :
    x ∈ eligibleRows missing block data fixed earlier ↔
      x ∈ (data (block x)).rows ∧ missing x ∈ (data (block x)).colors ∧ x ∉ fixed (block x) ∧
        ∀ y, G.Adj y x → earlier.colors.color y ≠ some (missing x) := by
  simp only [eligibleRows, Finset.mem_filter, Finset.mem_univ, true_and]

theorem eligibleRows_available (b : B) (x : V)
    (within : ∀ x ∈ (data b).rows, block x = b) (row : x ∈ (data b).rows)
    (eligible : x ∈ eligibleRows missing block data fixed earlier) : missing x ∈ (data b).colors := by
  have h := (Finset.mem_filter.mp eligible).2.2.1
  rwa [within x row] at h

theorem eligibleRows_competitors_le (K : Nat)
    (adjacent : ∀ x, ((neighbors G x).filter (fun y => missing y = missing x)).card ≤ K)
    (blockCap : ∀ b c, ((data b).rows.filter (fun x => missing x = c)).card ≤ K)
    (x : V) :
    (competitors G missing block (eligibleRows missing block data fixed earlier) x).card ≤ 2*K := by
  apply competitors_card_le G missing block _ K x (adjacent x)
  refine (Finset.card_le_card ?_).trans (blockCap (block x) (missing x))
  intro y hy
  obtain ⟨eligible,own,same⟩ := Finset.mem_filter.mp hy
  have row := (Finset.mem_filter.mp eligible).2.1
  exact Finset.mem_filter.mpr ⟨own ▸ row,same⟩

variable [Fintype C]

def priorExteriorMissingScore (T : Finset V) : Nat :=
  ∑ y ∈ G.vertices.toFinset,
    if y ∉ T then (earlier.colors.color y).elim 0
      (fun c => (DenseAssignments.insideMissingRow G missing T y c).card) else 0

/-- The actual ineligible rows are bounded by the removed colors,
the fixed endpoints, and the already assigned exterior missing score. -/
theorem eligibleRows_card_loss (T : Finset V) (b : B) (K : Nat)
    (inside : (data b).rows ⊆ T) (within : ∀ x ∈ (data b).rows, block x = b)
    (earlyColors : ∀ y ∈ T, ∀ c ∈ (data b).colors, earlier.colors.color y ≠ some c)
    (cap : ∀ c, ((data b).rows.filter (fun x => missing x = c)).card ≤ K) :
    (data b).rows.card ≤ ((data b).rows ∩ eligibleRows missing block data fixed earlier).card +
      ((Finset.univ : Finset C) \ (data b).colors).card*K +
      (fixed b).card + priorExteriorMissingScore missing earlier T := by
  let rows := (data b).rows
  let removed := (Finset.univ : Finset C) \ (data b).colors
  let lostColor := removed.biUnion (fun c => rows.filter (fun x => missing x = c))
  let near (y : V) :=
    if y ∉ T then (earlier.colors.color y).elim ∅ (DenseAssignments.insideMissingRow G missing T y)
    else ∅
  let lostExterior := G.vertices.toFinset.biUnion near
  let kept := rows ∩ eligibleRows missing block data fixed earlier
  have includeRows : rows ⊆ kept ∪ (lostColor ∪ (fixed b ∪ lostExterior)) := by
    intro x hx
    by_cases stillColor : missing x ∈ (data b).colors
    · by_cases pinned : x ∈ fixed b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ pinned))
      · by_cases clear : ∀ y, G.Adj y x → earlier.colors.color y ≠ some (missing x)
        · have now : x ∈ eligibleRows missing block data fixed earlier := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _,?_⟩
            rw [within x hx]
            exact ⟨hx,stillColor,pinned,clear⟩
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,now⟩)
        · push Not at clear
          obtain ⟨y,edge,label⟩ := clear
          have outside : y ∉ T := fun hy => earlyColors y hy (missing x) stillColor label
          have linked : x ∈ DenseAssignments.insideMissingRow G missing T y (missing x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(mem_neighbors G y x).mpr edge,inside hx⟩,rfl⟩
          have hit : x ∈ near y := by simpa [near,outside,label] using linked
          have lost : x ∈ lostExterior := Finset.mem_biUnion.mpr
            ⟨y,List.mem_toFinset.mpr (G.mem_vertices y),hit⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ lost))
    · have colorGone : missing x ∈ removed := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,stillColor⟩
      have lost : x ∈ lostColor := Finset.mem_biUnion.mpr
        ⟨missing x,colorGone,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_union_left _ lost)
  have colorLoss : lostColor.card ≤ removed.card*K := by
    calc
      _ ≤ ∑ c ∈ removed, (rows.filter (fun x => missing x = c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ removed, K := Finset.sum_le_sum (fun c _ => cap c)
      _ = _ := by simp
  have exteriorLoss : lostExterior.card ≤ priorExteriorMissingScore missing earlier T := by
    apply le_trans Finset.card_biUnion_le
    apply Finset.sum_le_sum
    intro y _
    by_cases outside : y ∉ T <;> cases label : earlier.colors.color y <;>
      simp [near,outside,label]
  have total := (Finset.card_le_card includeRows).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  change rows.card ≤ kept.card + removed.card*K + (fixed b).card + priorExteriorMissingScore missing earlier T
  omega

theorem eligibleRows_card_loss_of_card (T : Finset V) (b : B) (K : Nat)
    (inside : (data b).rows ⊆ T) (within : ∀ x ∈ (data b).rows, block x = b)
    (earlyColors : ∀ y ∈ T, ∀ c ∈ (data b).colors, earlier.colors.color y ≠ some c)
    (cap : ∀ c, ((data b).rows.filter (fun x => missing x = c)).card ≤ K) :
    (data b).rows.card ≤ ((data b).rows ∩ eligibleRows missing block data fixed earlier).card +
      (Fintype.card C - (data b).colors.card)*K +
      (fixed b).card + priorExteriorMissingScore missing earlier T := by
  have bound := eligibleRows_card_loss missing block data fixed earlier T b K inside within earlyColors cap
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at bound

end
end WeakTotalColoring.NeutralSelection

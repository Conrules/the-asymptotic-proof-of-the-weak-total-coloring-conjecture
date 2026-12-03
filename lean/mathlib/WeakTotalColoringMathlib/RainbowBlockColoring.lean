import WeakTotalColoringMathlib.RainbowBlockMatchings
import WeakTotalColoringMathlib.RainbowBlockSpread

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection PointChoices EntropyReplay CutSampling DenseAssignments GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype V] [Fintype C] [Fintype B]
variable {G : Graph V} {old : EdgeColoring G C}
variable (data : B → BlockData V C) (bit : B → V → Bool)
variable (blocks : B → Finset V) (owner : V → B)

omit [DecidableEq C] [Fintype V] [Fintype C] [Fintype B] in
private theorem markWeight_le_rowCap {W : Nat}
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (rowCap : ∀ b x, x ∈ (data b).rows → (neighbors G x \ blocks b).card ≤ W)
    (t : B×C) (m : Mark B V C) :
    markWeight G blocks (fun b => (data b).rows) t m ≤ W := by
  unfold markWeight
  split
  · rename_i hit
    have atBlock := rowsInside m.1 hit.1
    by_cases same : m.1 = t.1
    · have localRow : m.2.1 ∈ blocks t.1 := same ▸ atBlock
      simp [exteriorWeight,localRow]
    · by_cases outside : m.2.1 ∉ blocks t.1
      · rw [exteriorWeight, if_pos outside]
        apply Nat.le_trans (Finset.card_le_card ?_) (rowCap m.1 m.2.1 hit.1)
        intro y hy
        obtain ⟨near,atTarget⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_sdiff.mpr ⟨near,fun atOwn =>
          Finset.disjoint_left.mp (apart same) atOwn atTarget⟩
      · simp [exteriorWeight,outside]
  · exact Nat.zero_le _

/-- Choose all remaining blocks simultaneously from matching families
that respect the exact new exterior losses in each partial state. -/
theorem exists_compatible_rainbow_selection_of_supply [Nonempty B] {Q W L M R J A : Nat}
    (provide : ∀ b, PrunedAssignmentSupply (old := old) (data b) (bit b) Q W L)
    (nonempty : ∀ b, (data b).rows.Nonempty)
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : A ≤ 2^(J+1))
    (ownerRows : ∀ b x, x ∈ (data b).rows → owner x = b)
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (headsInside : ∀ b, (data b).heads ⊆ blocks b)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (rowCap : ∀ b x, x ∈ (data b).rows → (neighbors G x \ blocks b).card ≤ W)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤ M)
    (localSlots : ∀ b, (∑ key : (B×C) × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (marks G blocks (fun d => (data d).rows))
        (markWeight G blocks (fun d => (data d).rows))) b key).card) ≤ A)
    (earlier : Selection old)
    (fresh : ∀ b x, x ∈ (data b).rows → ¬earlier.Domain x)
    (clear : ∀ b z, z ∈ (data b).heads → ∀ x, ¬earlier.HasArc x z)
    (allowed : ∀ b r c z, ((data b).matrix old).Cell r c z →
      ∀ x, G.Adj x r.val → earlier.colors.color x ≠ some c.val) :
    ∃ selected : Selection old, earlier.Compatibility selected ∧
      (∀ x, selected.Domain x ↔ ∃ b, x ∈ (data b).rows) ∧
      ∀ x z, selected.HasArc x z → ∃ b, x ∈ (data b).rows ∧ z ∈ (data b).heads ∧ bit b x ≠ bit b z := by
  let rows (b : B) := (data b).rows
  have enough (s : B → Option (Value V C)) (ok : Valid old data bit s)
      (fp : ∀ t, footprint G blocks rows s t ≤ L) (b : B) (available : s b = none) :
      ∃ f : Family V C Q, ∀ i, Valid old data bit (writeValue s b (f.choice i)) :=
    exists_admissible_family_of_supply data bit blocks owner b (provide b) (nonempty b) ownerRows rowsInside apart ok available
      (rowCap b) (fun c => fp (b,c))
  let initial : B → Option (Value V C) := fun _ => none
  have valid0 : Valid old data bit initial := valid_empty old data bit
  have fp0 (t : B×C) : footprint G blocks rows initial t ≤ L := by simp [footprint,initial]
  let first : B := Classical.choice inferInstance
  let fallback := (enough initial valid0 fp0 first rfl).choose.choice
  have outside (s : Finset B) (incomplete : s ≠ Finset.univ) : ∃ b, b ∉ s := by
    by_contra none
    apply incomplete
    ext b
    have present : b ∈ s := by
      by_contra notThere
      exact none ⟨b,notThere⟩
    simp [present]
  let next (s : Finset B) : B :=
    if h : s ≠ Finset.univ then (outside s h).choose else first
  have nextOutside (s : Finset B) (h : s ≠ Finset.univ) : next s ∉ s := by
    simpa [next,h] using (outside s h).choose_spec
  have rowDisjoint : ∀ ⦃b d : B⦄, b ≠ d → Disjoint (rows b) (rows d) := by
    intro b d ne
    exact (apart ne).mono (rowsInside b) (rowsInside d)
  obtain ⟨s,done,legal,_⟩ := exists_compatible_block_choices G blocks rows W0 R0 budget margin supply low recordSlots
    next nextOutside fallback (Valid old data bit) valid0 (fun h more => valid_restrict old data bit h more)
    (fun _ h => valid_distinct old data bit h) enough rowDisjoint
    (markWeight_le_rowCap data blocks rowsInside apart rowCap) boundary localSlots
  exact selection_of_complete old data bit legal done blocks rowsInside headsInside apart earlier fresh clear allowed

/-- The quantitative rainbow matching theorem supplies the
entire family required by the block selection. -/
theorem exists_compatible_rainbow_selection [Nonempty B] {exponent Q W L M R J A : Nat}
    (find : MatchingBoundAtExponent.{u,v,u} exponent)
    (cut : ∀ b, CutInput old (data b) (bit b) exponent Q W L)
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : A ≤ 2^(J+1))
    (ownerRows : ∀ b x, x ∈ (data b).rows → owner x = b)
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (headsInside : ∀ b, (data b).heads ⊆ blocks b)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (rowCap : ∀ b x, x ∈ (data b).rows → (neighbors G x \ blocks b).card ≤ W)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤ M)
    (localSlots : ∀ b, (∑ key : (B×C) × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (marks G blocks (fun d => (data d).rows))
        (markWeight G blocks (fun d => (data d).rows))) b key).card) ≤ A)
    (earlier : Selection old)
    (fresh : ∀ b x, x ∈ (data b).rows → ¬earlier.Domain x)
    (clear : ∀ b z, z ∈ (data b).heads → ∀ x, ¬earlier.HasArc x z)
    (allowed : ∀ b r c z, ((data b).matrix old).Cell r c z →
      ∀ x, G.Adj x r.val → earlier.colors.color x ≠ some c.val) :
    ∃ selected : Selection old, earlier.Compatibility selected ∧
      (∀ x, selected.Domain x ↔ ∃ b, x ∈ (data b).rows) ∧
      ∀ x z, selected.HasArc x z → ∃ b, x ∈ (data b).rows ∧ z ∈ (data b).heads ∧ bit b x ≠ bit b z :=
  exists_compatible_rainbow_selection_of_supply data bit blocks owner
    (fun b => (cut b).prunedAssignmentSupply find) (fun b => (cut b).rows_nonempty)
    W0 R0 budget margin supply low recordSlots ownerRows rowsInside headsInside apart rowCap boundary localSlots
    earlier fresh clear allowed

end
end WeakTotalColoring.Rainbow.BlockReplay

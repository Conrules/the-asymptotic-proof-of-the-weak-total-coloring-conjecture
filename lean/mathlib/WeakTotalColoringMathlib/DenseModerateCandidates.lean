import WeakTotalColoringMathlib.DenseModerateColumns

namespace WeakTotalColoring.DenseAssignments.ModerateLayout

open PointChoices
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [DecidableEq C] [DecidableEq U] [Fintype U]
variable {G : Graph V} {old : EdgeColoring G C}
variable (m : ModerateLayout U B V C) (earlier : Selection old)

def blockedRows (s : U → Option V) (u : U) : Finset V :=
  m.fixed (m.owner u) ∪ m.usedEndpoints old s (m.owner u)

def blockedHeads (s : U → Option V) (u : U) : Finset V :=
  m.blockedRows (old := old) s u ∪ m.occupied (m.owner u)

def candidates (s : U → Option V) (u : U) : Finset V :=
  if h : (m.plan old).Valid earlier s then
    (legalColumn old (m.blocks (m.owner u)) (m.rows (m.owner u)) (m.blockedRows (old := old) s u)
      (m.blockedHeads (old := old) s u) ((m.plan old).merge earlier h).colors.color (m.color u)).image Prod.fst
  else ∅

theorem candidates_card (s : U → Option V) (u : U) (valid : (m.plan old).Valid earlier s) :
    (rawColumn old (m.blocks (m.owner u)) (m.rows (m.owner u)) (m.color u)).card ≤
      (m.candidates earlier s u).card + (m.blockedRows (old := old) s u).card +
        (m.blockedHeads (old := old) s u).card +
        ∑ x ∈ G.vertices.toFinset.filter (fun x => x ∉ m.blocks (m.owner u) ∧
          ((m.plan old).merge earlier valid).colors.color x = some (m.color u)),
          (GraphFinsets.neighbors G x ∩ m.blocks (m.owner u)).card := by
  unfold candidates
  rw [dif_pos valid]
  have inj : Set.InjOn Prod.fst (legalColumn old (m.blocks (m.owner u)) (m.rows (m.owner u))
      (m.blockedRows (old := old) s u) (m.blockedHeads (old := old) s u)
      ((m.plan old).merge earlier valid).colors.color (m.color u) : Set (V×V)) :=
    (rawColumn_injOn_row old _ _ _).mono (fun _ h => (Finset.mem_filter.mp h).1)
  rw [Finset.card_image_of_injOn inj]
  exact legalColumn_card old _ _ _ _ _ _

/-- Each cell surviving the dynamic bans extends the actual coloring:
the source, head, and same-color exterior tests are checked together. -/
theorem valid_write_candidate (s : U → Option V) (u : U) (x : V)
    (valid : (m.plan old).Valid earlier s) (free : s u = none)
    (rowFresh : ∀ b y, y ∈ m.rows b → ¬earlier.Domain y)
    (colorFresh : ∀ v y, y ∈ m.blocks (m.owner v) → earlier.colors.color y ≠ some (m.color v))
    (headBan : ∀ b z, z ∈ m.blocks b → ∀ y, earlier.HasArc y z → z ∈ m.occupied b)
    (candidate : x ∈ m.candidates earlier s u) :
    (m.plan old).Valid earlier (setUnitColor s u x) := by
  let plan := m.plan old
  let joined := plan.merge earlier valid
  have candidate' := candidate
  rw [candidates,dif_pos valid] at candidate'
  obtain ⟨e,listed,source⟩ := Finset.mem_image.mp candidate'
  rcases e with ⟨r,z⟩
  change r=x at source
  subst r
  obtain ⟨raw,noRow,noHead,noOutside⟩ := Finset.mem_filter.mp listed
  obtain ⟨inside,cell⟩ := Finset.mem_filter.mp raw
  obtain ⟨row,head⟩ := Finset.mem_product.mp inside
  have notFixedRow : x ∉ m.fixed (m.owner u) := fun hx => noRow (Finset.mem_union_left _ hx)
  have notFixedHead : z ∉ m.fixed (m.owner u) :=
    fun hz => noHead (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have notOccupied : z ∉ m.occupied (m.owner u) := fun hz => noHead (Finset.mem_union_right _ hz)
  have admissible : m.permitted old u x := ⟨row,notFixedRow,z,head,notFixedHead,notOccupied,cell⟩
  have xIn : x ∈ m.blocks (m.owner u) := m.rowsInside _ row
  have clearColor (y : V) (edge : G.Adj y x) : joined.colors.color y ≠ some (m.color u) := by
    intro hit
    by_cases atBlock : y ∈ m.blocks (m.owner u)
    · rcases (plan.merge_color earlier valid y (m.color u)).mp hit with prior | added
      · exact colorFresh u y atBlock prior
      · obtain ⟨v,w,chosen,label⟩ := added
        have good := (valid.allowed v w chosen).1
        obtain ⟨rowEq,sameColor⟩ := (m.part_color good y (m.color u)).mp label
        have own : y ∈ m.blocks (m.owner v) := rowEq.symm ▸ m.rowsInside _ good.1
        have sameBlock : m.owner v = m.owner u := by
          by_contra different
          exact Finset.disjoint_left.mp (m.apart different) own atBlock
        have same : v=u := m.columns.unique (Prod.ext sameBlock sameColor)
        rw [same,free] at chosen
        cases chosen
    · exact noOutside ((mem_exteriorBlocks _ _ _ _).mpr ⟨xIn,y,atBlock,hit,G.adj_symm edge⟩)
  have nearClear (w : V) (found : w ∈ NarrowCells.endpoints old (m.pickedCell u x)) :
      w ∉ m.usedEndpoints old s (m.owner u) := by
    rw [m.endpoints_eq cell] at found
    have whereAt : w=x ∨ w=z := by simpa using found
    rcases whereAt with rfl | rfl
    · exact fun hit => noRow (Finset.mem_union_right _ hit)
    · exact fun hit => noHead (Finset.mem_union_left _ (Finset.mem_union_right _ hit))
  have withEarlier : earlier.Compatibility (m.part old u x) := {
    disjoint := by
      intro _ h₁ h₂
      obtain ⟨c,labeled⟩ := h₂
      obtain ⟨rfl,_⟩ := (m.part_color admissible _ c).mp labeled
      exact rowFresh _ _ row h₁
    adjacent := by
      intro y r c edge prior label
      obtain ⟨rfl,rfl⟩ := (m.part_color admissible r c).mp label
      exact clearColor y edge ((plan.merge_color earlier valid _ _).mpr (.inl prior))
    heads := by
      intro y r w oldArc newArc
      obtain ⟨rfl,oldCell⟩ := (m.part_arc admissible r w).mp newArc
      obtain rfl := old.headCell_unique_head cell oldCell
      exact notOccupied (headBan _ _ head _ oldArc) }
  apply plan.valid_write earlier valid u x admissible withEarlier
  intro v w ne previous
  have other := (valid.allowed v w previous).1
  have separate : Disjoint (NarrowCells.endpoints old (m.pickedCell v w))
      (NarrowCells.endpoints old (m.pickedCell u x)) := by
    by_cases same : m.owner v = m.owner u
    · apply Finset.disjoint_left.mpr
      intro y hPrior hNow
      exact nearClear y hNow (same ▸ m.subset_usedEndpoints previous hPrior)
    · exact (m.apart same).mono (m.endpoints_subset other) (m.endpoints_subset admissible)
  refine ⟨?_,separate⟩
  constructor
  · intro y prior next
    obtain ⟨c,prior⟩ := prior
    obtain ⟨d,next⟩ := next
    obtain ⟨yeq,_⟩ := (m.part_color other y c).mp prior
    obtain ⟨xeq,_⟩ := (m.part_color admissible y d).mp next
    have previousRow : y ∈ NarrowCells.endpoints old (m.pickedCell v w) :=
      (NarrowCells.mem_endpoints old _ y).mpr (.inl yeq)
    have newRow : y ∈ NarrowCells.endpoints old (m.pickedCell u x) :=
      (NarrowCells.mem_endpoints old _ y).mpr (.inl xeq)
    exact Finset.disjoint_left.mp separate previousRow newRow
  · intro a b c edge prior new
    obtain ⟨rfl,rfl⟩ := (m.part_color admissible b c).mp new
    exact clearColor a edge ((plan.merge_color earlier valid _ _).mpr (.inr ⟨v,w,previous,prior⟩))
  · intro a b z prevArc newArc
    obtain ⟨rfl,cell₁⟩ := (m.part_arc other a z).mp prevArc
    obtain ⟨rfl,cell₂⟩ := (m.part_arc admissible b z).mp newArc
    exact Finset.disjoint_left.mp separate
      ((NarrowCells.mem_endpoints old _ z).mpr (.inr ((NarrowCells.head_eq_some old _ z).mpr cell₁)))
      ((NarrowCells.mem_endpoints old _ z).mpr (.inr ((NarrowCells.head_eq_some old _ z).mpr cell₂)))

end
end WeakTotalColoring.DenseAssignments.ModerateLayout

import WeakTotalColoring.Basic
import WeakTotalColoringMathlib.DensePinnedCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {T : Finset V}

/-- A finite matching in the complement of the graph induced by a block. -/
structure Valid (G : Graph V) (T : Finset V) (pairs : Finset (V×V)) : Prop where
  inside : ∀ e ∈ pairs, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2 ∧ ¬G.Adj e.1 e.2
  disjoint : DisjointEnds pairs

def maximum (G : Graph V) (T : Finset V) (pairs : Finset (V×V)) : Prop :=
  Valid G T pairs ∧ ∀ other, Valid G T other → other.card ≤ pairs.card

def used (pairs : Finset (V×V)) : Finset V := pairs.biUnion (fun e => {e.1,e.2})

theorem mem_used (pairs : Finset (V×V)) (x : V) :
    x ∈ used pairs ↔ ∃ e ∈ pairs, IsEnd e x := by
  simp [used,Finset.mem_biUnion,IsEnd]

theorem used_subset {pairs : Finset (V×V)} (valid : Valid G T pairs) : used pairs ⊆ T := by
  intro x h
  obtain ⟨e,he,here | here⟩ := (mem_used _ _).mp h
  · exact here.symm ▸ (valid.inside e he).1
  · exact here.symm ▸ (valid.inside e he).2.1

theorem used_card {pairs : Finset (V×V)} (valid : Valid G T pairs) : (used pairs).card = 2*pairs.card := by
  unfold used
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _ ∈ pairs, 2 := Finset.sum_congr rfl fun e he => Finset.card_pair (valid.inside e he).2.2.1
      _ = _ := by simp [Nat.mul_comm]
  · intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply different
    apply valid.disjoint e he f hf x <;> simp_all [IsEnd]

omit [DecidableEq V] in
theorem exists_maximum (G : Graph V) (T : Finset V) : ∃ pairs, maximum G T pairs := by
  let all := (T ×ˢ T).powerset.filter (Valid G T)
  have empty : Valid G T ∅ := ⟨by simp, by simp [DisjointEnds]⟩
  have nonempty : all.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp,empty⟩⟩
  obtain ⟨pairs, found, greatest⟩ := Finset.exists_max_image all Finset.card nonempty
  refine ⟨pairs, (Finset.mem_filter.mp found).2, ?_⟩
  intro other legal
  have included : other ⊆ T ×ˢ T := by
    intro e he
    exact Finset.mem_product.mpr ⟨(legal.inside e he).1,(legal.inside e he).2.1⟩
  exact greatest other (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr included,legal⟩)

omit [DecidableEq V] in
theorem Valid.restrict {pairs other : Finset (V×V)} (valid : Valid G T pairs) (included : other ⊆ pairs) :
    Valid G T other where
  inside e h := valid.inside e (included h)
  disjoint e he f hf v hvE hvF := valid.disjoint e (included he) f (included hf) v hvE hvF

theorem Valid.extend {pairs : Finset (V×V)} (valid : Valid G T pairs) (x y : V)
    (xBlock : x ∈ T) (yBlock : y ∈ T) (different : x ≠ y) (nonedge : ¬ G.Adj x y)
    (xFree : x ∉ used pairs) (yFree : y ∉ used pairs) :
    Valid G T (insert (x,y) pairs) := by
  have separate (e : V×V) (inside : e ∈ pairs) (v : V)
      (atNew : IsEnd (x,y) v) (atOld : IsEnd e v) : False := by
    rcases atNew with rfl | rfl
    · exact xFree ((mem_used _ _).mpr ⟨e,inside,atOld⟩)
    · exact yFree ((mem_used _ _).mpr ⟨e,inside,atOld⟩)
  constructor
  · intro e here
    rcases Finset.mem_insert.mp here with rfl | prior
    · exact ⟨xBlock,yBlock,different,nonedge⟩
    · exact valid.inside e prior
  · intro e he f hf v hx hy
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hf with rfl | hf
    · rfl
    · exact False.elim (separate f hf v hx hy)
    · exact False.elim (separate e he v hy hx)
    · exact valid.disjoint e he f hf v hx hy

theorem not_used_sdiff {pairs : Finset (V×V)} (valid : Valid G T pairs)
    {e : V×V} (inPairs : e ∈ pairs) (v : V) (atEnd : IsEnd e v) :
    v ∉ used (pairs.erase e) := by
  intro h
  obtain ⟨f,hf,other⟩ := (mem_used _ _).mp h
  obtain ⟨distinct, atF⟩ := Finset.mem_erase.mp hf
  exact distinct (valid.disjoint f atF e inPairs v other atEnd)

theorem unmatched_clique {pairs : Finset (V×V)} (best : maximum G T pairs)
    {x y : V} (xBlock : x ∈ T) (yBlock : y ∈ T) (different : x ≠ y)
    (xFree : x ∉ used pairs) (yFree : y ∉ used pairs) : G.Adj x y := by
  by_contra nonedge
  have ext := best.1.extend x y xBlock yBlock different nonedge xFree yFree
  have larger := best.2 _ ext
  have new : (x,y) ∉ pairs := fun h => xFree ((mem_used _ _).mpr ⟨(x,y),h,.inl rfl⟩)
  rw [Finset.card_insert_of_notMem new] at larger
  omega

theorem no_length_three_augmentation {pairs : Finset (V×V)} (best : maximum G T pairs)
    {e : V×V} (inPairs : e ∈ pairs) {x y : V} (xBlock : x ∈ T) (yBlock : y ∈ T)
    (xFree : x ∉ used pairs) (yFree : y ∉ used pairs)
    (first : ¬G.Adj x e.1) (other : ¬G.Adj y e.2) : x = y := by
  by_contra distinct
  have reversed : y ≠ x := fun eq => distinct eq.symm
  let short := pairs.erase e
  have legal := best.1.restrict (other := short) (Finset.erase_subset _ _)
  have eInfo := best.1.inside e inPairs
  have e1Used : e.1 ∈ used pairs := (mem_used _ _).mpr ⟨e,inPairs,.inl rfl⟩
  have e2Used : e.2 ∈ used pairs := (mem_used _ _).mpr ⟨e,inPairs,.inr rfl⟩
  have xNe : x ≠ e.1 := fun eq => xFree (eq.symm ▸ e1Used)
  have yNe : y ≠ e.2 := fun eq => yFree (eq.symm ▸ e2Used)
  have yNeFirst : y ≠ e.1 := fun eq => yFree (eq.symm ▸ e1Used)
  have shortFree {z : V} (openBefore : z ∉ used pairs) : z ∉ used short := by
    intro hz
    obtain ⟨f, hf, atF⟩ := (mem_used _ _).mp hz
    exact openBefore ((mem_used _ _).mpr ⟨f,Finset.mem_of_mem_erase hf,atF⟩)
  have moreFree {z : V} (free : z ∉ used short) (ne : z ≠ x) (ne' : z ≠ e.1) :
      z ∉ used (insert (x,e.1) short) := by
    intro hz
    obtain ⟨f, hf, atF⟩ := (mem_used _ _).mp hz
    rcases Finset.mem_insert.mp hf with rfl | existing
    · exact atF.elim ne ne'
    · exact free ((mem_used _ _).mpr ⟨f,existing,atF⟩)
  have one := legal.extend x e.1 xBlock eInfo.1 xNe first (shortFree xFree)
    (not_used_sdiff best.1 inPairs e.1 (.inl rfl))
  have two := one.extend y e.2 yBlock eInfo.2.1 yNe other
    (moreFree (shortFree yFree) reversed yNeFirst)
    (moreFree (not_used_sdiff best.1 inPairs e.2 (.inr rfl))
      (fun eq => xFree (eq ▸ e2Used)) eInfo.2.2.1.symm)
  have fresh1 : (x,e.1) ∉ short := fun hit =>
    (shortFree xFree) ((mem_used _ _).mpr ⟨(x,e.1),hit,.inl rfl⟩)
  have fresh2 : (y,e.2) ∉ insert (x,e.1) short := fun hit =>
    (moreFree (shortFree yFree) reversed yNeFirst) ((mem_used _ _).mpr ⟨(y,e.2),hit,.inl rfl⟩)
  have larger := best.2 _ two
  rw [Finset.card_insert_of_notMem fresh2, Finset.card_insert_of_notMem fresh1] at larger
  change (pairs.erase e).card + 1 + 1 ≤ pairs.card at larger
  have count := Finset.card_erase_add_one inPairs
  omega

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

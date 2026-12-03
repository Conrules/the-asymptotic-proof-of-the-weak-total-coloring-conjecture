import WeakTotalColoringMathlib.DenseUnitFootprints
import WeakTotalColoringMathlib.EntropyDyadicBins
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.DenseAssignments

open EntropyReplay GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [Fintype C] [Fintype U] [Fintype B]
variable (G : Graph V) (blocks : B → Finset V) (missing : V → C)
variable (light : B → V → Prop) (layout : UnitLayout U V)

def unitNeighbors (v : U) : Finset V := (layout.sources v).biUnion (neighbors G)

def touchedBlocks (v : U) : Finset B :=
  Finset.univ.filter fun b => (blocks b ∩ unitNeighbors G layout v).Nonempty

omit [Fintype U] in
theorem touchedBlocks_card_le (v : U) (D : Nat) (degree : ∀ x, G.degree x ≤ D)
    (disjoint : ∀ {b c}, b ≠ c → Disjoint (blocks b) (blocks c)) :
    (touchedBlocks G blocks layout v).card ≤ 2*D := by
  let labels := touchedBlocks G blocks layout v
  have witness (b : ↥labels) : (blocks b ∩ unitNeighbors G layout v).Nonempty :=
    (Finset.mem_filter.mp b.2).2
  let representative (b : ↥labels) := (witness b).choose
  have found (b : ↥labels) : representative b ∈ blocks b ∩ unitNeighbors G layout v := (witness b).choose_spec
  have injective : Function.Injective representative := by
    intro b c same
    apply Subtype.ext
    by_contra different
    have atB := (Finset.mem_inter.mp (found b)).1
    have atC := (Finset.mem_inter.mp (found c)).1
    exact (Finset.disjoint_left.mp (disjoint different)) atB (same.symm ▸ atC)
  have all : labels.attach.image representative ⊆ unitNeighbors G layout v :=
    Finset.image_subset_iff.mpr fun b _ => (Finset.mem_inter.mp (found b)).2
  calc
    _ = (labels.attach.image representative).card := by
      rw [Finset.card_image_of_injective _ injective, Finset.card_attach]
    _ ≤ (unitNeighbors G layout v).card := Finset.card_le_card all
    _ ≤ ∑ x ∈ layout.sources v, (neighbors G x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ layout.sources v, D := Finset.sum_le_sum fun x _ => (neighbors_card G x).trans_le (degree x)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right D (layout.sourceCap v)

omit [Fintype C] [Fintype U] in
theorem unitWeight_zero_of_untouched (t : UnitTest B C) (m : UnitMark U C)
    (outside : t.elim Prod.fst id ∉ touchedBlocks G blocks layout m.1) :
    unitWeight G blocks missing light layout t m = 0 := by
  let b := t.elim Prod.fst id
  have noNeighbors (x : V) (hx : x ∈ layout.sources m.1) : neighbors G x ∩ blocks b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y yBoth
    have yNear : y ∈ unitNeighbors G layout m.1 :=
      Finset.mem_biUnion.mpr ⟨x,hx,(Finset.mem_inter.mp yBoth).1⟩
    have together : (blocks b ∩ unitNeighbors G layout m.1).Nonempty :=
      ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp yBoth).2,yNear⟩⟩
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,together⟩)
  cases t with
  | inl pair =>
    obtain ⟨g,c⟩ := pair
    have z : (∑ x ∈ layout.sources m.1, if light g x then exteriorWeight G (blocks g) x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have empty := noNeighbors x hx
      change neighbors G x ∩ blocks g = ∅ at empty
      simp [exteriorWeight,empty]
    change (if m.2=c then ∑ x ∈ layout.sources m.1, if light g x then exteriorWeight G (blocks g) x else 0
      else 0) = 0
    rw [z]
    split <;> rfl
  | inr b =>
    change (∑ x ∈ layout.sources m.1,
      if x ∉ blocks b then (insideMissingRow G missing (blocks b) x m.2).card else 0) = 0
    apply Finset.sum_eq_zero
    intro x hx
    have empty := noNeighbors x hx
    change neighbors G x ∩ blocks b = ∅ at empty
    simp [insideMissingRow,empty]

def ownedUnitMarks (v : U) (t : UnitTest B C) : Finset (UnitMark U C) :=
  (allUnitMarks G blocks missing light layout t).filter fun m => m.1 = v

omit [Fintype B] in
private theorem sum_freshMarks_eq (W : Nat) (v : U) (t : UnitTest B C) :
    (∑ b : DyadicBin W, (freshMarks Prod.fst
      (marksInBin (allUnitMarks G blocks missing light layout) (unitWeight G blocks missing light layout))
      v (t,b)).card) = (ownedUnitMarks G blocks missing light layout v t).card := by
  let marks := ownedUnitMarks G blocks missing light layout v t
  let atBin := fun m => dyadicBin W (unitWeight G blocks missing light layout t m)
  have partition := Finset.card_eq_sum_card_fiberwise (f := atBin) (s := marks) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [partition]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext m
  simp [freshMarks,marksInBin,ownedUnitMarks,marks,atBin,and_assoc,and_comm]

theorem ownedMarks_footprint_card_le (v : U) (b : B) (c : C) :
    (ownedUnitMarks G blocks missing light layout v (.inl (b,c))).card ≤
      if b ∈ touchedBlocks G blocks layout v then 1 else 0 := by
  let owned := ownedUnitMarks G blocks missing light layout v (.inl (b,c))
  by_cases touched : b ∈ touchedBlocks G blocks layout v
  · rw [if_pos touched]
    have included : owned ⊆ ({(v,c)} : Finset (U×C)) := by
      intro m atMark
      obtain ⟨possible, owner⟩ := Finset.mem_filter.mp atMark
      have positive := (Finset.mem_filter.mp possible).2
      have label : m.2 = c := by
        by_contra other
        simp [unitWeight, other] at positive
      exact Finset.mem_singleton.mpr (Prod.ext owner label)
    exact (Finset.card_le_card included).trans_eq (Finset.card_singleton _)
  · rw [if_neg touched]
    have none : owned = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m atMark
      obtain ⟨possible, owner⟩ := Finset.mem_filter.mp atMark
      have positive := (Finset.mem_filter.mp possible).2
      have outside : (Sum.inl (b,c) : UnitTest B C).elim Prod.fst id ∉ touchedBlocks G blocks layout m.1 := by
        rwa [owner]
      exact (Nat.ne_of_gt positive) (unitWeight_zero_of_untouched G blocks missing light layout _ m outside)
    exact Nat.le_of_eq (congrArg Finset.card none)

theorem ownedMarks_missing_card_le (v : U) (b : B) :
    (ownedUnitMarks G blocks missing light layout v (.inr b)).card ≤
      if b ∈ touchedBlocks G blocks layout v then Fintype.card C else 0 := by
  let owned := ownedUnitMarks G blocks missing light layout v (.inr b)
  by_cases touched : b ∈ touchedBlocks G blocks layout v
  · rw [if_pos touched]
    have injective : Set.InjOn Prod.snd (owned : Set (U×C)) := by
      intro m hm e he eq
      exact Prod.ext ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp he).2.symm) eq
    exact (Finset.card_image_of_injOn injective).ge.trans
      ((Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ)
  · rw [if_neg touched]
    have none : owned = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m atMark
      obtain ⟨possible, owner⟩ := Finset.mem_filter.mp atMark
      have positive := (Finset.mem_filter.mp possible).2
      have outside : (Sum.inr b : UnitTest B C).elim Prod.fst id ∉ touchedBlocks G blocks layout m.1 := by
        rwa [owner]
      exact (Nat.ne_of_gt positive) (unitWeight_zero_of_untouched G blocks missing light layout _ m outside)
    exact Nat.le_of_eq (congrArg Finset.card none)

/-- A source unit contributes marks to at most (2D) touched blocks.
Each block contributes at most one footprint mark per color and at most
one missing-score mark per color. The exact count is unchanged by binning. -/
theorem unitCatalogue_local_bound (W D : Nat) (degree : ∀ x, G.degree x ≤ D)
    (disjoint : ∀ {b c}, b ≠ c → Disjoint (blocks b) (blocks c)) (v : U) :
    (∑ key : UnitTest B C × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (allUnitMarks G blocks missing light layout) (unitWeight G blocks missing light layout)) v key).card)
        ≤ 4*D*Fintype.card C := by
  classical
  let touched := touchedBlocks G blocks layout v
  let palette := Fintype.card C
  rw [Fintype.sum_prod_type]
  simp only [sum_freshMarks_eq]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have left : (∑ b : B, ∑ c : C, (ownedUnitMarks G blocks missing light layout v (.inl (b,c))).card) ≤
      touched.card*palette := by
    calc
      _ ≤ ∑ b : B, ∑ _ : C, (if b ∈ touched then 1 else 0 : Nat) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          ownedMarks_footprint_card_le G blocks missing light layout v b c
      _ = ∑ b : B, (if b ∈ touched then palette else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases included : b ∈ touched <;> simp [included,palette]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp
  have right : (∑ b : B, (ownedUnitMarks G blocks missing light layout v (.inr b)).card) ≤
      touched.card*palette := by
    calc
      _ ≤ ∑ b : B, if b ∈ touched then palette else 0 := Finset.sum_le_sum fun b _ =>
        ownedMarks_missing_card_le G blocks missing light layout v b
      _ = _ := by rw [← Finset.sum_filter]; simp
  have cap := Nat.mul_le_mul_right palette (touchedBlocks_card_le G blocks layout v D degree disjoint)
  calc
    _ ≤ touched.card*palette + touched.card*palette := Nat.add_le_add left right
    _ ≤ (2*D)*palette+(2*D)*palette := Nat.add_le_add cap cap
    _ = _ := by ring

end
end WeakTotalColoring.DenseAssignments

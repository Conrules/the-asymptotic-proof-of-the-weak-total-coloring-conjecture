import WeakTotalColoringMathlib.DenseColumnFootprints
import WeakTotalColoringMathlib.EntropyDyadicBins

namespace WeakTotalColoring.DenseAssignments

open EntropyReplay GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [Fintype V] [Fintype C] [Fintype B] [Fintype U]
variable (G : Graph V) (blocks : B → Finset V) (missing : V → C)
variable (light : B → V → Prop) (layout : ColumnLayout U B C)

local notation "weight" => columnWeight G blocks missing light layout

private def testKind : UnitTest B C → Bool
  | .inl _ => false
  | .inr _ => true

omit [Fintype V] [Fintype C] [Fintype B] [Fintype U] in
private theorem owner_room (t : UnitTest B C) (u : U) {x : V} (positive : 0 < weight t (u,x)) :
    x ∈ blocks (layout.owner u) := by
  by_contra outside
  simp [columnWeight, outside] at positive

private theorem column_mark_neighbor (t : UnitTest B C) (u : U) {x : V} (positive : 0 < weight t (u,x)) :
    ∃ y, y ∈ neighbors G x ∧ y ∈ blocks (t.elim Prod.fst id) := by
  have own := owner_room G blocks missing light layout t u positive
  by_contra absent
  have empty : neighbors G x ∩ blocks (t.elim Prod.fst id) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hit
    exact absent ⟨y,Finset.mem_inter.mp hit⟩
  cases t with
  | inl pair =>
    obtain ⟨b,c⟩ := pair
    change neighbors G x ∩ blocks b = ∅ at empty
    have extZero : exteriorWeight G (blocks b) x = 0 := by simp [exteriorWeight, empty]
    simp [columnWeight, own, extZero] at positive
  | inr b =>
    change neighbors G x ∩ blocks b = ∅ at empty
    simp [columnWeight, own, insideMissingRow, empty] at positive

private theorem mark_label (b : B) (c : C) (u : U) (x : V)
    (positive : 0 < weight (.inl (b,c)) (u,x)) : layout.label u = c := by
  have own := owner_room G blocks missing light layout (.inl (b,c)) u positive
  by_contra different
  simp [columnWeight, own, different] at positive

private theorem test_eq_of_same_block_kind {t t' : UnitTest B C} (u : U) (x : V)
    (first : 0 < weight t (u,x)) (second : 0 < weight t' (u,x))
    (same : t.elim Prod.fst id = t'.elim Prod.fst id) (kind : testKind t = testKind t') : t = t' := by
  rcases t with ⟨b,c⟩ | b <;> rcases t' with ⟨b',c'⟩ | b'
  · exact congrArg Sum.inl (Prod.ext same
      ((mark_label G blocks missing light layout b c u x first).symm.trans
        (mark_label G blocks missing light layout b' c' u x second)))
  · cases kind
  · cases kind
  · exact congrArg Sum.inr same

private def ownedMarks (u : U) (t : UnitTest B C) : Finset (U×V) :=
  (optionMarks weight t).filter (fun m => m.1 = u)

omit [Fintype C] [Fintype B] in
private theorem bins_count (W : Nat) (u : U) (t : UnitTest B C) :
    (∑ b : DyadicBin W, (freshMarks Prod.fst (marksInBin (optionMarks weight) weight) u (t,b)).card) =
      (ownedMarks G blocks missing light layout u t).card := by
  let O := ownedMarks G blocks missing light layout u t
  let atBin := fun m => dyadicBin W (weight t m)
  have partition := Finset.card_eq_sum_card_fiberwise (f := atBin) (s := O) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [partition]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext m
  simp [freshMarks, marksInBin, ownedMarks, O, atBin, and_assoc, and_comm]

/-- Each moderate source row contributes at most two tests per
neighbor. This bounds the local catalogue independently of the
number of blocks, colors, or vertices in the ambient graph. -/
theorem moderate_local_catalogue_bound (W D : Nat) (degree : ∀ x, G.degree x ≤ D)
    (disjoint : ∀ ⦃b c⦄, b ≠ c → Disjoint (blocks b) (blocks c)) (u : U) :
    (∑ key : UnitTest B C × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (optionMarks weight) weight) u key).card) ≤
      (blocks (layout.owner u)).card*(2*D) := by
  rw [Fintype.sum_prod_type]
  simp only [bins_count]
  let marks := (Finset.univ : Finset (UnitTest B C)).sigma (ownedMarks G blocks missing light layout u)
  let places := (blocks (layout.owner u)).sigma (fun x => neighbors G x ×ˢ (Finset.univ : Finset Bool))
  have info (m : ↥marks) : m.val.2.1 = u ∧ 0 < weight m.val.1 (u,m.val.2.2) := by
    have listed := (Finset.mem_sigma.mp m.property).2
    obtain ⟨good,owner⟩ := Finset.mem_filter.mp listed
    have positive := (Finset.mem_filter.mp good).2
    change m.val.2.1 = u at owner
    have pair : m.val.2 = (u,m.val.2.2) := Prod.ext owner rfl
    exact ⟨owner,pair ▸ positive⟩
  let pick (m : ↥marks) := (column_mark_neighbor G blocks missing light layout m.val.1 u (info m).2).choose
  have found (m : ↥marks) : pick m ∈ neighbors G m.val.2.2 ∧ pick m ∈ blocks (m.val.1.elim Prod.fst id) :=
    (column_mark_neighbor G blocks missing light layout m.val.1 u (info m).2).choose_spec
  let encode (m : ↥marks) : Σ _ : V, V×Bool :=
    ⟨m.val.2.2, pick m, testKind m.val.1⟩
  have injective : Function.Injective encode := by
    intro m n equal
    have xEq : m.val.2.2 = n.val.2.2 := congrArg Sigma.fst equal
    have yEq : pick m = pick n := congrArg (fun p : Σ _ : V, V×Bool => p.2.1) equal
    have kind : testKind m.val.1 = testKind n.val.1 := congrArg (fun p : Σ _ : V, V×Bool => p.2.2) equal
    have bEq : m.val.1.elim Prod.fst id = n.val.1.elim Prod.fst id := by
      by_contra ne
      exact Finset.disjoint_left.mp (disjoint ne) (found m).2 (yEq.symm ▸ (found n).2)
    have nPositive : 0 < weight n.val.1 (u,m.val.2.2) := xEq.symm ▸ (info n).2
    have tEq := test_eq_of_same_block_kind G blocks missing light layout u m.val.2.2 (info m).2 nPositive bEq kind
    apply Subtype.ext
    exact Sigma.ext tEq (heq_of_eq (Prod.ext ((info m).1.trans (info n).1.symm) xEq))
  have contained : marks.attach.image encode ⊆ places := by
    intro p hp
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_sigma.mpr ⟨owner_room G blocks missing light layout m.val.1 u (info m).2,?_⟩
    exact Finset.mem_product.mpr ⟨(found m).1,Finset.mem_univ _⟩
  rw [← Finset.card_sigma]
  change marks.card ≤ _
  calc
    _ = (marks.attach.image encode).card := by rw [Finset.card_image_of_injective _ injective, Finset.card_attach]
    _ ≤ places.card := Finset.card_le_card contained
    _ = ∑ x ∈ blocks (layout.owner u), (neighbors G x).card*2 := by
      simp [places, Finset.card_sigma, Finset.card_product]
    _ ≤ ∑ _ ∈ blocks (layout.owner u), D*2 :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_right 2 ((neighbors_card G x).trans_le (degree x)))
    _ = _ := by simp [Nat.mul_comm]

end
end WeakTotalColoring.DenseAssignments

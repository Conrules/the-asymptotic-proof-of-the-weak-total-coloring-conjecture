import WeakTotalColoringMathlib.RainbowBlockReplay
import WeakTotalColoringMathlib.DenseUnitFootprints

namespace WeakTotalColoring.Rainbow.BlockReplay

open EntropyReplay DenseAssignments
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [DecidableEq V]
variable (G : Graph V) (blocks rows : B → Finset V)

def markWeight (test : B×C) (mark : Mark B V C) : Nat :=
  if mark.2.1 ∈ rows mark.1 ∧ mark.2.2 = test.2 then exteriorWeight G (blocks test.1) mark.2.1 else 0

variable [Fintype B] [Fintype C] [Fintype V]

def marks (test : B×C) : Finset (Mark B V C) :=
  Finset.univ.filter (fun m => 0 < markWeight G blocks rows test m)

def contributor (test : B×C) (b : B) (entry : Entry (Value V C) (Mark B V C)) :
    Option (Mark B V C) :=
  if h : ∃ x, entry.identifiedBy (b,x,test.2) ∧ entry.value x = some test.2 ∧
      0 < markWeight G blocks rows test (b,x,test.2) then
    some (b,h.choose,test.2)
  else none

theorem contributor_spec (t : B×C) (b : B) (e : Entry (Value V C) (Mark B V C)) (m : Mark B V C)
    (found : contributor G blocks rows t b e = some m) :
    m.1 = b ∧ e.identifiedBy m ∧ m ∈ marks G blocks rows t := by
  unfold contributor at found
  split at found
  · rename_i good
    obtain rfl := Option.some.inj found
    exact ⟨rfl,good.choose_spec.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,good.choose_spec.2.2⟩⟩
  · cases found

def footprint (s : B → Option (Value V C)) (t : B×C) : Nat :=
  ∑ b : B, (s b).elim 0 (fun value => ∑ x ∈ rows b,
    if value x = some t.2 then exteriorWeight G (blocks t.1) x else 0)

def distinctLabels (value : Value V C) : Prop :=
  ∀ x y c, value x = some c → value y = some c → x = y

omit [Fintype C] in
theorem footprint_eq_weightedScore (s : State B V C) (recognized : marksRecognized s)
    (different : ∀ b v, values s b = some v → distinctLabels v) (t : B×C) :
    footprint G blocks rows (values s) t =
      weightedScore (contributor G blocks rows) (markWeight G blocks rows) s t := by
  apply Finset.sum_congr rfl
  intro b _
  cases hasEntry : s b with
  | none => simp [values,hasEntry,scoreTerm,assignedMark]
  | some e =>
    have unique := different b e.value (by simp [values,hasEntry])
    let holds (x : V) := e.identifiedBy (b,x,t.2) ∧ e.value x = some t.2 ∧
      0 < markWeight G blocks rows t (b,x,t.2)
    change (values s b).elim 0 _ = scoreTerm (contributor G blocks rows) (markWeight G blocks rows) s t b
    rw [show values s b = some e.value by simp [values,hasEntry]]
    simp only [Option.elim,scoreTerm,assignedMark,hasEntry,Option.bind_some]
    by_cases h : ∃ x, holds x
    · let x := h.choose
      have good : holds x := h.choose_spec
      have included : x ∈ rows b := by
        by_contra absent
        have positive := good.2.2
        simp [markWeight,absent] at positive
      have outcome : contributor G blocks rows t b e = some (b,x,t.2) := dif_pos h
      rw [outcome]
      rw [Finset.sum_eq_single x]
      · simp [markWeight,included,good.2.1]
      · intro y hy ne
        have wrong : e.value y ≠ some t.2 := fun yes => ne (unique y x _ yes good.2.1)
        simp [wrong]
      · exact fun never => False.elim (never included)
    · have outcome : contributor G blocks rows t b e = none := dif_neg h
      rw [outcome]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases color : e.value x = some t.2
      · have zero : markWeight G blocks rows t (b,x,t.2) = 0 := by
          by_contra nonzero
          exact h ⟨x,recognized b e hasEntry x t.2 color,color,Nat.pos_of_ne_zero nonzero⟩
        simpa [markWeight,hx,color] using zero
      · simp [color]

theorem total_markWeight_le_boundary
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (rows b) (rows d)) (t : B×C) :
    (∑ m ∈ marks G blocks rows t, markWeight G blocks rows t m) ≤
      ∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks t.1) x := by
  let weight := markWeight G blocks rows t
  have allMarks : (∑ m ∈ marks G blocks rows t, weight m) = ∑ m, weight m := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m _ absent
    by_contra nonzero
    exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero nonzero⟩)
  rw [allMarks,Fintype.sum_prod_type]
  have sumRows (b : B) : (∑ m : V×C, weight (b,m)) = ∑ x ∈ rows b, exteriorWeight G (blocks t.1) x := by
    rw [Fintype.sum_prod_type]
    have sumColor (x : V) : (∑ c : C, weight (b,x,c)) =
        if x ∈ rows b then exteriorWeight G (blocks t.1) x else 0 := by
      by_cases atRows : x ∈ rows b <;> simp [weight,markWeight,atRows]
    simp_rw [sumColor]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp) (by intro x _; rfl)
  simp_rw [sumRows]
  have disjoint : (↑(Finset.univ : Finset B) : Set B).PairwiseDisjoint rows :=
    fun _ _ _ _ ne => apart ne
  rw [← Finset.sum_biUnion disjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (fun x _ => List.mem_toFinset.mpr (G.mem_vertices x))
  exact fun _ _ _ => Nat.zero_le _

end
end WeakTotalColoring.Rainbow.BlockReplay

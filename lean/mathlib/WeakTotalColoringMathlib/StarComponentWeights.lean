import WeakTotalColoringMathlib.StarPieceWeights
import WeakTotalColoring.Options
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod

namespace WeakTotalColoring.StarSegmentation

open scoped BigOperators Classical
open OrderedLeaves

def componentSuccessor {n : Nat} (cyclic : Bool) (i : Fin n) : Option (Fin n) :=
  if cyclic then some (cycleNext i) else pathSuccessor i

theorem componentSuccessor_injective {n : Nat} (cyclic : Bool) {i j z : Fin n}
    (a : componentSuccessor cyclic i = some z) (b : componentSuccessor cyclic j = some z) : i = j := by
  cases cyclic
  · have h₁ := (pathSuccessor_eq_some i z).mp a
    have h₂ := (pathSuccessor_eq_some j z).mp b
    exact Fin.ext (by omega)
  · exact cycleNext_injective (Option.some.inj (a.trans b.symm))

def componentPieces (n L : Nat) (cyclic : Bool) (draw : Fin n × Fin L) : Finset (List (Fin n)) :=
  if cyclic then cyclePieceLists draw.1 draw.2 else pathPieceLists n L draw.2

def componentLaw (n L : Nat) (n0 : 0 < n) (L0 : 0 < L) : FiniteProbability (Fin n × Fin L) :=
  (FiniteProbability.uniformFin n n0).product (FiniteProbability.uniformFin L L0)

theorem componentPieces_one_leaf {n L : Nat} (cyclic : Bool) (draw : Fin n × Fin L) (i : Fin n) :
    ∃! xs, xs ∈ componentPieces n L cyclic draw ∧ i ∈ xs := by
  cases cyclic
  · exact pathPieceLists_unique draw.2 i
  · exact cyclePieceLists_unique draw.1 draw.2 i

theorem componentPieces_bounded {n L : Nat} (cyclic : Bool) (draw : Fin n × Fin L) {xs : List (Fin n)}
    (valid : xs ∈ componentPieces n L cyclic draw) : xs.length ≤ L := by
  cases cyclic
  · exact pathPieceLists_length draw.2 xs valid
  · exact cyclePieceLists_length draw.1 draw.2 xs valid

theorem componentPieces_chain {n L : Nat} (cyclic : Bool) (draw : Fin n × Fin L) {xs : List (Fin n)}
    (valid : xs ∈ componentPieces n L cyclic draw) : IsArcChain (componentSuccessor cyclic) xs := by
  cases cyclic
  · exact pathPieceLists_chain draw.2 xs valid
  · exact cyclePieceLists_chain draw.1 draw.2 xs valid

private theorem intervalLeaves_nodup {n : Nat} (I : LeafInterval n) :
    (intervalLeaves I).Nodup := List.nodup_ofFn_ofInjective (fun _ _ same => I.index_injective same)

theorem componentPieces_distinct {n L : Nat} (cyclic : Bool) (draw : Fin n × Fin L) {xs : List (Fin n)}
    (valid : xs ∈ componentPieces n L cyclic draw) : xs.Nodup ∧ 0 < xs.length := by
  cases cyclic
  · obtain ⟨nonempty, j, _, rfl⟩ := (mem_pathPieceLists draw.2 xs).mp valid
    exact ⟨intervalLeaves_nodup _, List.length_pos_iff.mpr nonempty⟩
  · by_cases short : n ≤ L
    · have eq : xs = List.finRange n := by simpa [componentPieces, cyclePieceLists, short] using valid
      rw [eq, List.length_finRange]
      exact ⟨List.nodup_finRange _, draw.1.pos⟩
    · obtain ⟨ys, before, rfl⟩ : ∃ ys ∈ pathPieceLists n L draw.2, ys.map (restoreIndex draw.1) = xs := by
        simpa [componentPieces, cyclePieceLists, short] using valid
      obtain ⟨nonempty, j, _, rfl⟩ := (mem_pathPieceLists draw.2 ys).mp before
      rw [List.length_map]
      exact ⟨(intervalLeaves_nodup _).map (restoreIndex_injective draw.1), List.length_pos_iff.mpr nonempty⟩

theorem component_piece_count {n L : Nat} (cyclic : Bool) (i : Fin n) :
    ((pieceFamily (componentPieces n L cyclic)).filter (fun xs => i ∈ xs)).card ≤ L^2 := by
  apply segment_count_containing_le (componentSuccessor cyclic) (componentSuccessor_injective cyclic)
  · intro xs hx
    obtain ⟨draw, yes⟩ := (mem_pieceFamily _ _).mp hx
    exact componentPieces_bounded cyclic draw yes
  · intro xs hx
    obtain ⟨draw, yes⟩ := (mem_pieceFamily _ _).mp hx
    exact componentPieces_chain cyclic draw yes

theorem component_occupancy {n L : Nat} (n0 : 0 < n) (L0 : 0 < L) (cyclic : Bool) (i : Fin n) (a : Rat) :
    (∑ xs ∈ (pieceFamily (componentPieces n L cyclic)).filter (fun xs => i ∈ xs),
      pieceWeight (componentLaw n L n0 L0) (componentPieces n L cyclic) a xs) = a :=
  pieceWeight_occupancy _ _ _ _ (fun draw => componentPieces_one_leaf cyclic draw i)

private theorem cut_mass_upper {n L : Nat} (L0 : 0 < L) (arc : Fin (n-1)) :
    (componentLaw n L (by have := arc.isLt; omega) L0).mass (fun draw => pathCut n L draw.2 arc) ≤ 2/(L : Rat) := by
  unfold componentLaw
  rw [FiniteProbability.mass_product]
  change (FiniteProbability.uniformFin n _).expectation
    (fun _ => (FiniteProbability.uniformFin L L0).mass (fun x => pathCut n L x arc)) ≤ _
  rw [FiniteProbability.expectation_const]
  exact (pathCut_mass_le_one_div n L L0 arc).trans (div_le_div_of_nonneg_right (by decide) (by positivity))

theorem component_arc_weight_bounds {n L : Nat} (n0 : 0 < n) (L0 : 0 < L) (cyclic : Bool)
    {i j : Fin n} (arc : componentSuccessor cyclic i = some j) {a : Rat} (a0 : 0 ≤ a) :
    a*(1-2/(L : Rat)) ≤
      (∑ xs ∈ (pieceFamily (componentPieces n L cyclic)).filter (fun xs => i ∈ xs ∧ j ∈ xs),
        pieceWeight (componentLaw n L n0 L0) (componentPieces n L cyclic) a xs) ∧
      (∑ xs ∈ (pieceFamily (componentPieces n L cyclic)).filter (fun xs => i ∈ xs ∧ j ∈ xs),
        pieceWeight (componentLaw n L n0 L0) (componentPieces n L cyclic) a xs) ≤ a := by
  let P := componentLaw n L n0 L0
  let pieces := componentPieces n L cyclic
  have same := pieceWeight_sum_of_at_most_one P pieces a (fun xs => i ∈ xs ∧ j ∈ xs) (by
    intro draw s t hs ht si ti
    obtain ⟨_, _, unique⟩ := componentPieces_one_leaf cyclic draw i
    exact (unique s ⟨hs, si.1⟩).trans (unique t ⟨ht, ti.1⟩).symm)
  change a*(1-2/(L : Rat)) ≤ _ ∧ _ ≤ a
  rw [same]
  constructor
  · apply mul_le_mul_of_nonneg_left _ a0
    cases cyclic
    · have jVal : j.val = i.val+1 := (pathSuccessor_eq_some i j).mp arc
      let edge : Fin (n-1) := ⟨i.val, by have := j.isLt; omega⟩
      have lawEq : (fun draw => decide (∃ xs ∈ componentPieces n L false draw, i ∈ xs ∧ j ∈ xs)) =
          (fun draw => !(pathCut n L draw.2 edge)) := by
        funext draw
        have samePiece : (∃ xs ∈ componentPieces n L false draw, i ∈ xs ∧ j ∈ xs) ↔
            pathCut n L draw.2 edge = false := by
          have cutEq := Bool.eq_false_iff.trans
            ((not_congr (pathCut_iff_piece_change n L draw.2 edge)).trans Classical.not_not)
          rw [cutEq]
          change (∃ xs ∈ pathPieceLists n L draw.2, i ∈ xs ∧ j ∈ xs) ↔ _
          rw [path_leaf_pair_in_piece_iff, jVal]
        cases result : pathCut n L draw.2 edge with
        | false => simp [samePiece.mpr result]
        | true =>
          have miss := (not_congr samePiece).mpr (by rw [result]; decide)
          simp [miss]
      rw [lawEq, P.mass_not]
      exact sub_le_sub_left (cut_mass_upper L0 edge) _
    · have sameHead : j = cycleNext i := (Option.some.inj arc).symm
      subst j
      have lawEq : (fun draw => decide (∃ xs ∈ componentPieces n L true draw, i ∈ xs ∧ cycleNext i ∈ xs)) =
          (fun draw => !(cycleCut draw.1 draw.2 i)) := by
        funext draw
        have samePiece : (∃ xs ∈ componentPieces n L true draw, i ∈ xs ∧ cycleNext i ∈ xs) ↔
            cycleCut draw.1 draw.2 i = false := by
          have cutEq := Bool.eq_false_iff.trans
            ((not_congr (cycleCut_iff_piece_change draw.1 draw.2 i)).trans Classical.not_not)
          rw [cutEq]
          exact cycle_leaf_pair_in_piece_iff draw.1 draw.2 i (cycleNext i)
        cases result : cycleCut draw.1 draw.2 i with
        | false => simp [samePiece.mpr result]
        | true =>
          have miss := (not_congr samePiece).mpr (by rw [result]; decide)
          simp [miss]
      rw [lawEq, P.mass_not]
      exact sub_le_sub_left (cycleCut_mass_le_two_div L0 i) _
  · exact mul_le_of_le_one_right a0 (P.mass_le_one _)

end WeakTotalColoring.StarSegmentation

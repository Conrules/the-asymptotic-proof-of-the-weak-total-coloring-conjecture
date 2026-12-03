import WeakTotalColoringMathlib.StarPieceLists
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace WeakTotalColoring

open scoped BigOperators Classical

namespace FiniteProbability

universe u v

theorem expectation_finset_sum {Ω : Type u} {A : Type v} (P : FiniteProbability Ω)
    (s : Finset A) (f : A → Ω → Rat) :
    P.expectation (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expectation (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    simp only [Finset.sum_insert absent]
    rw [P.expectation_add, ih]

end FiniteProbability

namespace StarSegmentation

universe u v
variable {Ω : Type u} {X : Type v} [DecidableEq X]

/-- All distinct pieces that occur in a finite random partition. -/
def pieceFamily [Fintype Ω] (pieces : Ω → Finset (List X)) : Finset (List X) :=
  Finset.univ.biUnion pieces

theorem mem_pieceFamily [Fintype Ω] (pieces : Ω → Finset (List X)) (xs : List X) :
    xs ∈ pieceFamily pieces ↔ ∃ ω, xs ∈ pieces ω := by simp [pieceFamily]

/-- The aggregate weight of a piece is its base weight times the
probability that the partition contains that exact ordered piece. -/
noncomputable def pieceWeight (P : FiniteProbability Ω) (pieces : Ω → Finset (List X)) (weight : Rat)
    (xs : List X) : Rat := weight*P.mass (fun ω => decide (xs ∈ pieces ω))

theorem pieceWeight_nonneg (P : FiniteProbability Ω) (pieces : Ω → Finset (List X)) {weight : Rat}
    (nonneg : 0 ≤ weight) (xs : List X) : 0 ≤ pieceWeight P pieces weight xs :=
  mul_nonneg nonneg (P.mass_nonneg _)

theorem pieceWeight_le (P : FiniteProbability Ω) (pieces : Ω → Finset (List X)) {weight : Rat}
    (nonneg : 0 ≤ weight) (xs : List X) : pieceWeight P pieces weight xs ≤ weight := by
  unfold pieceWeight
  exact mul_le_of_le_one_right nonneg (P.mass_le_one _)

variable [Fintype Ω]

theorem pieceWeight_sum_of_at_most_one (P : FiniteProbability Ω) (pieces : Ω → Finset (List X)) (weight : Rat)
    (accept : List X → Prop) [DecidablePred accept]
    (unique : ∀ ω xs ys, xs ∈ pieces ω → ys ∈ pieces ω → accept xs → accept ys → xs = ys) :
    (∑ xs ∈ (pieceFamily pieces).filter accept, pieceWeight P pieces weight xs) =
      weight*P.mass (fun ω => decide (∃ xs ∈ pieces ω, accept xs)) := by
  rw [show (∑ xs ∈ (pieceFamily pieces).filter accept, pieceWeight P pieces weight xs) =
      weight * ∑ xs ∈ (pieceFamily pieces).filter accept, P.mass (fun ω => decide (xs ∈ pieces ω)) by
    rw [Finset.mul_sum]
    rfl]
  congr 1
  unfold FiniteProbability.mass
  rw [← P.expectation_finset_sum]
  congr 1
  funext ω
  by_cases hit : ∃ xs ∈ pieces ω, accept xs
  · obtain ⟨xs, present, accepted⟩ := hit
    have listed : xs ∈ (pieceFamily pieces).filter accept :=
      Finset.mem_filter.mpr ⟨(mem_pieceFamily pieces xs).mpr ⟨ω, present⟩, accepted⟩
    have event : ∃ ys ∈ pieces ω, accept ys := ⟨xs, present, accepted⟩
    rw [Finset.sum_eq_single xs]
    · simp [present, event]
    · intro ys hys ne
      have hy := (Finset.mem_filter.mp hys).2
      have no : ys ∉ pieces ω := fun occ => ne (unique ω ys xs occ present hy accepted)
      simp [no]
    · exact fun missing => (missing listed).elim
  · simp only [hit, decide_false]
    apply Finset.sum_eq_zero
    intro xs hx
    have no : xs ∉ pieces ω := fun occ => hit ⟨xs, occ, (Finset.mem_filter.mp hx).2⟩
    simp [no]

theorem pieceWeight_occupancy (P : FiniteProbability Ω) (pieces : Ω → Finset (List X)) (weight : Rat)
    (x : X) (onePiece : ∀ ω, ∃! xs, xs ∈ pieces ω ∧ x ∈ xs) :
    (∑ xs ∈ (pieceFamily pieces).filter (fun xs => x ∈ xs), pieceWeight P pieces weight xs) = weight := by
  rw [pieceWeight_sum_of_at_most_one P pieces weight (fun xs => x ∈ xs) (fun ω xs ys hx hy ax ay => by
    obtain ⟨_, _, unique⟩ := onePiece ω
    exact (unique xs ⟨hx, ax⟩).trans (unique ys ⟨hy, ay⟩).symm)]
  have whole : (fun ω => decide (∃ xs ∈ pieces ω, x ∈ xs)) = fun _ => true := by
    funext ω
    obtain ⟨xs, atPiece, _⟩ := onePiece ω
    exact decide_eq_true ⟨xs, atPiece.1, atPiece.2⟩
  rw [whole, P.mass_univ, mul_one]

end StarSegmentation
end WeakTotalColoring

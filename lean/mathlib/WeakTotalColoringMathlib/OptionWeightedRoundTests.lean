import WeakTotalColoringMathlib.OptionWeightedScopes
import WeakTotalColoringMathlib.OptionWeightedScaledTail
import WeakTotalColoringMathlib.OptionWeightedProposalScope
import WeakTotalColoringMathlib.OptionWeightedRecurrence

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

def weightedPieceBad {R : Nat} {r : ℚ} (law : A.ScaledNarrowingCalibration J R r)
    (piece : A.WeightedPiece) (coeff : A.Id → ℚ) (β : ℚ) (ω : A.RoundCoordinates) : Bool :=
  let Q := A.scaledNarrowingLaw law.acceptance law.heads law.colors
  let X := A.weightedPieceStat J piece coeff
  decide (β*(R : ℚ)^13 < |X (A.readNarrowingDraw ω) - Q.expectation X|)

theorem weightedPiece_bad_depends {R : Nat} {r : ℚ} (law : A.ScaledNarrowingCalibration J R r)
    (piece : A.WeightedPiece) (coeff : A.Id → ℚ) (β : ℚ) :
    FiniteProbability.DependsOn (A.weightedPieceBad J law piece coeff β)
      (fun i => i ∈ A.weightedPieceScope J piece) := by
  intro a b agree
  dsimp only [weightedPieceBad]
  rw [A.weightedPiece_scope_agrees J piece coeff a b agree]

theorem weightedPiece_bad_mass_le {R D : Nat} {r : ℚ} (law : A.ScaledNarrowingCalibration J R r)
    (piece : A.WeightedPiece) (coeff : A.Id → ℚ)
    (power : Nat) (powerLarge : 16 ≤ power) (large : 8 ≤ R) (scale : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) (pieceSize : piece.options.card ≤ D)
    (headCap : ∀ y, A.headLoad y ≤ 1) (colorCap : ∀ x c, A.conflictLoad J x c ≤ 1)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    {β : ℚ} (β0 : 0 < β) (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β) :
    (independentTrials (law.trials A)).mass (A.weightedPieceBad J law piece coeff β) ≤ 3*(1/(R : ℚ)^power) := by
  let Q := A.scaledNarrowingLaw law.acceptance law.heads law.colors
  let X := A.weightedPieceStat J piece coeff
  let event := fun ω => decide (β*(R : ℚ)^13 < |X ω-Q.expectation X|)
  have eq := A.expectation_coordinate_narrowing scaledProposalRate_nonneg scaledProposalRate_le_one
    law.acceptance law.heads law.colors (fun ω => if event ω then 1 else 0)
  change (independentTrials (law.trials A)).mass (A.weightedPieceBad J law piece coeff β) = Q.mass event at eq
  rw [eq]
  exact A.weightedPiece_scaled_tail_at_power J piece coeff power powerLarge large scale dG dJ pieceSize
    headCap colorCap expSmall law.acceptance law.heads law.colors β0 weights

variable {I : Type*}

def weightedPieceIndices (T : Finset I) {D : Nat}
    {support : I → Finset A.Id} (partition : ∀ t, A.WeightedPartition (support t) D) :
    Finset (Σ t : I, Fin (partition t).count) :=
  T.sigma (fun _ => Finset.univ)

theorem weightedPieceIndices_incidence_le (T : Finset I) {D : Nat}
    {support : I → Finset A.Id} (partition : ∀ t, A.WeightedPartition (support t) D) (e : A.Id) :
    ((A.weightedPieceIndices T partition).filter (fun j => e ∈ ((partition j.1).piece A j.2).options)).card ≤
      (T.filter (fun t => e ∈ support t)).card := by
  apply Finset.card_le_card_of_injOn (fun (j : Σ t : I, Fin (partition t).count) => j.1)
  · rintro ⟨t,j⟩ mem
    obtain ⟨h,ep⟩ := Finset.mem_filter.mp mem
    have ts : t ∈ T := (Finset.mem_sigma.mp h).1
    exact Finset.mem_filter.mpr ⟨ts,(Finset.mem_filter.mp ep).1⟩
  · rintro ⟨t,j⟩ he ⟨s,k⟩ hf same
    change t = s at same
    subst s
    have jEq : (partition t).label e = j := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
    have kEq : (partition t).label e = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).2).2
    rw [jEq.symm.trans kEq]

end

end WeakTotalColoring.OptionTable

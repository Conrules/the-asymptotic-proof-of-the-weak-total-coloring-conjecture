import WeakTotalColoringMathlib.OptionWeightedFamily
import WeakTotalColoringMathlib.SparseOptionIncidence

namespace WeakTotalColoring.OptionTable

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def sparseOptionCoefficient (blocks : B → Finset (Fin n)) (light : B → Fin n → Prop)
    (missing : Fin n → Fin q) : (B × SparseScore q) → A.Id → Nat :=
  fun t e => A.sparseScore (blocks t.1) (light t.1) missing t.2 e

def sparseWeightParameters (G : Graph (Fin n)) (sparse : Finset (Fin n)) (blocks : B → Finset (Fin n))
    (D missingCap lightCap : Nat) : WeightedTestParameters (B × SparseScore q) q where
  total := fun t => (sparseBoundary G sparse (blocks t.1)).card
  cap := fun t => match t.2 with
    | .incomingHead => 1
    | .missingColor => missingCap
    | .lightColor _ => lightCap
  color := fun t => match t.2 with
    | .lightColor c => some c
    | _ => none
  multiplicity := 1+2*D

/-- The three sparse score shapes satisfy the static weighted-selection
requirements. Boundary size bounds total coefficient mass, and each
option belongs to at most 1+2D tests. -/
theorem sparseWeightParameters_valid [Fintype B] (sparse : Finset (Fin n)) (blocks : B → Finset (Fin n))
    (disjoint : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (light : B → Fin n → Prop) (missing : Fin n → Fin q)
    (T : Finset (B × SparseScore q)) (D missingCap lightCap : Nat)
    (degree : ∀ x, G.degree x ≤ D) (source : ∀ e : A.Id, A.source e ∈ sparse)
    (missingBound : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ missingCap)
    (lightBound : ∀ b x, x ∈ sparse → light b x → (neighbors G x ∩ blocks b).card ≤ lightCap) :
    A.WeightedTestFamily T (sparseWeightParameters G sparse blocks D missingCap lightCap)
      (A.sparseOptionCoefficient blocks light missing) := by
  constructor
  · intro t _
    exact A.sum_sparseScore_le_boundary (blocks t.1) (light t.1) missing sparse source t.2
  · rintro ⟨b,t⟩ _ e
    cases t with
    | incomingHead => exact A.incomingHead_score_le_one (blocks b) (light b) missing e
    | missingColor => exact A.missingColor_score_le (blocks b) (light b) missing e missingCap missingBound
    | lightColor c =>
      by_cases present : A.color e = c ∧ light b (A.source e)
      · simpa [sparseOptionCoefficient,sparseWeightParameters,sparseScore,scoreIncidences,sparseCellIncidences,present] using
          lightBound b (A.source e) (source e) present.2
      · simp [sparseOptionCoefficient,sparseWeightParameters,sparseScore,scoreIncidences,sparseCellIncidences,present]
  · rintro ⟨b,t⟩ _ c color e positive
    cases t with
    | incomingHead | missingColor => simp [sparseWeightParameters] at color
    | lightColor col =>
      have same : col = c := Option.some.inj color
      subst c
      by_contra different
      have zero := A.lightColor_score_eq_zero (blocks b) (light b) missing e col different
      change 0 < A.sparseScore (blocks b) (light b) missing (.lightColor col) e at positive
      omega
  · intro e
    have h := A.sparseScore_test_incidence_le blocks disjoint light missing T e
    have d := degree (A.source e)
    exact h.trans (by simp only [sparseWeightParameters]; omega)

end

end WeakTotalColoring.OptionTable

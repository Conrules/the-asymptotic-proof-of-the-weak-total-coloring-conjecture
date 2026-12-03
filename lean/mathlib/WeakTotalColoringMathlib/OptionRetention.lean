import Mathlib.Data.Rat.BigOperators
import WeakTotalColoringMathlib.OptionProposalRound
import WeakTotalColoringMathlib.FiniteUniformMass

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
open FiniteProbability
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable {J : Graph (Fin n)}

theorem accepted_equal_of_same_head {e f : A.Id} {ω : A.Outcome × (A.Id → Bool)}
    (he : A.accepted J e ω = true) (hf : A.accepted J f ω = true) (head : A.head e = A.head f) : e = f := by
  by_cases source : A.source e = A.source f
  · exact A.eq_of_source_head source head
  · exact False.elim (A.accepted_not_competitors he hf ⟨source, .inl head⟩)

theorem accepted_equal_of_same_source {e f : A.Id} {ω : A.Outcome × (A.Id → Bool)}
    (he : A.accepted J e ω = true) (hf : A.accepted J f ω = true) (source : A.source e = A.source f) : e = f := by
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := f
  change x = y at source
  subst y
  have a : ω.1 x = some i := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
  have b : ω.1 x = some j := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  exact congrArg (Sigma.mk x) (Option.some.inj (a.symm.trans b))

def sourceEmbedding (x : Fin n) : Fin (A.row x).length ↪ A.Id := by
  refine ⟨fun i => (⟨x,i⟩ : A.Id), ?_⟩
  intro i j eq
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

theorem sourceOptions_eq_map (x : Fin n) :
    A.sourceOptions x = (Finset.univ : Finset (Fin (A.row x).length)).map (A.sourceEmbedding x) := by
  ext e
  obtain ⟨y,i⟩ := e
  constructor
  · intro h
    have same : y = x := A.mem_sourceOptions.mp h
    subst y
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · rintro h
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp h
    exact A.mem_sourceOptions.mpr (congrArg Sigma.fst eq).symm

theorem source_weight_sum (x : Fin n) (positive : 0 < (A.row x).length) :
    (∑ e ∈ A.sourceOptions x, A.weight e) = 1 := by
  rw [A.sourceOptions_eq_map, Finset.sum_map]
  have p : 0 < ((A.row x).length : ℚ) := by exact_mod_cast positive
  change (∑ _ : Fin (A.row x).length, 1 / ((A.row x).length : ℚ)) = 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [p.ne']

variable (P : FiniteProbability (A.Outcome × (A.Id → Bool))) (ρ : ℚ)
variable (marginal : ∀ e, P.mass (A.accepted J e) = ρ * A.weight e)

def headTaken (J : Graph (Fin n)) (y : Fin n) (ω : A.Outcome × (A.Id → Bool)) : Bool :=
  decide (∃ e ∈ A.headOptions y, A.accepted J e ω = true)

def sourceTaken (J : Graph (Fin n)) (x : Fin n) (ω : A.Outcome × (A.Id → Bool)) : Bool :=
  decide (∃ e ∈ A.sourceOptions x, A.accepted J e ω = true)

include marginal in
/-- The accepted options at one head are mutually exclusive, so its raw
use probability is exactly the acceptance rate times its current load. -/
theorem headTaken_mass (y : Fin n) : P.mass (A.headTaken J y) = ρ * A.headLoad y := by
  have event : (fun ω => A.headTaken J y ω = true) =
      fun ω => ∃ e ∈ A.headOptions y, A.accepted J e ω = true := by
    funext ω
    simp [headTaken]
  apply (Rat.cast_injective (α := ℝ))
  rw [← mass_toReal, event,
    real_mass_union_unique P.toReal (A.headOptions y) (fun e ω => A.accepted J e ω = true)
      (fun ω e f he hf a b => A.accepted_equal_of_same_head a b
        ((A.mem_headOptions.mp he).trans (A.mem_headOptions.mp hf).symm))]
  simp_rw [mass_toReal, marginal, Rat.cast_mul]
  unfold headLoad
  simp only [Finset.mul_sum, Rat.cast_sum]

include marginal in
theorem sourceTaken_mass (x : Fin n) (positive : 0 < (A.row x).length) :
    P.mass (A.sourceTaken J x) = ρ := by
  have event : (fun ω => A.sourceTaken J x ω = true) =
      fun ω => ∃ e ∈ A.sourceOptions x, A.accepted J e ω = true := by
    funext ω
    simp [sourceTaken]
  apply (Rat.cast_injective (α := ℝ))
  rw [← mass_toReal, event,
    real_mass_union_unique P.toReal (A.sourceOptions x) (fun e ω => A.accepted J e ω = true)
      (fun ω e f he hf a b => A.accepted_equal_of_same_source a b
        ((A.mem_sourceOptions.mp he).trans (A.mem_sourceOptions.mp hf).symm))]
  simp_rw [mass_toReal, marginal, ← Rat.cast_sum, ← Finset.mul_sum]
  simp [A.source_weight_sum x positive]

include marginal in
/-- Calibrate a head-retention coin so every head is retained with
probability `1−ρr` when the load bound is `r`. -/
theorem exists_head_retention_coins (ρ0 : 0 ≤ ρ) {r : ℚ} (rMax : ∀ y, A.headLoad y ≤ r)
    (retentionPositive : 0 < 1 - ρ * r) :
    ∃ coin : Fin n → FiniteProbability Bool, ∀ y,
      (P.product (coin y)).mass (fun ω => !(A.headTaken J y ω.1) && ω.2) = 1 - ρ * r := by
  have each (y : Fin n) : ∃ coin : FiniteProbability Bool,
      (P.product coin).mass (fun ω => !(A.headTaken J y ω.1) && ω.2) = 1 - ρ * r := by
    have ge : 1 - ρ * r ≤ P.mass (fun ω => !(A.headTaken J y ω)) := by
      rw [P.mass_not, A.headTaken_mass P ρ marginal]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (rMax y) ρ0) 1
    obtain ⟨m,m0,m1,mass⟩ := P.thinning_parameter (fun ω => !(A.headTaken J y ω)) (1 - ρ * r)
      (retentionPositive.trans_le ge) retentionPositive.le ge
    exact ⟨bernoulli m m0 m1, (P.mass_with_coin _ m m0 m1).trans mass⟩
  exact ⟨fun y => Classical.choose (each y), fun y => Classical.choose_spec (each y)⟩

/-- The second thinning is calibrated against the joint event. The
requested product of head and color survival probabilities is obtained
by an independent coin. -/
theorem exists_conditional_retention_coin {Ω : Type*} (base : FiniteProbability Ω)
    (head clean : Ω → Bool) {sR sP : ℚ} (positive : 0 < sR * sP)
    (enough : sR * sP ≤ base.mass (fun ω => head ω && clean ω)) :
    ∃ coin : FiniteProbability Bool,
      (base.product coin).mass (fun ω => head ω.1 && (clean ω.1 && ω.2)) = sR * sP := by
  obtain ⟨m,m0,m1,rate⟩ := base.thinning_parameter _ _ (positive.trans_le enough) positive.le enough
  refine ⟨bernoulli m m0 m1, ?_⟩
  have eq : (fun ω : Ω × Bool => head ω.1 && (clean ω.1 && ω.2)) =
      fun ω => (head ω.1 && clean ω.1) && ω.2 := by
    funext ω
    exact (Bool.and_assoc _ _ _).symm
  rw [eq, base.mass_with_coin (fun ω => head ω && clean ω) m m0 m1, rate]

end

end WeakTotalColoring.OptionTable


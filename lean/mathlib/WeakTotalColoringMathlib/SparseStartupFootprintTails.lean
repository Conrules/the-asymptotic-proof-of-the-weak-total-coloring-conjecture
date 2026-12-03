import WeakTotalColoringMathlib.SparseStartupFootprints

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices OptionTable GraphFinsets NarrowCells VirtualColoring

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (sparse block : Finset (Fin n)) (light : Fin n → Prop) (missing : Fin n → Fin (D+1))
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
    (p : Fin n → Rat) (nonneg : ∀ x, 0 ≤ p x) (leOne : ∀ x, p x ≤ 1)

local notation "trial" => narrowTrials bits nonempty timePositive p nonneg leOne

private theorem single_source_rate {Ω : Fin n → Type*}
    (laws : (x : Fin n) → RealFiniteProbability (Ω x)) (e : BoundaryEdge n)
    (event : (x : Fin n) → Ω x → Prop) (source : e.1 ∈ sparse)
    (only : ∀ x draw, event x draw → e.1 = x) :
    (∑ x ∈ sparse, (laws x).mass (event x)) = (laws e.1).mass (event e.1) := by
  apply Finset.sum_eq_single_of_mem e.1 source
  intro x _ different
  have eq : event x = (fun _ => False) :=
    funext fun draw => propext ⟨fun hit => different ((only x draw hit).symm),False.elim⟩
  rw [eq]
  simp [RealFiniteProbability.mass]

private theorem raw_footprint_cell_rate (score : SparseScore (D+1)) (e : BoundaryEdge n)
    (listed : e ∈ rawFootprintPool (G := G) sparse block light score)
    {ρ : ℝ} (marginal : ∀ x, 1/((crossingHeads G bits x).length : ℝ) ≤ ρ) :
    (∑ x ∈ sparse, (trial x).toReal.mass (fun draw => hitsRawFootprint old bits missing score x draw e)) ≤ ρ := by
  have hx := (Finset.mem_product.mp (Finset.mem_filter.mp ((mem_rawFootprintPool sparse block light score e).mp listed).1).1).1
  rw [single_source_rate sparse (fun x => (trial x).toReal) e _ hx (fun _ _ hit => hit.1)]
  cases score with
  | incomingHead =>
    exact ((trial e.1).toReal.mass_mono_of_event_imp (fun _ h => h.2)).trans
      ((narrowTrials_mass_head_le bits nonempty timePositive p nonneg leOne e.1 e.2).trans (marginal e.1))
  | lightColor c =>
    exact ((trial e.1).toReal.mass_mono_of_event_imp (fun _ h => h.2)).trans
      ((narrowTrials_mass_color_le old bits nonempty timePositive p nonneg leOne e.1 c).trans (marginal e.1))
  | missingColor =>
    exact ((trial e.1).toReal.mass_mono_of_event_imp (fun _ h => h.2)).trans
      ((narrowTrials_mass_color_le old bits nonempty timePositive p nonneg leOne e.1 (missing e.2)).trans (marginal e.1))

private theorem neutral_footprint_cell_rate (score : SparseScore (D+1)) (e : BoundaryEdge n)
    (listed : e ∈ neutralFootprintPool (G := G) sparse block light missing score)
    {θ : ℝ} (coinProbability : ∀ x, (p x : ℝ) ≤ θ) :
    (∑ x ∈ sparse, (trial x).toReal.mass (fun draw => hitsNeutralFootprint bits x draw e)) ≤ θ := by
  have hr := ((mem_neutralFootprintPool sparse block light missing score e).mp listed).1
  have hx := (Finset.mem_product.mp (Finset.mem_filter.mp ((mem_rawFootprintPool sparse block light score e).mp hr).1).1).1
  rw [single_source_rate sparse (fun x => (trial x).toReal) e _ hx (fun _ _ hit => hit.1)]
  refine ((trial e.1).toReal.mass_mono_of_event_imp (fun _ h => h.2)).trans ?_
  rw [narrowTrials_mass_neutral]
  exact coinProbability e.1

/-- Expected footprint contribution comes from the entire sparse boundary
for raw proposals, and at most K same-color candidates per block row for
neutral thinning. -/
theorem footprintValue_sum_mean_le (score : SparseScore (D+1)) (K : ℕ) {ρ θ : ℝ}
    (ρ0 : 0 ≤ ρ) (θ0 : 0 ≤ θ)
    (rawMarginal : ∀ x, 1/((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (neutralMarginal : ∀ x, (p x : ℝ) ≤ θ)
    (localMissing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ K) :
    (∑ x, (trial x).toReal.expectation (fun draw => (footprintValue old bits sparse block light missing score x draw : ℝ))) ≤
      ((sparseBoundary G sparse block).card : ℝ)*ρ + (block.card:ℝ)*K*θ := by
  let rawPool := rawFootprintPool (G := G) sparse block light score
  let neutralPool := neutralFootprintPool (G := G) sparse block light missing score
  have raw := sum_expectation_cellHitCount_le (fun x => (trial x).toReal) rawPool sparse
    (hitsRawFootprint old bits missing score) ρ
    (fun e he => raw_footprint_cell_rate old bits sparse block light missing nonempty timePositive p nonneg leOne score e he rawMarginal)
  have neutral := sum_expectation_cellHitCount_le (fun x => (trial x).toReal) neutralPool sparse (hitsNeutralFootprint bits) θ
    (fun e he => neutral_footprint_cell_rate bits sparse block light missing nonempty timePositive p nonneg leOne score e he neutralMarginal)
  have rawCard : (rawPool.card : ℝ) ≤ (sparseBoundary G sparse block).card := by
    exact_mod_cast rawFootprintPool_card_le sparse block light score
  have neutralCard : (neutralPool.card : ℝ) ≤ (block.card : ℝ)*K := by
    exact_mod_cast neutralFootprintPool_card_le sparse block light missing score K localMissing
  simp only [footprintValue,Nat.cast_add,RealFiniteProbability.expectation_add,Finset.sum_add_distrib]
  exact add_le_add (raw.trans (mul_le_mul_of_nonneg_right rawCard ρ0)) (neutral.trans (mul_le_mul_of_nonneg_right neutralCard θ0))

def footprintBad (score : SparseScore (D+1)) (threshold : ℝ) (ω : (x : Fin n) → NarrowDraw G bits M x) : Bool :=
  decide (threshold ≤ (∑ x, footprintValue old bits sparse block light missing score x (ω x) : ℕ))

/-- The initial head, light-color and missing-color footprint tests all
have a one-sided weighted Chernoff bound on the startup coordinates. -/
theorem footprintBad_mass_le (score : SparseScore (D+1)) (Klight Kmiss : ℕ) {ρ θ mean margin : ℝ}
    (ρ0 : 0 ≤ ρ) (θ0 : 0 ≤ θ) (meanPos : 0 < mean) (marginPos : 0 < margin)
    (rawMarginal : ∀ x, 1/((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (neutralMarginal : ∀ x, (p x : ℝ) ≤ θ)
    (lightDegree : ∀ x, light x → (neighbors G x ∩ block).card ≤ Klight)
    (localMissing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ Kmiss)
    (meanCap : ((sparseBoundary G sparse block).card : ℝ)*ρ + (block.card:ℝ)*Kmiss*θ ≤ mean) :
    ((FiniteProbability.independentTrials trial).mass
      (footprintBad old bits sparse block light missing score (mean+margin)) : ℝ) ≤
      Real.exp (-margin^2/(2*((footprintCap score Klight Kmiss : ℝ)*mean+(footprintCap score Klight Kmiss : ℝ)*margin))) := by
  have capNat : 0 < footprintCap score Klight Kmiss := Nat.zero_lt_one.trans_le (le_max_left ..)
  have cap : 0 < (footprintCap score Klight Kmiss : ℝ) := by exact_mod_cast capNat
  have tail := RealFiniteProbability.bounded_independent_sum_upper_tail (fun x => (trial x).toReal)
    (fun x draw => (footprintValue old bits sparse block light missing score x draw : ℝ)) cap meanPos marginPos
    (fun x pair _ _ => by
      constructor
      · exact Nat.cast_nonneg _
      · exact_mod_cast (footprintValue_le_cap old bits sparse block light missing score Klight Kmiss lightDegree localMissing x pair.1))
    ((footprintValue_sum_mean_le old bits sparse block light missing nonempty timePositive p nonneg leOne score Kmiss
      ρ0 θ0 rawMarginal neutralMarginal localMissing).trans meanCap)
  rw [← FiniteProbability.mass_toReal]
  have event : (fun ω => footprintBad old bits sparse block light missing (M := M) score (mean+margin) ω = true) =
      fun ω => mean+margin ≤ ∑ x, (footprintValue old bits sparse block light missing score x (ω x) : ℝ) := by
    funext ω
    simp only [footprintBad,decide_eq_true_eq,Nat.cast_sum]
  rw [event,RealFiniteProbability.mass,FiniteProbability.expectation_toReal_independentTrials]
  exact tail

end
end WeakTotalColoring.SparseStartup

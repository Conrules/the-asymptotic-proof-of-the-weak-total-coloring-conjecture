import WeakTotalColoringMathlib.SparseStartupFootprintTails

namespace WeakTotalColoring.SparseStartup

open FiniteProbability PointChoices OptionTable GraphFinsets NarrowCells VirtualColoring
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (sparse block : Finset (Fin n)) (missing : Fin n → Fin (D+1))

/-- Footprint weights only inspect the light predicate at sparse sources. -/
theorem footprintBad_light_congr (a b : Fin n → Prop)
    (agrees : ∀ x ∈ sparse, a x ↔ b x) (score : SparseScore (D+1)) (threshold : ℝ) :
    footprintBad old bits sparse block a missing (M := M) score threshold =
      footprintBad old bits sparse block b missing score threshold := by
  have raw : rawFootprintPool (G := G) sparse block a score = rawFootprintPool (G := G) sparse block b score := by
    ext e
    rw [mem_rawFootprintPool,mem_rawFootprintPool]
    cases score with
    | incomingHead | missingColor => rfl
    | lightColor c =>
      apply and_congr_right
      intro h
      exact agrees e.1 (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  have neutral : neutralFootprintPool (G := G) sparse block a missing score =
      neutralFootprintPool (G := G) sparse block b missing score := by
    unfold neutralFootprintPool
    rw [raw]
  funext ω
  unfold footprintBad footprintValue
  simp_rw [raw,neutral]

variable (light : Fin n → Prop)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
    (p : Fin n → ℚ) (p0 : ∀ x, 0 ≤ p x) (p1 : ∀ x, p x ≤ 1)

local notation "base" => narrowTrials bits nonempty timePositive p p0 p1

/-- A footprint threshold at least twice its mean has the exact
exponential bound exp(-threshold/(8·cap)) on the extended startup law. -/
theorem footprintBad_extended_mass_le {E : Fin n → Type u}
    (extra : ∀ x, FiniteProbability (E x))
    (score : SparseScore (D+1)) (Klight Kmiss : Nat) {ρ θ threshold : ℝ}
    (ρ0 : 0 ≤ ρ) (θ0 : 0 ≤ θ) (T0 : 0 < threshold)
    (rawMarginal : ∀ x, 1/((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (neutralMarginal : ∀ x, (p x : ℝ) ≤ θ)
    (lightDegree : ∀ x ∈ sparse, light x → (neighbors G x ∩ block).card ≤ Klight)
    (localMissing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ Kmiss)
    (meanCap : ((sparseBoundary G sparse block).card : ℝ)*ρ + (block.card : ℝ)*Kmiss*θ ≤ threshold/2) :
    ((independentTrials (fun x => (base x).product (extra x))).mass (fun ω =>
        footprintBad old bits sparse block light missing score threshold (fun x => (ω x).1)) : ℝ) ≤
      Real.exp (-threshold/(8*(footprintCap score Klight Kmiss : ℝ))) := by
  rw [mass_independentTrials_product_fst]
  let subset := fun x => x ∈ sparse ∧ light x
  rw [footprintBad_light_congr old bits sparse block missing light subset
    (fun x h => ⟨fun a => ⟨h,a⟩,And.right⟩) score threshold]
  have meanPositive : 0 < threshold/2 := by positivity
  have tail := footprintBad_mass_le old bits sparse block subset missing nonempty timePositive p p0 p1
    score Klight Kmiss ρ0 θ0 meanPositive meanPositive rawMarginal neutralMarginal
    (fun x h => lightDegree x h.1 h.2) localMissing meanCap
  rw [show threshold/2+threshold/2=threshold by ring] at tail
  have cap0 : (0 : ℝ) < (footprintCap score Klight Kmiss : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left ..)
  convert tail using 2
  field_simp [T0.ne',cap0.ne']
  ring

end

end WeakTotalColoring.SparseStartup

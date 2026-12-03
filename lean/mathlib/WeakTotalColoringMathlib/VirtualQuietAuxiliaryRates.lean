import WeakTotalColoringMathlib.VirtualRawQuietComparison
import WeakTotalColoringMathlib.VirtualAuxiliaryClockComparison
import WeakTotalColoringMathlib.VirtualColorCarrierMoments
import WeakTotalColoringMathlib.Section5AuxiliarySelection

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability VirtualAuxiliary

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive

/-- The finite virtual no-color event is approximated by the
cut-conditional auxiliary experiment, uniformly in the tested
vertex and color. -/
theorem rawQuiet_auxiliaryCut_error (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (large : 16 ≤ D) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4) (root : Fin n) (c : Fin (D+1)) :
    |(law).mass (neighborColorQuiet old bits root c)-
      ColorCut.auxiliaryComparison old timePositive (by omega : 2 ≤ D) root c bits| ≤
      120*E/D+2024/(D:ℝ)+(32+(D:ℝ)^2)/(M:ℝ) := by
  have dNat : 0 < D := by omega
  have d : 0 < (D:ℝ) := by exact_mod_cast dNat
  let ρ := 4/(D:ℝ)
  have ρ0 : 0 ≤ ρ := by unfold ρ; positivity
  have marginal (w : Fin n) : 1/((crossingHeads G bits w).length:ℝ) ≤ ρ :=
    (reciprocal_palette_bounds d slack (balance.crossing w)).2.1
  have scale : (D:ℝ)*ρ = 4 := by unfold ρ; field_simp [d.ne']
  have moments := colorCarrier_moments old bits nonempty timePositive c root (regular root).le ρ0 marginal
  rw [scale] at moments
  have mean := moments.1
  have square := moments.2.trans (by norm_num : (4:ℝ)+4^2 ≤ 20)
  have exactProfile := rawQuiet_auxiliaryApproval_error old bits nonempty timePositive c root regular balance large e0 slack mean square
  rw [rawAuxiliaryQuiet_expectation old bits nonempty timePositive c root] at exactProfile
  let p := colorMarkRate old bits c
  let q (w : Fin n) := if ColorCut.Eligible old bits w c then (2:ℝ)/D else 0
  let p0 (w : Fin n) := (colorMarkRate_mem_unit old bits nonempty timePositive c w).1
  let p1 (w : Fin n) := (colorMarkRate_mem_unit old bits nonempty timePositive c w).2
  have qBase0 : 0 ≤ 2/(D:ℝ) := by positivity
  have qBase1 : 2/(D:ℝ) ≤ 1 := (div_le_one d).mpr (by exact_mod_cast (show 2 ≤ D by omega))
  let q0 (w : Fin n) : 0 ≤ q w := by unfold q; split <;> positivity
  let q1 (w : Fin n) : q w ≤ 1 := by unfold q; split <;> linarith only [qBase1]
  let Hp := heterogeneousAuxLaw timePositive p p0 p1
  let Hq := heterogeneousAuxLaw timePositive q q0 q1
  let observed (s : Sample n M) :=
    noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (beforeWithTies s) root
  let strict (s : Sample n M) :=
    noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (before s) root
  have rawEq (event : Sample n M → Prop) :
      (rawAuxiliaryLaw old bits nonempty timePositive c).mass event = Hp.mass event := by
    unfold Hp rawAuxiliaryLaw heterogeneousAuxLaw
    rw [← mass_finiteTrials_eq_independentTrials (rawAuxiliaryTrial old bits nonempty timePositive c),
      ← mass_finiteTrials_eq_independentTrials (fun w => siteLaw (p w) (p0 w) (p1 w) timePositive)]
    exact mass_finiteTrials_replace _ _ (rawAuxiliaryTrial_mass_eq old bits nonempty timePositive c) _
  have ties : |Hp.mass observed-Hp.mass strict| ≤ (D:ℝ)^2/(M:ℝ) :=
    heterogeneousAuxLaw_tie_error timePositive p p0 p1 regular root
  have actual : |(law).mass (neighborColorQuiet old bits root c)-Hp.mass observed| ≤
      80*E/D+2024/(D:ℝ)+32/(M:ℝ) := by
    rw [← rawEq observed]
    exact exactProfile
  let δ := 8*E/(D:ℝ)^2
  have close (w : Fin n) : |p w-q w| ≤ δ := by
    unfold p colorMarkRate q
    by_cases elig : ColorCut.Eligible old bits w c
    · rw [if_pos elig,if_pos elig]
      exact (reciprocal_palette_bounds d slack (balance.crossing w)).2.2
    · rw [if_neg elig,if_neg elig,zero_div,sub_zero,abs_zero]
      unfold δ
      positivity
  have upperP (w : Fin n) : p w ≤ ρ := (colorMarkRate_le old bits c w).trans (marginal w)
  have upperQ (w : Fin n) : q w ≤ ρ := by
    unfold q
    split
    · exact div_le_div_of_nonneg_right (by norm_num) d.le
    · exact ρ0
  have replace : |Hp.mass strict-Hq.mass strict| ≤ 40*E/D := by
    refine (heterogeneousAuxLaw_mark_error timePositive p q p0 p1 q0 q1 regular close upperP upperQ root).trans_eq ?_
    unfold δ ρ
    field_simp [d.ne']
    ring
  have cutEq : ColorCut.auxiliaryComparison old timePositive (by omega : 2 ≤ D) root c bits = Hq.mass strict := by
    unfold ColorCut.auxiliaryComparison VirtualAuxiliary.auxCutMass
    exact heterogeneousAuxLaw_gate_eq timePositive (2/(D:ℝ)) qBase0 qBase1 (fun w => ColorCut.Eligible old bits w c) root
  rw [cutEq]
  have last := (abs_sub_le ((law).mass (neighborColorQuiet old bits root c)) (Hp.mass observed) (Hp.mass strict)).trans
    (add_le_add actual ties)
  exact (abs_sub_le _ (Hp.mass strict) _).trans ((add_le_add last replace).trans_eq (by ring))

end
end WeakTotalColoring.VirtualColoring

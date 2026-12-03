import WeakTotalColoringMathlib.VirtualAuxiliaryExperiment
import WeakTotalColoringMathlib.Section5AuxiliarySelection

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}

def inverseDegreeMark (D : Nat) : ℝ := 1 / (D : ℝ)

theorem inverseDegreeMark_half (degree : 2 ≤ D) : inverseDegreeMark D ≤ 1/2 := by
  unfold inverseDegreeMark
  have d : (2 : ℝ) ≤ D := by exact_mod_cast degree
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < D) (by norm_num : (0 : ℝ) < 2)]
  linarith only [d]

/-- Averaging the conditional auxiliary experiment over the fair cut
recovers the unrestricted auxiliary probability to within (8 + 3K) / D. -/
theorem auxCutMass_average_bound (old : EdgeColoring G (Fin (D+1))) (c : Fin (D+1))
    (regular : G.Regular D) (degree : 2 ≤ D) (m : 0 < M) {K : Nat}
    (absent : ∀ y, ((GraphFinsets.neighbors G y).filter (fun z => colorPartner old c z = z)).card ≤ K)
    (root : Fin n) :
    let p := inverseDegreeMark D
    let low := auxLaw n p (by unfold p inverseDegreeMark; positivity)
      (le_trans (inverseDegreeMark_half degree) (by norm_num)) m
    let high := auxLaw n (2*p) (by unfold p inverseDegreeMark; positivity)
      (by have h := inverseDegreeMark_half degree; linarith) m
    |(RandomCut.law n).toReal.expectation (auxCutMass old c high mark approve before root) -
      low.mass (auxiliaryEmpty G root)| ≤ (8 + 3*(K : ℝ)) / (D : ℝ) := by
  dsimp only
  let p := inverseDegreeMark D
  have p0 : 0 ≤ p := by unfold p inverseDegreeMark; positivity
  have pHalf : p ≤ 1/2 := inverseDegreeMark_half degree
  have p1 : p ≤ 1 := by linarith only [pHalf]
  have two0 : 0 ≤ 2*p := by positivity
  have two1 : 2*p ≤ 1 := by linarith only [pHalf]
  let partner := colorPartner old c
  let inv := colorPartner_involutive old c
  let sample := sampledOrbitMarks partner p p0 pHalf
  let clock := clocksLaw n m
  have highEq : (independentPair clock sample).mass (fun s => clockedNoNeighbor G root s.1 (orbitFieldA partner s.2)) =
      (RandomCut.law n).toReal.expectation (auxCutMass old c (auxLaw n (2*p) two0 two1 m) mark approve before root) := by
    rw [← mass_clock_gated_eq_cut_average old c (2*p) two0 two1 m root]
    rw [mass_independentPair_bind, mass_independentPair_bind]
    congr 1
    funext times
    exact mass_sampledOrbitMarks_left partner inv p p0 pHalf (clockedNoNeighbor G root times)
  have lowEq : (independentPair clock sample).mass (fun s => clockedNoNeighbor G root s.1 (orbitFieldB partner s.2)) =
      (auxLaw n p p0 p1 m).mass (auxiliaryEmpty G root) := by
    rw [← mass_clock_homogeneous_eq p p0 p1 m root]
    rw [mass_independentPair_bind, mass_independentPair_bind]
    congr 1
    funext times
    exact mass_sampledOrbitMarks_right partner inv p p0 pHalf (clockedNoNeighbor G root times)
  have core := abs_mass_orbitField_noNeighbor_le clock (fun s x => (s x).2 = true)
    (fun s x y => (s x).1 < (s y).1) partner inv p p0 pHalf regular absent root
  dsimp only at core
  change |(independentPair clock sample).mass (fun s => clockedNoNeighbor G root s.1 (orbitFieldA partner s.2)) -
    (independentPair clock sample).mass (fun s => clockedNoNeighbor G root s.1 (orbitFieldB partner s.2))| ≤ _ at core
  rw [highEq, lowEq] at core
  calc
    _ ≤ (D : ℝ) * (2*p^2) + K*p +
        (D : ℝ) * (((D : ℝ) * (2*p^2) + K*p)*(2*p) + 2*p^2) := core
    _ = _ := by
      have d : (D : ℝ) ≠ 0 := by positivity
      dsimp [p, inverseDegreeMark]
      field_simp
      ring

end

end WeakTotalColoring.VirtualAuxiliary

namespace WeakTotalColoring.ColorCut

open scoped Classical
open VirtualAuxiliary

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}

theorem colorPartner_eq_self_iff_missingColor (old : EdgeColoring G (Fin (D+1))) (c : Fin (D+1))
    (regular : G.Regular D) (z : Fin n) :
    colorPartner old c z = z ↔ old.missingColor regular z = c := by
  have present := (colorPartner_ne_self_iff old c z).trans (hasColor_iff_not_missing old c z)
  constructor
  · intro fixed
    have absent : old.IsMissing z c := Classical.byContradiction (fun no => present.mpr no fixed)
    exact (old.eq_missingColor_of_isMissing regular absent).symm
  · intro missing
    exact Classical.byContradiction (fun no => present.mp no (missing ▸ old.missingColor_isMissing regular z))

/-- The number of missing sites equals the number of fixed points of the
old-color matching involution in the graph neighborhood. -/
theorem colorPartner_fixed_neighbors_card (old : EdgeColoring G (Fin (D+1))) (c : Fin (D+1))
    (regular : G.Regular D) (root : Fin n) :
    ((GraphFinsets.neighbors G root).filter (fun z => colorPartner old c z = z)).card =
      (cutMissingSites old regular (cutNeighbors G root) c).length := by
  have nodup : (cutMissingSites old regular (cutNeighbors G root) c).Nodup :=
    ((G.vertices_nodup.filter _).filter _)
  rw [← List.toFinset_card_of_nodup nodup]
  congr 1
  ext z
  simp only [Finset.mem_filter, GraphFinsets.mem_neighbors, List.mem_toFinset, cutMissingSites,
    List.mem_filter, mem_cutNeighbors, decide_eq_true_eq, colorPartner_eq_self_iff_missingColor old c regular z]

theorem auxiliaryComparison_mean_error (old : EdgeColoring G (Fin (D+1)))
    (regular : G.Regular D) (degree : 2 ≤ D) (m : 0 < M) {K : Nat}
    (absent : ∀ y c, (cutMissingSites old regular (cutNeighbors G y) c).length ≤ K)
    (root : Fin n) (c : Fin (D+1)) :
    let baseline := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
      (le_trans (inverseDegreeMark_half degree) (by norm_num)) m).mass (auxiliaryEmpty G root)
    |(RandomCut.law n).toReal.expectation (auxiliaryComparison old m degree root c) - baseline| ≤
      (8 + 3*(K : ℝ)) / (D : ℝ) := by
  have bound := auxCutMass_average_bound old c regular degree m
    (fun y => (colorPartner_fixed_neighbors_card old c regular y).le.trans (absent y c)) root
  dsimp only at bound ⊢
  have q0 : 0 ≤ (2 : ℝ)/(D:ℝ) := by positivity
  have q1 : (2 : ℝ)/(D:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast degree) (by positivity)
  have p0 : 0 ≤ 2*inverseDegreeMark D := by unfold inverseDegreeMark; positivity
  have p1 : 2*inverseDegreeMark D ≤ 1 := by linarith only [inverseDegreeMark_half degree]
  let sample (p : {a : ℝ // 0 ≤ a ∧ a ≤ 1}) := auxLaw n p.val p.property.1 p.property.2 m
  have rate : ((2 : ℝ)/(D:ℝ)) = 2*inverseDegreeMark D := by unfold inverseDegreeMark; ring
  have lawEq : auxLaw n (2/(D:ℝ)) q0 q1 m = auxLaw n (2*inverseDegreeMark D) p0 p1 m :=
    congrArg sample (Subtype.ext rate : ⟨_,q0,q1⟩ = ⟨_,p0,p1⟩)
  unfold auxiliaryComparison
  change |(RandomCut.law n).toReal.expectation
      (auxCutMass old c (auxLaw n (2/(D:ℝ)) q0 q1 m) mark approve before root) - _| ≤ _
  rw [lawEq]
  exact bound

/-- Simultaneously choose the cut and compare every conditional auxiliary
experiment directly with its homogeneous probability. -/
theorem eventually_section5_cut_with_homogeneous_auxiliary (C : Nat) (positiveC : 0 < C) :
    ∃ cutoff : Nat, 128 ≤ cutoff ∧ ∀ D ≥ cutoff,
      (cutError D + (cutMissingCap C D : ℚ) / 2) ^ 4 ≤ 256 * (D : ℚ) ^ 3 ∧
      ∀ {n M : Nat} {G : Graph (Fin n)} {Tag : Type*} [DecidableEq Tag]
        (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D) (tag : Fin n → Tag)
        (m : 0 < M) (degree : 2 ≤ D),
        (∀ y c, (cutMissingSites old regular (cutNeighbors G y) c).length ≤ cutMissingCap C D) →
        ∃ bits : Fin n → Bool,
          Section5CutGood old regular tag (cutMissingCap C D) (cutError D) bits ∧
          ∀ x c, let baseline := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
                (le_trans (inverseDegreeMark_half degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
            |auxiliaryComparison old m degree x c bits - baseline| <
              auxiliaryTolerance D + (8 + 3*(cutMissingCap C D : ℝ)) / (D : ℝ) := by
  obtain ⟨cutoff, lower, known⟩ := eventually_section5_cut_with_auxiliary C positiveC
  refine ⟨cutoff, lower, ?_⟩
  intro D large
  obtain ⟨power, cutExists⟩ := known D large
  refine ⟨power, ?_⟩
  intro n M G Tag inst old regular tag m degree absent
  obtain ⟨bits, good, close⟩ := cutExists old regular tag m degree absent
  refine ⟨bits, good, ?_⟩
  intro x c
  let f := auxiliaryComparison old m degree x c
  let base := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
    (le_trans (inverseDegreeMark_half degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
  change |f bits - base| < _
  have slide := abs_sub_le (f bits) ((RandomCut.law n).toReal.expectation f) base
  exact slide.trans_lt (add_lt_add_of_lt_of_le (close x c)
    (auxiliaryComparison_mean_error old regular degree m absent x c))

end

end WeakTotalColoring.ColorCut

import WeakTotalColoringMathlib.VirtualAuxiliaryRecombination

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)
  (c : Fin (D+1))

local notation "trial" => rowTrials bits nonempty timePositive

include nonempty timePositive in
theorem colorMarkRate_mem_unit (w : Fin n) : 0 ≤ colorMarkRate old bits c w ∧ colorMarkRate old bits c w ≤ 1 := by
  rw [← colorTime_mark_mass old bits nonempty timePositive c w]
  exact mass_interval _ _

def rawAuxiliaryTrial (w : Fin n) : RealFiniteProbability (VirtualAuxiliary.SiteSample M) :=
  (trial w).toReal.bind fun draw =>
    (VirtualAuxiliary.approvalLaw draw.2).map fun b => (decide (drawnColor old bits w draw = c),draw.2,b)

theorem rawAuxiliaryTrial_mass_eq (w : Fin n) (event : VirtualAuxiliary.SiteSample M → Prop) :
    (rawAuxiliaryTrial old bits nonempty timePositive c w).mass event =
      (VirtualAuxiliary.siteLaw (colorMarkRate old bits c w)
        (colorMarkRate_mem_unit old bits nonempty timePositive c w).1
        (colorMarkRate_mem_unit old bits nonempty timePositive c w).2 timePositive).mass event := by
  let heads := (uniformFin (crossingHeads G bits w).length (nonempty w)).toReal
  let times := (uniformFin M timePositive).toReal
  let rate := colorMarkRate old bits c w
  let flags := RealFiniteProbability.bernoulli rate
    (colorMarkRate_mem_unit old bits nonempty timePositive c w).1
    (colorMarkRate_mem_unit old bits nonempty timePositive c w).2
  let f (b : Bool) (t : Fin M) := (VirtualAuxiliary.approvalLaw t).expectation
    (fun a => @ite ℝ (event (b,t,a)) (Classical.propDecidable _) 1 0)
  let mark (t : Fin M) (i : Fin (crossingHeads G bits w).length) :=
    decide (drawnColor old bits w (i,t) = c)
  have column (t : Fin M) :
      heads.expectation (fun i => f (mark t i) t) = flags.expectation (fun b => f b t) := by
    let observed := heads.map (mark t)
    have marked : observed.mass (fun b => b = true) = rate := by
      unfold observed
      rw [RealFiniteProbability.mass_map]
      simp only [mark,decide_eq_true_eq]
      unfold heads
      rw [uniformFin_mass_unique _ _ _ (fun i j hi hj =>
        drawnIndex_eq_of_color old bits (i,t) (j,t) (hi.trans hj.symm))]
      have eligible := eligible_iff_exists_draw old bits c w t
      unfold rate colorMarkRate
      by_cases h : ColorCut.Eligible old bits w c
      · rw [if_pos (eligible.mp h),if_pos h]
      · rw [if_neg (fun e => h (eligible.mpr e)),if_neg h]
    rw [← RealFiniteProbability.expectation_map heads (mark t) (fun b => f b t),
      expectation_eq_sum_points (heads.map (mark t)) _,expectation_eq_sum_points flags _]
    apply Finset.sum_congr rfl
    intro b _
    have eq := mass_bool_eq_bernoulli observed (fun a => a = b)
    have correct (p : ℝ) (hp : p = rate) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
        RealFiniteProbability.bernoulli p p0 p1 = flags := by subst p; rfl
    rw [correct _ marked _ _] at eq
    exact congrArg (f b t * ·) eq
  unfold rawAuxiliaryTrial VirtualAuxiliary.siteLaw RealFiniteProbability.mass
  simp only [RealFiniteProbability.expectation_bind,RealFiniteProbability.expectation_map]
  change (trial w).toReal.expectation (fun draw => f (mark draw.2 draw.1) draw.2) =
    times.expectation (fun t => flags.expectation (fun b => f b t))
  unfold rowTrials FiniteProbability.product
  simp only [FiniteProbability.toReal_bind,FiniteProbability.toReal_map,
    RealFiniteProbability.expectation_bind,RealFiniteProbability.expectation_map]
  change heads.expectation (fun i => times.expectation (fun t => f (mark t i) t)) =
    times.expectation (fun t => flags.expectation (fun b => f b t))
  rw [expectation_comm heads times]
  simp only [column]

def rawAuxiliaryLaw : RealFiniteProbability (VirtualAuxiliary.Sample n M) :=
  RealFiniteProbability.independentTrials (rawAuxiliaryTrial old bits nonempty timePositive c)

def virtualAuxiliaryBefore (sample : VirtualAuxiliary.Sample n M) (u v : Fin n) : Prop :=
  (sample u).2.1 < (sample v).2.1 ∨ ((sample u).2.1 = (sample v).2.1 ∧ u < v)

theorem rawAuxiliaryQuiet_expectation (root : Fin n) :
    (FiniteProbability.independentTrials trial).toReal.expectation (auxiliaryGivenRawQuiet old bits c root) =
      (rawAuxiliaryLaw old bits nonempty timePositive c).mass (fun sample =>
        VirtualAuxiliary.noRetainedNeighbor G (fun _ => True) (VirtualAuxiliary.mark sample)
          (VirtualAuxiliary.approve sample) (virtualAuxiliaryBefore sample) root) := by
  let rawLaw := FiniteProbability.independentTrials trial
  let test (sample : VirtualAuxiliary.Sample n M) :=
    VirtualAuxiliary.noRetainedNeighbor G (fun _ => True) (VirtualAuxiliary.mark sample)
      (VirtualAuxiliary.approve sample) (virtualAuxiliaryBefore sample) root
  let finish (w : Fin n) (draw : RawDraw G bits M w) :=
    (VirtualAuxiliary.approvalLaw draw.2).map (fun b => (decide (drawnColor old bits w draw = c),draw.2,b))
  change rawLaw.toReal.expectation (auxiliaryGivenRawQuiet old bits c root) = (rawAuxiliaryLaw old bits nonempty timePositive c).mass test
  rw [FiniteProbability.expectation_toReal_independentTrials]
  unfold rawAuxiliaryLaw rawAuxiliaryTrial RealFiniteProbability.mass
  rw [RealFiniteProbability.expectation_independentTrials_bind (fun w => (trial w).toReal) finish]
  apply congrArg (RealFiniteProbability.independentTrials (fun w => (trial w).toReal)).expectation
  funext raw
  let coins (w : Fin n) := VirtualAuxiliary.approvalLaw (raw w).2
  let assemble (w : Fin n) (approved : Bool) : VirtualAuxiliary.SiteSample M :=
    (decide (drawnColor old bits w (raw w) = c),(raw w).2,approved)
  rw [RealFiniteProbability.expectation_independentTrials_map coins assemble]
  change auxiliaryGivenRawQuiet old bits c root raw =
    (RealFiniteProbability.independentTrials coins).mass (fun b => test (fun w => assemble w (b w)))
  rw [← mass_finiteTrials_eq_independentTrials coins]
  apply mass_congr_event
  intro values
  have marked : VirtualAuxiliary.mark (fun w => assemble w (values w)) =
      fun w => drawnColor old bits w (raw w) = c := by
    funext w
    exact propext (Iff.of_eq decide_eq_true_eq)
  have approved : VirtualAuxiliary.approve (fun w => assemble w (values w)) = fun w => values w = true := rfl
  have earlier : virtualAuxiliaryBefore (fun w => assemble w (values w)) =
      fun u v => earlierDraw bits (raw u) (raw v) := rfl
  simp only [test,marked,approved,earlier]

end
end WeakTotalColoring.VirtualColoring

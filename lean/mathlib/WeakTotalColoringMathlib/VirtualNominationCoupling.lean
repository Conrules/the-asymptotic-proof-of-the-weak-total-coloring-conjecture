import WeakTotalColoringMathlib.VirtualHeadJoint
import WeakTotalColoringMathlib.FiniteResampling

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "law" => proposalLaw bits nonempty timePositive

def nominationTest {x : Fin n} (a : RawDraw G bits M x) (w : Fin n) (draw : RawDraw G bits M w) : Bool :=
  if h : w = x then decide (h ▸ draw = a) else decide (¬ blocksDraw old bits x w a draw)

theorem nominationTest_rect_iff_live {x : Fin n} (a : RawDraw G bits M x)
    (outcome : (w : Fin n) → RawDraw G bits M w) :
    rectangle (nominationTest old bits a) outcome = true ↔ liveNomination old bits a outcome := by
  rw [rectangle_eq_true]
  constructor
  · intro all
    have fixed : outcome x = a := by simpa [nominationTest] using all x
    refine ⟨fixed,(retainedAt_iff_no_blockDraw old bits outcome x).mpr ?_⟩
    intro w
    by_cases isX : w = x
    · subst w
      intro block
      exact (show ¬ earlierDraw bits (outcome x) (outcome x) by simp [earlierDraw]) block.2
    · simpa only [nominationTest,dif_neg isX,decide_eq_true_eq,← fixed] using all w
  · rintro ⟨fixed,live⟩ w
    by_cases isX : w = x
    · subst w
      simpa [nominationTest] using fixed
    · simpa only [nominationTest,dif_neg isX,decide_eq_true_eq,fixed] using
        (retainedAt_iff_no_blockDraw old bits outcome x).mp live w

theorem nominationTest_positive {x : Fin n} (a : RawDraw G bits M x) {ρ : ℝ}
    (ρsmall : 2*ρ < 1) (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) (w : Fin n) :
    0 < (trial w).mass (nominationTest old bits a w) := by
  by_cases isX : w = x
  · subst w
    have event : (fun z : RawDraw G bits M x => nominationTest old bits a x z = true) = (fun z => z = a) := by
      funext z
      simp [nominationTest]
    have mass : ((trial x).mass (nominationTest old bits a x) : ℝ) = (trial x).toReal.mass (fun z => z = a) := by
      rw [← mass_toReal, event]
    rw [rowTrial_pointMass] at mass
    have size : 0 < ((crossingHeads G bits x).length : ℝ) := by exact_mod_cast nonempty x
    have time : 0 < (M : ℝ) := by exact_mod_cast timePositive
    have pos : 0 < ((trial x).mass (nominationTest old bits a x) : ℝ) := by rw [mass]; positivity
    exact_mod_cast pos
  · have event : (fun z : RawDraw G bits M w => nominationTest old bits a w z = true) =
        (fun z => ¬ blocksDraw old bits x w a z) := by
      funext z
      simp [nominationTest, isX]
    have mass : ((trial w).mass (nominationTest old bits a w) : ℝ) =
        1-(trial w).toReal.mass (blocksDraw old bits x w a) := by
      rw [← mass_toReal,event,real_mass_compl]
    have pos : 0 < ((trial w).mass (nominationTest old bits a w) : ℝ) :=
      mass ▸ sub_pos.mpr ((blocker_probability_le old bits nonempty timePositive isX a (marginal w)).trans_lt ρsmall)
    exact_mod_cast pos

variable {x : Fin n} (a : RawDraw G bits M x)
  (positive : ∀ w, 0 < (rowTrials bits nonempty timePositive w).mass (nominationTest old bits a w))

abbrev CoupledDraw (G : Graph (Fin n)) (bits : Fin n → Bool) (M : ℕ) (w : Fin n) :=
  RawDraw G bits M w × RawDraw G bits M w

def nominationCouplingTrials (w : Fin n) : FiniteProbability (CoupledDraw G bits M w) :=
  resampleIfRejected (trial w) (nominationTest old bits a w) (positive w)

def nominationCoupling : FiniteProbability ((w : Fin n) → CoupledDraw G bits M w) :=
  independentTrials (nominationCouplingTrials old bits nonempty timePositive a positive)

local notation "couple" => nominationCoupling old bits nonempty timePositive a positive

theorem nominationCoupling_first_mass (event : ((w : Fin n) → RawDraw G bits M w) → Prop) :
    (couple).toReal.mass (fun ω => event (fun w => (ω w).1)) = (law).mass event := by
  rw [proposalLaw_mass_eq_toReal,real_mass_as_rat,real_mass_as_rat]
  apply congrArg (fun q : Rat => (q:ℝ))
  unfold FiniteProbability.mass
  rw [nominationCoupling,expectation_independentTrials_map _ (fun _ => Prod.fst)
    (fun ω => if @decide (event ω) (Classical.propDecidable _) then 1 else 0)]
  apply expectation_independentTrials_congr
  intro w f
  rw [FiniteProbability.expectation_map]
  exact resample_first _ _ _ f

theorem nominationCoupling_second_mass (event : ((w : Fin n) → RawDraw G bits M w) → Prop) :
    (law).mass (fun ω => liveNomination old bits a ω ∧ event ω) =
      (law).mass (liveNomination old bits a) * (couple).toReal.mass (fun ω => event (fun w => (ω w).2)) := by
  let rect := rectangle (nominationTest old bits a)
  let accumulated := independentTrials trial
  let mark (ω : (w : Fin n) → RawDraw G bits M w) := decide (event ω)
  have rectPositive : 0 < accumulated.mass rect := mass_rectangle_pos trial _ positive
  have actualEvent : (fun ω => liveNomination old bits a ω ∧ event ω) = fun ω => rect ω = true ∧ event ω := by
    funext ω
    exact propext (and_congr (nominationTest_rect_iff_live old bits a ω).symm Iff.rfl)
  have liveEvent : liveNomination old bits a = fun ω => rect ω = true := by
    funext ω
    exact propext (nominationTest_rect_iff_live old bits a ω).symm
  have posteriorMass :
      (couple).mass (fun ω => mark (fun w => (ω w).2)) = (accumulated.condition rect rectPositive).mass mark := by
    unfold FiniteProbability.mass
    rw [nominationCoupling,expectation_independentTrials_map _ (fun _ => Prod.snd) (fun ω => if mark ω then 1 else 0),
      expectation_condition_rectangle trial (nominationTest old bits a) rectPositive]
    apply expectation_independentTrials_congr
    intro w f
    rw [FiniteProbability.expectation_map]
    exact resample_second _ _ _ f
  rw [actualEvent,liveEvent,proposalLaw_mass_eq_toReal,proposalLaw_mass_eq_toReal,real_mass_as_rat,
    mass_toReal,real_mass_as_rat,← Rat.cast_mul,posteriorMass,mass_condition]
  have meet : (fun ω => @decide (rect ω = true ∧ event ω) (Classical.propDecidable _)) =
      fun ω => rect ω && mark ω := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    simp [mark]
  rw [meet]
  congr 1
  change accumulated.mass (fun ω => rect ω && mark ω) =
    accumulated.mass rect * (accumulated.mass (fun ω => rect ω && mark ω) / accumulated.mass rect)
  field_simp [rectPositive.ne']

theorem nominationCoupling_almostSure :
    (couple).toReal.AlmostSure (fun ω =>
      ∀ w, nominationTest old bits a w (ω w).2 = true ∧
        (nominationTest old bits a w (ω w).1 = true → (ω w).2 = (ω w).1)) := by
  rw [FiniteProbability.almostSure_toReal]
  exact almostSure_independentTrials _ _ (fun w => resample_almostSure _ _ (positive w))

end
end WeakTotalColoring.VirtualColoring

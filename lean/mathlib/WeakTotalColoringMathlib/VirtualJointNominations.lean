import WeakTotalColoringMathlib.VirtualPairKernelError

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "law" => proposalLaw bits nonempty timePositive

theorem proposalLaw_mass_eq_toReal (event : ((x : Fin n) → RawDraw G bits M x) → Prop) :
    (law).mass event = (FiniteProbability.independentTrials trial).toReal.mass event := by
  unfold RealFiniteProbability.mass
  exact (expectation_toReal_independentTrials trial _).symm

theorem proposalLaw_coordinate_mass (x : Fin n) (event : RawDraw G bits M x → Prop) :
    (law).mass (fun ω => event (ω x)) = (trial x).toReal.mass event := by
  rw [proposalLaw_mass_eq_toReal,real_mass_as_rat,real_mass_as_rat (trial x)]
  exact congrArg (fun r : Rat => (r:ℝ)) (mass_coordinate trial x (fun a => decide (event a)))

def nominationWeight {x : Fin n} (a : RawDraw G bits M x) : ℝ :=
  (trial x).toReal.mass (fun b => b = a)

def liveNomination {x : Fin n} (a : RawDraw G bits M x) (ω : (y : Fin n) → RawDraw G bits M y) : Prop :=
  ω x = a ∧ retainedAt old bits ω x

theorem liveNomination_mass_eq_weight {x : Fin n} (a : RawDraw G bits M x) :
    (law).mass (liveNomination old bits a) =
      nominationWeight bits nonempty timePositive a * survivalKernel old bits a := by
  change (law).mass (fun ω => ω x = a ∧ (proposalsOf old bits ω).Retained
    (fun v w => earlierDraw bits (ω v) (ω w)) x) = _
  rw [nominated_retention_mass_eq_kernel,nominationWeight,rowTrial_pointMass]

theorem liveNomination_mass_le_weight {x : Fin n} (a : RawDraw G bits M x) :
    (law).mass (liveNomination old bits a) ≤ nominationWeight bits nonempty timePositive a := by
  rw [nominationWeight,← proposalLaw_coordinate_mass]
  exact (law).mass_mono_of_event_imp (fun _ h => h.1)

theorem liveNomination_pair_mass_le_weight_mul {x y : Fin n} (different : x ≠ y)
    (a : RawDraw G bits M x) (b : RawDraw G bits M y) :
    (law).mass (fun ω => liveNomination old bits a ω ∧ liveNomination old bits b ω) ≤
      nominationWeight bits nonempty timePositive a * nominationWeight bits nonempty timePositive b := by
  apply le_trans ((law).mass_mono_of_event_imp (second := fun ω => ω x = a ∧ ω y = b) (fun _ h => ⟨h.1.1,h.2.1⟩))
  rw [proposalLaw_mass_eq_toReal]
  exact (mass_two_trial_coordinates trial different (fun k => k = a) (fun k => k = b)).le

/-- A pair of fixed nominations with distinct heads and colors has the
required approximate product probability of joint retention. Other
nominations still satisfy the trivial product-of-nomination error bound. -/
theorem liveNomination_pair_mass_error {x y : Fin n} (different : x ≠ y)
    (a : RawDraw G bits M x) (b : RawDraw G bits M y) (degree : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    |(law).mass (fun ω => liveNomination old bits a ω ∧ liveNomination old bits b ω) -
        (law).mass (liveNomination old bits a) * (law).mass (liveNomination old bits b)| ≤
      nominationWeight bits nonempty timePositive a * nominationWeight bits nonempty timePositive b *
        (if drawnColor old bits x a = drawnColor old bits y b ∨ drawnHead bits x a = drawnHead bits y b then 1
         else 6*ρ+8*(D:ℝ)*ρ^2) := by
  let weightA := nominationWeight bits nonempty timePositive a
  let weightB := nominationWeight bits nonempty timePositive b
  have wa0 : 0 ≤ weightA := (mass_interval _ _).1
  have wb0 : 0 ≤ weightB := (mass_interval _ _).1
  by_cases bad : drawnColor old bits x a = drawnColor old bits y b ∨ drawnHead bits x a = drawnHead bits y b
  · rw [if_pos bad,mul_one]
    have only := liveNomination_pair_mass_le_weight_mul old bits nonempty timePositive different a b
    have masses := mul_le_mul (liveNomination_mass_le_weight old bits nonempty timePositive a)
      (liveNomination_mass_le_weight old bits nonempty timePositive b)
      ((mass_interval (law) (liveNomination old bits b)).1) wa0
    have nonneg1 := (mass_interval (law) (fun ω => liveNomination old bits a ω ∧ liveNomination old bits b ω)).1
    have nonneg2 := mul_nonneg ((mass_interval (law) (liveNomination old bits a)).1)
      ((mass_interval (law) (liveNomination old bits b)).1)
    exact abs_le.mpr ⟨by linarith only [masses,nonneg1],by linarith only [only,nonneg2]⟩
  · rw [if_neg bad]
    have color : drawnColor old bits x a ≠ drawnColor old bits y b := fun yes => bad (.inl yes)
    have head : drawnHead bits x a ≠ drawnHead bits y b := fun yes => bad (.inr yes)
    have pair := nominated_retention_pair_mass old bits nonempty timePositive different a b
      (no_blockDraw_of_distinct_color_head old bits a b color head)
      (no_blockDraw_of_distinct_color_head old bits b a color.symm head.symm)
    have event :
        (fun ω => liveNomination old bits a ω ∧ liveNomination old bits b ω) =
          fun ω => ω x = a ∧ ω y = b ∧ retainedAt old bits ω x ∧ retainedAt old bits ω y := by
      funext ω
      simp [liveNomination,and_assoc,and_left_comm]
    rw [event,pair,liveNomination_mass_eq_weight,liveNomination_mass_eq_weight]
    change |weightA*weightB*pairSurvivalKernel old bits nonempty timePositive a b -
      (weightA*survivalKernel old bits a)*(weightB*survivalKernel old bits b)| ≤ _
    rw [show weightA*weightB*pairSurvivalKernel old bits nonempty timePositive a b -
        (weightA*survivalKernel old bits a)*(weightB*survivalKernel old bits b) =
      (weightA*weightB)*(pairSurvivalKernel old bits nonempty timePositive a b -
        survivalKernel old bits a*survivalKernel old bits b) by ring,
      abs_mul,abs_of_nonneg (mul_nonneg wa0 wb0)]
    exact mul_le_mul_of_nonneg_left (pairSurvivalKernel_error old bits nonempty timePositive different a b color head
      degree ρ0 marginal) (mul_nonneg wa0 wb0)

end
end WeakTotalColoring.VirtualColoring

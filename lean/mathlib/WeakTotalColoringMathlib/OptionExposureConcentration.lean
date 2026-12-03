import WeakTotalColoringMathlib.OptionGenericExposureBudget
import WeakTotalColoringMathlib.OptionLocalConcentration

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

/-- The three-pass exposure concentrates a bounded statistic determined
by the layout, when its accepted-class caps control its Hamming oscillation. -/
theorem exposure_statistic_tail (J : Graph (Fin n)) (layout : A.ExposureDesign)
    (small : p ≤ 1/4) (headBound : ∀ y, A.headLoad y ≤ 1)
    (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)
    (N cap : Nat) {β : ℚ} (βpos : 0 < β)
    (X : A.NarrowingDraw → ℚ) (validOffer : A.Outcome → Prop)
    (range : ∀ ω, 0 ≤ X ω ∧ X ω ≤ β*(N : ℚ))
    (primaryWeight : (∑ e ∈ layout.primary, A.weight e) ≤ 2*(N : ℚ))
    (primaryCount : ∀ a, validOffer a → (A.offersIn layout.primary a).card ≤ N*cap)
    (headCount : layout.heads.card ≤ N) (colorCount : layout.colors.card ≤ N)
    (hLip : ∀ a b : A.RoundCoordinates, validOffer (A.decodedOffers a) → validOffer (A.decodedOffers b) →
      |X (A.readNarrowingDraw a) - X (A.readNarrowingDraw b)| ≤
        β*(4*(cap : ℚ)+8)*hammingDistance a b)
    (reads : ∀ a b : A.NarrowingDraw,
      (∀ e ∈ layout.primary, A.accepted J e a.proposals = A.accepted J e b.proposals) →
      (∀ y ∈ layout.heads, a.headCoins y = b.headCoins y) →
      (∀ e ∈ layout.colors, a.colorCoins e = b.colorCoins e) →
      X a = X b)
    (z t : ℝ) (z0 : 0 < z) (t0 : 0 < t) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
    let M := (β : ℝ) * (N : ℝ)
    let K := (β : ℝ) * (4 * (cap : ℝ) + 8)
    let B := 4 * ((N : ℝ) + 1) * ((cap : ℝ) + 1)
    let bad := (A.proposalLaw p p0 p1).toReal.mass (fun ω => ¬ validOffer ω)
    Q.toReal.mass (fun ω => z + 2 * M * (bad + t) ≤ |(X ω : ℝ) - (Q.expectation X : ℝ)|) ≤
      2 * Real.exp (-(z ^ 2) / (2*(K^2 * B + K*z))) + bad/t + bad := by
  let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
  let trials := A.narrowCoordinateTrials p0 p1 acceptance heads colors
  let P := independentTrials trials
  let plan := A.exposurePlan J layout trials
  let Y := fun ω => X (A.readNarrowingDraw ω)
  let M := β * (N : ℚ)
  let K := β * (4*(cap : ℚ)+8)
  let B : ℝ := 4*((N : ℝ)+1)*((cap : ℝ)+1)
  let valid := fun ω => validOffer (A.decodedOffers ω)
  let supported := fun ω => ∃ w : ℚ, (ω,w) ∈ P.support ∧ 0 < w
  let good := fun ω => valid ω ∧ supported ω
  have base : plan.law = P := posterior_nil _ _
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have K0 : 0 < K := by dsimp [K]; positivity
  have B0 : 0 < B := by dsimp [B]; positivity
  have bound : plan.law.AlmostSure (fun ω => |Y ω| ≤ M) := by
    intro entry _ _
    have bounds := range (A.readNarrowingDraw entry.1)
    change |X (A.readNarrowingDraw entry.1)| ≤ M
    rw [abs_of_nonneg bounds.1]
    exact bounds.2
  have stable (a : A.RoundCoordinates) (ga : good a) (b : A.RoundCoordinates) (gb : good b) :
      |Y a - Y b| ≤ K * hammingDistance a b :=
    hLip a b ga.1 gb.1
  have determines (a : A.RoundCoordinates) (ga : good a) (b : A.RoundCoordinates) (_ : good b)
      (consistent : transcriptEvent (plan.terminalTranscript a) b = true) : Y b = Y a := by
    obtain ⟨w,member,positive⟩ := ga.2
    have eq := A.exposurePlan_terminal J layout trials a member positive
    change plan.terminalTranscript a = _ at eq
    rw [eq] at consistent
    obtain ⟨accept, heads, colors⟩ := A.exposureHistory_reads J layout a b consistent
    exact (reads (A.readNarrowingDraw a) (A.readNarrowingDraw b) accept heads colors).symm
  have budget : plan.law.toReal.AlmostSure (fun ω => good ω → (plan.hitBudget ω : ℝ) ≤ B) := by
    intro entry _ _ hg
    obtain ⟨w,member,positive⟩ := hg.2
    have b := A.exposure_budget J layout p0 p1 acceptance heads colors small headBound colorBound
      entry.1 member positive cap N primaryWeight
      (primaryCount (A.decodedOffers entry.1) hg.1) headCount colorCount
    change (plan.hitBudget entry.1 : ℝ) ≤ 4*((N : ℝ)+1)*((cap : ℝ)+1)
    exact_mod_cast b
  have badSame : plan.law.toReal.mass (fun ω => ¬good ω) =
      (A.proposalLaw p p0 p1).toReal.mass (fun ω => ¬validOffer ω) := by
    rw [base, ← A.coordinate_raw_proposal_mass p0 p1 acceptance heads colors]
    unfold RealFiniteProbability.mass
    apply P.toReal.expectation_congr_of_almostSure
    rw [almostSure_toReal]
    intro row hm hw
    have yes : supported row.1 := ⟨row.2,by cases row; simpa using hm,hw⟩
    simp [good, valid, yes]
  have means : plan.law.expectation Y = Q.expectation X := by
    rw [base]
    exact A.expectation_coordinate_narrowing p0 p1 acceptance heads colors X
  have result := plan.statistic_abs_tail Y good M K M0 K0 bound stable determines B z t B0 z0 t0 budget
  dsimp only at result
  rw [badSame, means, base] at result
  have extracted := A.coordinate_narrowing_mass p0 p1 acceptance heads colors
    (fun ω => z + 2*(M : ℝ)*((A.proposalLaw p p0 p1).toReal.mass
      (fun a => ¬validOffer a)+t) ≤ |(X ω : ℝ)-(Q.expectation X : ℝ)|)
  change P.toReal.mass _ = _ at extracted
  change P.toReal.mass (fun ω => z + 2*(M : ℝ)*((A.proposalLaw p p0 p1).toReal.mass
    (fun a => ¬validOffer a)+t) ≤ |(X (A.readNarrowingDraw ω) : ℝ)-(Q.expectation X : ℝ)|) ≤ _ at result
  rw [extracted] at result
  simpa only [M,K,B, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using result

end

end WeakTotalColoring.OptionTable




import WeakTotalColoringMathlib.OptionNarrowingLaw

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem color_neighbor_different_head {J : Graph (Fin n)} {e f : A.Id}
    (member : e ∈ A.colorNeighbors J (A.source f) (A.color f)) : A.head f ≠ A.head e := by
  intro h
  obtain ⟨adj, same⟩ := A.mem_colorNeighbors.mp member
  have eq := A.eq_of_head_color h.symm same
  rw [eq] at adj
  simp [Graph.Adj, J.loopless] at adj

private theorem clear_head_color_fail_union (J : Graph (Fin n)) (P : FiniteProbability A.AcceptanceDraw)
    (f : A.Id) :
    P.mass (fun ω => !(A.clearColor J (A.source f) (A.color f) ω) && A.clearHead J (A.head f) ω) ≤
      ∑ e ∈ A.colorNeighbors J (A.source f) (A.color f),
        P.mass (fun ω => A.accepted J e ω && A.clearHead J (A.head f) ω) := by
  let S := A.colorNeighbors J (A.source f) (A.color f)
  let B := fun e (ω : A.AcceptanceDraw) => A.accepted J e ω && A.clearHead J (A.head f) ω
  have layout : (fun ω => !(A.clearColor J (A.source f) (A.color f) ω) && A.clearHead J (A.head f) ω) =
      fun ω => decide (∃ e ∈ S, B e ω = true) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    simp only [clearColor, Bool.not_not, Bool.and_eq_true_iff, decide_eq_true_eq, B, S]
    constructor
    · rintro ⟨⟨e, em, eh⟩, h⟩
      exact ⟨e, em, eh, h⟩
    · rintro ⟨e, em, eh, h⟩
      exact ⟨⟨e, em, eh⟩, h⟩
  rw [layout]
  exact P.mass_exists_bool_finset_le S B

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (small : p ≤ 1/4)
variable {r t : ℚ} (r1 : r ≤ 1) (t1 : t ≤ 1)
variable (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ t)
variable {L : Nat} (Lpositive : 0 < L) (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)

include small r1 t1 headCap colorCap Lpositive sizes in
/-- Calibrate all three families of coins in the actual narrowing
experiment. The head law is exact, and each individual option passes
both tests with probability sR times sP. -/
theorem exists_calibrated_narrowing_law
    (secondPositive : 0 < 1 - (p * (1 - 2 * p)) * t - 88 / (L : ℚ)) :
    let ρ := p * (1 - 2 * p)
    let sR := 1 - ρ * r
    let sP := 1 - ρ * t - 88 / (L : ℚ)
    ∃ acceptance : A.Id → FiniteProbability Bool, ∃ head : Fin n → FiniteProbability Bool,
      ∃ color : A.Id → FiniteProbability Bool,
        let P := A.acceptanceRound acceptance p p0.le p1
        let Q := A.narrowingLaw P head color
        (∀ e, P.mass (A.accepted J e) = ρ * A.weight e) ∧
        (∀ y, Q.mass (fun ω => A.headSurvives J ω y) = sR) ∧
        (∀ f, Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f) = sR * sP) := by
  let ρ := p * (1 - 2 * p)
  let sR := 1 - ρ * r
  let sP := 1 - ρ * t - 88 / (L : ℚ)
  have positiveMargin : 0 < 1 - 2 * p := by linarith only [small]
  have rho0 : 0 < ρ := mul_pos p0 positiveMargin
  have rho1 : ρ ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [p0] : 1 - 2 * p ≤ 1) p0.le
    rw [mul_one] at h
    exact h.trans small
  have lower : 1/2 ≤ sR := by
    have h := mul_le_mul_of_nonneg_left r1 rho0.le
    dsimp [sR]
    linarith only [h, rho1]
  have headOne (y : Fin n) := (headCap y).trans r1
  have colorOne (x : Fin n) (c : Fin q) := (colorCap x c).trans t1
  obtain ⟨acceptance, marginal⟩ := A.exists_accepted_marginals J p0.le p1 positiveMargin headOne colorOne
  let P := A.acceptanceRound acceptance p p0.le p1
  have sRpos : 0 < sR := by linarith only [lower]
  obtain ⟨head, headMass⟩ := A.exists_head_retention_coins (J := J) P ρ marginal rho0.le headCap sRpos
  have headFormula (y : Fin n) : P.mass (A.clearHead J y) * (head y).mass id = sR :=
    (A.singleHead_survival_mass J P head y).symm.trans (headMass y)
  have second (f : A.Id) :
      sR * sP ≤ P.mass (A.clearBoth J f) * (head (A.head f)).mass id := by
    let y := A.head f
    let S := A.colorNeighbors J (A.source f) (A.color f)
    let H := P.mass (A.clearHead J y)
    let α := (head y).mass id
    let η := 44 / (L : ℚ)
    have eta0 : 0 ≤ η := by dsimp [η]; positivity
    have α0 : 0 ≤ α := mass_nonneg _ _
    have α1 : α ≤ 1 := mass_le_one _ _
    have H0 : 0 ≤ H := mass_nonneg _ _
    have each (e : A.Id) (em : e ∈ S) :
        P.mass (fun ω => A.accepted J e ω && A.clearHead J y ω) ≤ ρ * A.weight e * (H + η) := by
      have w0 : 0 < A.weight e := by
        unfold weight
        exact one_div_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt e.2.isLt)
      have epos : 0 < P.mass (A.accepted J e) := by rw [marginal]; exact mul_pos rho0 w0
      have different := A.color_neighbor_different_head em
      have compare := A.clearHead_acceptance_correlation J p0.le p1 acceptance small Lpositive sizes
        headOne colorOne e y different epos
      dsimp only at compare
      rw [marginal e] at compare
      have up := (abs_le.mp compare).2
      change P.mass _ - ρ * A.weight e * H ≤ ρ * A.weight e * η at up
      calc
        _ ≤ ρ * A.weight e * H + ρ * A.weight e * η := by linarith only [up]
        _ = _ := by ring
    have sum : ∑ e ∈ S, P.mass (fun ω => A.accepted J e ω && A.clearHead J y ω) ≤ ρ * t * (H + η) := by
      calc
        _ ≤ ∑ e ∈ S, ρ * A.weight e * (H + η) := Finset.sum_le_sum each
        _ = ρ * (∑ e ∈ S, A.weight e) * (H + η) := by simp only [Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (colorCap (A.source f) (A.color f)) rho0.le) (add_nonneg H0 eta0)
    have miss := (A.clear_head_color_fail_union J P f).trans sum
    have partition := P.mass_partition (A.clearHead J y) (A.clearColor J (A.source f) (A.color f))
    have eClean : (fun ω => A.clearColor J (A.source f) (A.color f) ω && A.clearHead J y ω) =
        A.clearBoth J f := by funext ω; exact Bool.and_comm _ _
    rw [eClean] at partition
    change _ + P.mass (A.clearBoth J f) = H at partition
    have raw : H - ρ * t * (H + η) ≤ P.mass (A.clearBoth J f) := by linarith only [miss, partition]
    have multiplied := mul_le_mul_of_nonneg_right raw α0
    have prob : H * α = sR := headFormula y
    have error : ρ * t * η * α ≤ η := by
      have b := mul_le_mul_of_nonneg_left t1 rho0.le
      have cap : ρ * t ≤ 1 := by linarith only [b, rho1]
      calc
        _ ≤ (1 : ℚ) * η * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right cap eta0) α1 α0 (mul_nonneg zero_le_one eta0)
        _ = _ := by ring
    have allowance : η ≤ sR * (88 / (L : ℚ)) := by
      calc
        _ = (1/2 : ℚ) * (88 / (L : ℚ)) := by dsimp [η]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right lower (by positivity)
    have expanded : (H - ρ * t * (H + η)) * α =
        sR * (1 - ρ * t) - ρ * t * η * α := by
      calc
        _ = H * α * (1 - ρ * t) - ρ * t * η * α := by ring
        _ = _ := by rw [prob]
    change sR * (1 - ρ * t - 88 / (L : ℚ)) ≤ P.mass (A.clearBoth J f) * α
    rw [expanded] at multiplied
    calc
      _ = sR * (1 - ρ * t) - sR * (88 / (L : ℚ)) := by ring
      _ ≤ sR * (1 - ρ * t) - ρ * t * η * α := sub_le_sub_left (error.trans allowance) _
      _ ≤ _ := multiplied
  have eachColor (f : A.Id) : ∃ C : FiniteProbability Bool,
      P.mass (A.clearBoth J f) * (head (A.head f)).mass id * C.mass id = sR * sP := by
    let B := P.product (head (A.head f))
    let ev := fun (ω : A.AcceptanceDraw × Bool) => (!(A.headTaken J (A.head f) ω.1) && ω.2) &&
      A.clearColor J (A.source f) (A.color f) ω.1
    have exactMass : B.mass ev = P.mass (A.clearBoth J f) * (head (A.head f)).mass id :=
      A.singleHead_rawBoth_mass J P head f
    have ge : sR * sP ≤ B.mass ev := by rw [exactMass]; exact second f
    have positive : 0 < sR * sP := mul_pos sRpos secondPositive
    obtain ⟨m,m0,m1,value⟩ := B.thinning_parameter ev (sR * sP) (positive.trans_le ge) positive.le ge
    refine ⟨bernoulli m m0 m1, ?_⟩
    have coin : (bernoulli m m0 m1).mass id = m := by
      unfold FiniteProbability.mass
      rw [expectation_bernoulli]
      simp
    rw [← exactMass, coin]
    exact value
  let color := fun f => Classical.choose (eachColor f)
  refine ⟨acceptance, head, color, marginal, ?_, ?_⟩
  · intro y
    have h := A.narrowingLaw_head_mass J P head color y (fun _ => true)
    simpa only [Bool.true_and] using h.trans (headFormula y)
  · intro f
    have h := A.narrowingLaw_both_mass J P head color f (fun _ => true)
    simpa only [Bool.true_and] using h.trans (Classical.choose_spec (eachColor f))

end

end WeakTotalColoring.OptionTable


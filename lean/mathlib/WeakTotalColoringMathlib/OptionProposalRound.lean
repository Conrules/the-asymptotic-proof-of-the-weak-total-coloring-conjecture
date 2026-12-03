import WeakTotalColoringMathlib.FractionalOptions
import WeakTotalColoring.Options
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
open FiniteProbability
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

abbrev Outcome := ∀ x : Fin n, Option (Fin (A.row x).length)

def rowProposal (size : Nat) (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    FiniteProbability (Option (Fin size)) :=
  if h : 0 < size then
    (bernoulli p p0 p1).bind fun yes =>
      if yes then (uniformFin size h).map some else point none
  else point none

theorem rowProposal_mass (size : Nat) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (i : Fin size) :
    (rowProposal size p p0 p1).mass (fun x => decide (x = some i)) = p / (size : ℚ) := by
  have sizePos : 0 < size := Nat.zero_lt_of_lt i.isLt
  rw [rowProposal, dif_pos sizePos]
  unfold FiniteProbability.mass
  rw [expectation_bind, expectation_bernoulli]
  have h : (uniformFin size sizePos).expectation (fun j => if decide (some j = some i) then 1 else 0) =
      ((size : ℚ)⁻¹) := by
    change (uniformFin size sizePos).mass (fun j => decide (some j = some i)) = _
    have eq : (fun j : Fin size => decide (some j = some i)) = fun j => decide (j = i) := by
      funext j
      simp
    rw [eq, uniformFin_mass_eq, one_div]
  simp only [Bool.false_eq_true, if_false, if_true, expectation_point, reduceCtorEq, decide_false, mul_zero,
    add_zero, expectation_map, h]
  exact (div_eq_mul_inv p (size : ℚ)).symm

def proposalLaw (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : FiniteProbability A.Outcome :=
  independentTrials (fun x => rowProposal (A.row x).length p p0 p1)

def proposed (e : A.Id) (outcome : A.Outcome) : Bool :=
  decide (outcome e.1 = some e.2)

theorem proposal_mass {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id) :
    (A.proposalLaw p p0 p1).mass (A.proposed e) = p * A.weight e := by
  have h := mass_coordinate (fun x : Fin n => rowProposal (A.row x).length p p0 p1)
    e.1 (fun r => decide (r = some e.2))
  change (A.proposalLaw p p0 p1).mass (A.proposed e) = _ at h ⊢
  rw [h, rowProposal_mass]
  unfold weight
  ring

def competitors (J : Graph (Fin n)) (e : A.Id) : Finset A.Id :=
  Finset.univ.filter (A.Competes J e)

def isolated (J : Graph (Fin n)) (e : A.Id) (outcome : A.Outcome) : Bool :=
  !((A.competitors J e).toList.any (fun f => A.proposed f outcome))

theorem isolated_no_competitor {J : Graph (Fin n)} {e f : A.Id} {ω : A.Outcome}
    (clear : A.isolated J e ω = true) (other : A.Competes J e f) :
    A.proposed f ω = false := by
  have listed : f ∈ (A.competitors J e).toList :=
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, other⟩)
  have nothing : ((A.competitors J e).toList.any (fun f => A.proposed f ω)) = false := by
    unfold isolated at clear
    cases h : ((A.competitors J e).toList.any (fun f => A.proposed f ω)) <;> simp [h] at clear ⊢
  rcases Bool.eq_false_or_eq_true (A.proposed f ω) with h | h
  · have found : ((A.competitors J e).toList.any (fun f => A.proposed f ω)) = true :=
      List.any_eq_true.mpr ⟨f, listed, h⟩
    rw [nothing] at found
    contradiction
  · exact h

private theorem proposal_depends (e : A.Id) :
    FiniteProbability.DependsOn (A.proposed e) (fun x => x = A.source e) := by
  intro a b agree
  unfold proposed
  rw [agree e.1 rfl]

private theorem isolation_depends (J : Graph (Fin n)) (e : A.Id) :
    FiniteProbability.DependsOn (A.isolated J e) (fun x => x ≠ A.source e) := by
  intro a b agree
  unfold isolated
  apply congrArg Bool.not
  have same (f : A.Id) (listed : f ∈ (A.competitors J e).toList) : A.proposed f a = A.proposed f b := by
    have mem := (Finset.mem_filter.mp (Finset.mem_toList.mp listed)).2
    unfold proposed
    rw [agree f.1 (Ne.symm mem.1)]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨f, listed, h⟩
    exact ⟨f, listed, (same f listed).symm.trans h⟩
  · rintro ⟨f, listed, h⟩
    exact ⟨f, listed, (same f listed).trans h⟩

private theorem weight_nonneg (e : A.Id) : 0 ≤ A.weight e := by unfold weight; positivity

theorem sum_competitors_le (J : Graph (Fin n)) (e : A.Id) :
    (∑ f ∈ A.competitors J e, A.weight f) ≤
      A.headLoad (A.head e) + A.conflictLoad J (A.source e) (A.color e) := by
  let S := A.headOptions (A.head e)
  let T := A.colorNeighbors J (A.source e) (A.color e)
  have subset : A.competitors J e ⊆ S ∪ T := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2.2 with head | c
    · exact Finset.mem_union_left _ (A.mem_headOptions.mpr head.symm)
    · exact Finset.mem_union_right _ (A.mem_colorNeighbors.mpr ⟨c.1, c.2.symm⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg subset (fun f _ _ => A.weight_nonneg f)).trans ?_
  have union := Finset.sum_union_inter (f := A.weight) (s₁ := S) (s₂ := T)
  have nonneg := Finset.sum_nonneg (s := S ∩ T) (fun f _ => A.weight_nonneg f)
  unfold headLoad conflictLoad
  change (∑ f ∈ S ∪ T, A.weight f) ≤ (∑ f ∈ S, A.weight f) + ∑ f ∈ T, A.weight f
  linarith only [union, nonneg]

private theorem isolation_mass_lower (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (r : ∀ y, A.headLoad y ≤ 1) (t : ∀ x c, A.conflictLoad J x c ≤ 1) (e : A.Id) :
    1 - 2 * p ≤ (A.proposalLaw p p0 p1).mass (A.isolated J e) := by
  let P := A.proposalLaw p p0 p1
  let fs := (A.competitors J e).toList
  let checks := fs.map A.proposed
  have mass : (checks.map P.mass).sum = p * (∑ f ∈ A.competitors J e, A.weight f) := by
    unfold checks
    rw [List.map_map]
    have weights : (fun f : A.Id => P.mass (A.proposed f)) = fun f => p * A.weight f :=
      funext (A.proposal_mass p0 p1)
    rw [show (P.mass ∘ A.proposed) = (fun f => p * A.weight f) from weights,
      ← List.sum_toFinset _ (Finset.nodup_toList _), show fs.toFinset = A.competitors J e from Finset.toList_toFinset _,
      Finset.mul_sum]
  have lower := A.sum_competitors_le J e
  have w : (∑ f ∈ A.competitors J e, A.weight f) ≤ 2 :=
    lower.trans (by linarith only [r (A.head e), t (A.source e) (A.color e)])
  have h : (checks.map P.mass).sum ≤ 2 * p := by
    rw [mass]
    nlinarith only [mul_le_mul_of_nonneg_left w p0]
  have bound := Options.isolation_mass_ge P checks p h
  change 1 - 2 * p ≤ P.mass (fun ω => !((A.competitors J e).toList.any (fun f => A.proposed f ω)))
  simpa only [checks, fs, List.any_map, Function.comp_def] using bound

/-- The proposal of (e) is independent of the other sources' decision
whether it is isolated. This gives an exact calibrating acceptance coin
for every current option. -/
theorem exists_option_acceptance_coins (J : Graph (Fin n)) {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (small : 0 < 1 - 2 * p)
    (headCapacity : ∀ y, A.headLoad y ≤ 1) (colorCapacity : ∀ x c, A.conflictLoad J x c ≤ 1) :
    ∃ coins : A.Id → FiniteProbability Bool,
      ∀ e, ((A.proposalLaw p p0 p1).product (coins e)).mass
        (fun ω => (A.proposed e ω.1 && A.isolated J e ω.1) && ω.2) =
          (p * (1 - 2 * p)) * A.weight e := by
  have each (e : A.Id) : ∃ coin : FiniteProbability Bool,
      ((A.proposalLaw p p0 p1).product coin).mass
        (fun ω => (A.proposed e ω.1 && A.isolated J e ω.1) && ω.2) =
          (p * (1 - 2 * p)) * A.weight e := by
    have independent := mass_and_of_disjoint_coordinates
      (fun x => rowProposal (A.row x).length p p0 p1) (A.proposed e) (A.isolated J e)
      (fun x => x = A.source e) (fun x => x ≠ A.source e) (A.proposal_depends e) (A.isolation_depends J e)
      (fun _ eq ne => ne eq)
    obtain ⟨coin, h⟩ := Options.exists_equalized_isolation_coin
      (A.proposalLaw p p0 p1) (A.proposed e) (A.isolated J e) p small
      (A.isolation_mass_lower J p0 p1 headCapacity colorCapacity e) independent
    refine ⟨coin, h.trans ?_⟩
    rw [A.proposal_mass p0 p1]
    ring
  exact ⟨fun e => Classical.choose (each e), fun e => Classical.choose_spec (each e)⟩

/-- A simultaneous field of all acceptance coins is independent of the
proposal outcome, and its coordinates have their prescribed laws. -/
def coinField (coins : A.Id → FiniteProbability Bool) : FiniteProbability (A.Id → Bool) :=
  let eq := Fintype.equivFin A.Id
  (independentTrials (fun j => coins (eq.symm j))).map fun ω e => ω (eq e)

theorem coinField_mass (coins : A.Id → FiniteProbability Bool) (e : A.Id) :
    (A.coinField coins).mass (fun ω => ω e) = (coins e).mass id := by
  unfold coinField
  rw [FiniteProbability.mass_map]
  let eq := Fintype.equivFin A.Id
  change (independentTrials (fun j => coins (eq.symm j))).mass (fun ω => id (ω (eq e))) = _
  rw [mass_coordinate, eq.symm_apply_apply]

def acceptanceRound (coins : A.Id → FiniteProbability Bool) (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    FiniteProbability (A.Outcome × (A.Id → Bool)) :=
  (A.proposalLaw p p0 p1).product (A.coinField coins)

def accepted (J : Graph (Fin n)) (e : A.Id) (ω : A.Outcome × (A.Id → Bool)) : Bool :=
  (A.proposed e ω.1 && A.isolated J e ω.1) && ω.2 e

/-- The calibrated coins can be run together, with the required
per-option expectation in the single product experiment. -/
theorem exists_accepted_marginals (J : Graph (Fin n)) {p : ℚ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (small : 0 < 1 - 2 * p)
    (headCapacity : ∀ y, A.headLoad y ≤ 1) (colorCapacity : ∀ x c, A.conflictLoad J x c ≤ 1) :
    ∃ coins : A.Id → FiniteProbability Bool, ∀ e,
      (A.acceptanceRound coins p p0 p1).mass (A.accepted J e) =
        (p * (1 - 2 * p)) * A.weight e := by
  obtain ⟨coins, calibrated⟩ := A.exists_option_acceptance_coins J p0 p1 small headCapacity colorCapacity
  refine ⟨coins, fun e => ?_⟩
  have eq (ω : A.Outcome) : (A.coinField coins).mass (fun x => (A.proposed e ω && A.isolated J e ω) && x e) =
      (coins e).mass (fun x => (A.proposed e ω && A.isolated J e ω) && x) := by
    cases hc : A.proposed e ω && A.isolated J e ω
    · simp [FiniteProbability.mass_const]
    · change (A.coinField coins).mass (fun x => x e) = (coins e).mass id
      exact A.coinField_mass coins e
  unfold acceptanceRound accepted
  rw [mass_product]
  simp_rw [eq]
  exact (FiniteProbability.mass_product _ _ _).symm.trans (calibrated e)

theorem accepted_not_competitors {J : Graph (Fin n)} {e f : A.Id} {ω : A.Outcome × (A.Id → Bool)}
    (he : A.accepted J e ω = true) (hf : A.accepted J f ω = true) : ¬ A.Competes J e f := by
  intro inter
  have clean : A.isolated J e ω.1 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).2
  have raw : A.proposed f ω.1 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  have no := A.isolated_no_competitor clean inter
  rw [no] at raw
  contradiction

end

end WeakTotalColoring.OptionTable


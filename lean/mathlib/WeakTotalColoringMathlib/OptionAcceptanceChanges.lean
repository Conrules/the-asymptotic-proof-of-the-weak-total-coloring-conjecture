import WeakTotalColoringMathlib.OptionAcceptanceCoupling
import WeakTotalColoringMathlib.OptionCouplingRates

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def oldOffer (g : A.Id) (ω : A.CoupledOffers) : Bool :=
  A.proposed g (A.originalOffers ω)

def newOffer (g : A.Id) (ω : A.CoupledOffers) : Bool :=
  A.proposed g (A.conditionedOffers ω)

def insertedOffer (g : A.Id) (ω : A.CoupledOffers) : Bool :=
  !(A.oldOffer g ω) && A.newOffer g ω

def possibleDisturbance (J : Graph (Fin n)) (e g : A.Id) (ω : A.CoupledOffers) : Bool :=
  A.insertedOffer g ω ||
    (decide (∃ f ∈ A.possibleRemovals J e g, (A.oldOffer g ω && A.oldOffer f ω) = true) ||
      decide (∃ f ∈ A.possibleInsertions J e g, (A.oldOffer g ω && A.insertedOffer f ω) = true))

private theorem mass_product_first (P : FiniteProbability A.CoupledOffers)
    (Q : FiniteProbability (A.Id → Bool)) (test : A.CoupledOffers → Bool) :
    (P.product Q).mass (fun w => test w.1) = P.mass test := by
  rw [mass_product]
  simp only [mass_const, expectation_indicator]

private theorem product_almostSure_first (P : FiniteProbability A.CoupledOffers)
    (Q : FiniteProbability (A.Id → Bool)) (test : A.CoupledOffers → Prop)
    (h : P.AlmostSure test) : (P.product Q).AlmostSure (fun w => test w.1) := by
  apply almostSure_bind
  intro x hx hw
  apply almostSure_map
  exact fun _ _ _ => h x hx hw

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id)
variable (positive : ∀ x, 0 < (A.rowTrials p p0 p1 x).mass (A.offerTest J e x))

private theorem old_and_other_site (g f : A.Id) (different : A.source g ≠ A.source f)
    (localTest : Option (Fin (A.row f.1).length) × Option (Fin (A.row f.1).length) → Bool) :
    (A.offerCoupling J p0 p1 e positive).mass (fun ω => A.oldOffer g ω && localTest (ω f.1)) =
      (p * A.weight g) * (A.offerCoupling J p0 p1 e positive).mass (fun ω => localTest (ω f.1)) := by
  let T := A.offerCouplingTrials J p0 p1 e positive
  let hit := fun (x : Option (Fin (A.row g.1).length) × Option (Fin (A.row g.1).length)) =>
    decide (x.1 = some g.2)
  change (independentTrials T).mass (fun ω => hit (ω g.1) && localTest (ω f.1)) =
    (p * A.weight g) * (independentTrials T).mass (fun ω => localTest (ω f.1))
  rw [mass_two_coordinates T different hit localTest, mass_coordinate T f.1 localTest,
    ← mass_coordinate T g.1 hit]
  congr 1
  exact A.mixture_old_proposal_mass J p0 p1 e positive g

private theorem weight_nonneg (g : A.Id) : 0 ≤ A.weight g := by unfold weight; positivity

private theorem possibleDisturbance_bound (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (heads : ∀ y, A.headLoad y ≤ 1) (colors : ∀ x c, A.conflictLoad J x c ≤ 1)
    (g : A.Id) (differentSources : A.source e ≠ A.source g)
    (differentHeads : A.head e ≠ A.head g) (differentColors : A.color e ≠ A.color g) :
    (A.offerCoupling J p0 p1 e positive).mass (A.possibleDisturbance J e g) ≤
      16 * A.weight g / (L : ℚ) := by
  let P := A.offerCoupling J p0 p1 e positive
  let removals := A.possibleRemovals J e g
  let insertions := A.possibleInsertions J e g
  let rem := fun f (ω : A.CoupledOffers) => A.oldOffer g ω && A.oldOffer f ω
  let ins := fun f (ω : A.CoupledOffers) => A.oldOffer g ω && A.insertedOffer f ω
  have lpos : 0 < (L : ℚ) := by exact_mod_cast Lpositive
  have wg := A.weight_nonneg g
  have rho : p * A.weight g ≤ A.weight g := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right p1 wg
  have loss (f : A.Id) (hf : f ∈ removals) :
      P.mass (rem f) ≤ A.weight g / (L : ℚ) := by
    have comp := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have prod := A.old_and_other_site J p0 p1 e positive g f comp.1
      (fun x => decide (x.1 = some f.2))
    change P.mass (rem f) = (p * A.weight g) * P.mass (A.oldOffer f) at prod
    have oldMass : P.mass (A.oldOffer f) = p * A.weight f :=
      A.mixture_old_proposal_mass J p0 p1 e positive f
    rw [prod, oldMass]
    have wf := A.weight_nonneg f
    have rhoF : p * A.weight f ≤ 1 / (L : ℚ) :=
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right p1 wf :
        p * A.weight f ≤ A.weight f).trans (A.option_weight_le_inverse Lpositive sizes f)
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul rho rhoF (mul_nonneg p0 wf) wg
  have gain (f : A.Id) (hf : f ∈ insertions) :
      P.mass (ins f) ≤ A.weight g * (4 * A.weight f / (L : ℚ)) := by
    have comp := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have away := (Finset.mem_filter.mp hf).2
    have prod := A.old_and_other_site J p0 p1 e positive g f comp.1
      (fun x => !decide (x.1 = some f.2) && decide (x.2 = some f.2))
    change P.mass (ins f) = (p * A.weight g) * P.mass (A.insertedOffer f) at prod
    rw [prod]
    exact mul_le_mul rho (A.mixture_inserted_mass_le J p0 p1 e positive small Lpositive sizes f away)
      (P.mass_nonneg _) wg
  have remSum : ∑ f ∈ removals, P.mass (rem f) ≤ 4 * A.weight g / (L : ℚ) := by
    calc
      _ ≤ ∑ f ∈ removals, A.weight g / (L : ℚ) := Finset.sum_le_sum loss
      _ = (removals.card : ℚ) * (A.weight g / (L : ℚ)) := by simp
      _ ≤ 4 * (A.weight g / (L : ℚ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast A.possibleRemovals_card_le_four J differentHeads differentColors)
          (div_nonneg wg lpos.le)
      _ = _ := by ring
  have insWeight : ∑ f ∈ insertions, A.weight f ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun f _ _ => A.weight_nonneg f)).trans ?_
    exact (A.sum_competitors_le J g).trans (by
      linarith only [heads (A.head g), colors (A.source g) (A.color g)])
  have insSum : ∑ f ∈ insertions, P.mass (ins f) ≤ 8 * A.weight g / (L : ℚ) := by
    calc
      _ ≤ ∑ f ∈ insertions, A.weight g * (4 * A.weight f / (L : ℚ)) := Finset.sum_le_sum gain
      _ = A.weight g * (4 * (∑ f ∈ insertions, A.weight f) / (L : ℚ)) := by
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      _ ≤ A.weight g * (4 * 2 / (L : ℚ)) := by
        gcongr
      _ = _ := by ring
  let R : A.CoupledOffers → Bool := fun ω => decide (∃ f ∈ removals, rem f ω = true)
  let S : A.CoupledOffers → Bool := fun ω => decide (∃ f ∈ insertions, ins f ω = true)
  have first : P.mass (A.insertedOffer g) ≤ 4 * A.weight g / (L : ℚ) :=
    A.mixture_inserted_mass_le J p0 p1 e positive small Lpositive sizes g (Ne.symm differentSources)
  have second := (P.mass_exists_bool_finset_le removals rem).trans remSum
  have third := (P.mass_exists_bool_finset_le insertions ins).trans insSum
  change P.mass R ≤ _ at second
  change P.mass S ≤ _ at third
  change P.mass (fun ω => A.insertedOffer g ω || (R ω || S ω)) ≤ _
  refine (P.mass_or_le _ _).trans ?_
  have union := P.mass_or_le R S
  calc
    _ ≤ P.mass (A.insertedOffer g) + (P.mass R + P.mass S) := add_le_add le_rfl union
    _ ≤ 4 * A.weight g / (L : ℚ) + (4 * A.weight g / (L : ℚ) + 8 * A.weight g / (L : ℚ)) :=
      add_le_add first (add_le_add second third)
    _ = _ := by ring

/-- Away from the forced source, head and color, the acceptance
indicator changes with probability at most a constant times its old
option weight divided by the minimum row size. -/
theorem acceptance_disagreement_nonexceptional (coins : A.Id → FiniteProbability Bool)
    (acceptedPositive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e))
    (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (heads : ∀ y, A.headLoad y ≤ 1) (colors : ∀ x c, A.conflictLoad J x c ≤ 1)
    (g : A.Id) (differentSources : A.source e ≠ A.source g)
    (differentHeads : A.head e ≠ A.head g) (differentColors : A.color e ≠ A.color g) :
    (A.acceptanceCoupling J p0 p1 e coins acceptedPositive).mass (fun ω =>
      decide (A.accepted J g (A.originalRound ω) ≠ A.accepted J g (A.conditionedRound e ω))) ≤
        16 * A.weight g / (L : ℚ) := by
  let pos := A.offerTest_positive_of_accept J p0 p1 e coins acceptedPositive
  let P := A.offerCoupling J p0 p1 e pos
  let Q := A.coinField coins
  let K := P.product Q
  let event := fun (ω : A.AcceptancePair) =>
    decide (A.accepted J g (A.originalRound ω) ≠ A.accepted J g (A.conditionedRound e ω))
  have same : g ≠ e := fun h => differentSources (congrArg A.source h.symm)
  have good := A.product_almostSure_first P Q _ (A.offerCoupling_almostSure J p0 p1 e pos)
  have deterministic : K.AlmostSure (fun ω => event ω = true → A.possibleDisturbance J e g ω.1 = true) :=
    good.mono fun ω ok hit => by
      have h := of_decide_eq_true hit
      have stableCoin : A.accepted J g (A.conditionedRound e ω) =
          A.accepted J g (A.conditionedOffers ω.1, ω.2) := by
        simp [accepted, conditionedRound, forceCoin, same]
      rw [stableCoin] at h
      have cases := A.acceptance_change_cases J differentSources differentHeads differentColors
        (A.originalOffers ω.1) (A.conditionedOffers ω.1) ω.2 ok h
      unfold possibleDisturbance
      rcases cases with new | ⟨before, removed | inserted⟩
      · simp [insertedOffer, oldOffer, newOffer, new.1, new.2]
      · obtain ⟨f, mem, triggered⟩ := removed
        have found : ∃ f ∈ A.possibleRemovals J e g, (A.oldOffer g ω.1 && A.oldOffer f ω.1) = true :=
          ⟨f, mem, Bool.and_eq_true_iff.mpr ⟨before, triggered⟩⟩
        exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true found))))
      · obtain ⟨f, mem, absent, triggered⟩ := inserted
        have changed : A.insertedOffer f ω.1 = true := by simp [insertedOffer, oldOffer, newOffer, absent, triggered]
        have found : ∃ f ∈ A.possibleInsertions J e g, (A.oldOffer g ω.1 && A.insertedOffer f ω.1) = true :=
          ⟨f, mem, Bool.and_eq_true_iff.mpr ⟨before, changed⟩⟩
        exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true found))))
  calc
    _ ≤ K.mass (fun ω => A.possibleDisturbance J e g ω.1) :=
      K.mass_mono_of_almostSure event _ deterministic
    _ = P.mass (A.possibleDisturbance J e g) := A.mass_product_first P Q _
    _ ≤ _ := A.possibleDisturbance_bound J p0 p1 e pos small Lpositive sizes heads colors g
      differentSources differentHeads differentColors

/-- Even exceptional options distinct from the forced option can
change their acceptance only when they appear in one copy. -/
theorem acceptance_disagreement_exceptional (coins : A.Id → FiniteProbability Bool)
    (acceptedPositive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e))
    (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (g : A.Id) (notForced : g ≠ e) :
    (A.acceptanceCoupling J p0 p1 e coins acceptedPositive).mass (fun ω =>
      decide (A.accepted J g (A.originalRound ω) ≠ A.accepted J g (A.conditionedRound e ω))) ≤
        3 / (L : ℚ) := by
  let pos := A.offerTest_positive_of_accept J p0 p1 e coins acceptedPositive
  let P := A.offerCoupling J p0 p1 e pos
  let Q := A.coinField coins
  let K := P.product Q
  let event := fun (ω : A.AcceptancePair) =>
    decide (A.accepted J g (A.originalRound ω) ≠ A.accepted J g (A.conditionedRound e ω))
  have covers : K.mass event ≤ K.mass (fun ω => A.oldOffer g ω.1 || A.newOffer g ω.1) := by
    apply K.mass_mono
    intro ω diff
    cases old : A.oldOffer g ω.1 <;> cases new : A.newOffer g ω.1
    · have old' : A.proposed g (A.originalOffers ω.1) = false := old
      have new' : A.proposed g (A.conditionedOffers ω.1) = false := new
      simp [event, accepted, originalRound, conditionedRound, old', new'] at diff
    · rfl
    · rfl
    · rfl
  have newMass : P.mass (A.newOffer g) ≤ 2 * p * A.weight g := by
    by_cases different : A.source g ≠ A.source e
    · exact A.mixture_new_proposal_mass_le J p0 p1 e pos small g different
    · have zero : P.mass (A.newOffer g) = 0 := by
        change P.expectation (fun ω => if A.newOffer g ω then 1 else 0) = _
        rw [← P.expectation_const 0]
        apply P.expectation_congr_of_almostSure
        exact (A.offerCoupling_almostSure J p0 p1 e pos).mono fun ω ok => by
          have eh : A.proposed e (A.conditionedOffers ω) = true := by
            have h := (ok (A.source e)).1
            apply decide_eq_true
            simpa [offerTest, conditionedOffers] using h
          have absent : A.newOffer g ω = false := Bool.eq_false_iff.mpr fun hg =>
            notForced (A.offered_at_same_source_eq hg eh (not_ne_iff.mp different))
          simp [absent]
      rw [zero]
      exact mul_nonneg (mul_nonneg (by norm_num) p0) (A.weight_nonneg g)
  calc
    _ ≤ K.mass (fun ω => A.oldOffer g ω.1 || A.newOffer g ω.1) := covers
    _ = P.mass (fun ω => A.oldOffer g ω || A.newOffer g ω) :=
      A.mass_product_first P Q (fun ω => A.oldOffer g ω || A.newOffer g ω)
    _ ≤ P.mass (A.oldOffer g) + P.mass (A.newOffer g) := P.mass_or_le _ _
    _ ≤ p * A.weight g + 2 * p * A.weight g := by
      have oldMass : P.mass (A.oldOffer g) = p * A.weight g :=
        A.mixture_old_proposal_mass J p0 p1 e pos g
      rw [oldMass]
      exact add_le_add le_rfl newMass
    _ ≤ 3 / (L : ℚ) := by
      have h : p * A.weight g ≤ 1 / (L : ℚ) := by
        have pw := mul_le_mul_of_nonneg_right p1 (A.weight_nonneg g)
        rw [one_mul] at pw
        exact pw.trans (A.option_weight_le_inverse Lpositive sizes g)
      calc
        _ = 3 * (p * A.weight g) := by ring
        _ ≤ 3 * (1 / (L : ℚ)) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by ring

end

end WeakTotalColoring.OptionTable


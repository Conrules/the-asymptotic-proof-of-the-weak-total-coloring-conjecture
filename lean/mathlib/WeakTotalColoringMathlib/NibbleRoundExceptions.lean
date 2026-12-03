import WeakTotalColoringMathlib.NibbleExpectations
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

private theorem exp_half_le_two : Real.exp (1/2 : ℝ) ≤ 2 := by
  have lower : (1/2 : ℝ) ≤ Real.exp (-(1/2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1/2 : ℝ))]
  rw [Real.exp_neg] at lower
  have upper := mul_le_mul_of_nonneg_right lower (Real.exp_pos (1/2 : ℝ)).le
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at upper
  linarith

/-- A proposal test of mean at most one exceeds a cap Q ≥ 4 with
probability at most exp(−Q/4). -/
theorem proposal_test_tail (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c)
    (p1 : ∀ c, p c ≤ 1) (tests : Finset (Fin n)) {Q : Nat} (cutoff : 4 ≤ Q)
    (mean : ∑ c ∈ tests, p c ≤ 1) :
    (bernoulliTrials p p0 p1).mass (fun x => (Q : ℝ) < sampledCount tests x) ≤
      Real.exp (-(Q : ℝ)/4) := by
  let P := bernoulliTrials p p0 p1
  have mean0 : 0 ≤ ∑ c ∈ tests, p c := Finset.sum_nonneg (fun c _ => p0 c)
  have term_le : (∑ c ∈ tests, p c)*(Real.exp (1/2 : ℝ)-1) ≤ 1 := by
    calc
      _ ≤ (∑ c ∈ tests, p c)*1 :=
        mul_le_mul_of_nonneg_left (by linarith [exp_half_le_two]) mean0
      _ ≤ 1 := by simpa only [mul_one] using mean
  have Q4 : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast cutoff
  calc
    _ ≤ P.mass (fun x => (Q : ℝ) ≤ sampledCount tests x) :=
      P.mass_mono_of_almostSure (fun _ _ _ h => le_of_lt h)
    _ ≤ Real.exp ((∑ c ∈ tests, p c)*(Real.exp (1/2 : ℝ)-1) - (1/2)*(Q : ℝ)) :=
      sampledCount_upper_tail p p0 p1 tests (1/2) Q (by norm_num)
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [term_le, Q4])

/-- Any finite family of mean-at-most-one proposal tests satisfies
the union-bound version of the fixed-tilt tail. -/
theorem proposal_tests_tail {A : Type u}
    (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c) (p1 : ∀ c, p c ≤ 1)
    (family : Finset A) (tests : A → Finset (Fin n)) {Q : Nat} (cutoff : 4 ≤ Q)
    (mean : ∀ a ∈ family, ∑ c ∈ tests a, p c ≤ 1) :
    (bernoulliTrials p p0 p1).mass (fun x => ∃ a ∈ family, (Q : ℝ) < sampledCount (tests a) x) ≤
      (family.card : ℝ)*Real.exp (-(Q : ℝ)/4) := by
  let P := bernoulliTrials p p0 p1
  calc
    _ ≤ ∑ a ∈ family, P.mass (fun x => (Q : ℝ) < sampledCount (tests a) x) :=
      mass_exists_finset_le P family _
    _ ≤ ∑ _a ∈ family, Real.exp (-(Q : ℝ)/4) :=
      Finset.sum_le_sum (fun a ha => proposal_test_tail p p0 p1 (tests a) cutoff (mean a ha))
    _ = _ := by simp [nsmul_eq_mul]

/-- A squared binary-log cutoff gives any prescribed inverse power of
the reference degree once its logarithm is large enough. -/
theorem binary_log_squared_exception_rate {D : Nat} (Dpos : 0 < D) (exponent : Nat)
    (large : 4*exponent ≤ Nat.log2 D + 1) :
    Real.exp (-(((Nat.log2 D + 1)^2 : Nat) : ℝ)/4) ≤ 1/(D : ℝ)^exponent := by
  have scaled : (4 : ℝ)*(exponent : ℝ) ≤ (Nat.log2 D : ℝ)+1 := by exact_mod_cast large
  have h := mul_le_mul_of_nonneg_right scaled (show 0 ≤ (Nat.log2 D : ℝ)+1 by positivity)
  have needed : (exponent : ℝ)*((Nat.log2 D : ℝ)+1) ≤
      (((Nat.log2 D + 1)^2 : Nat) : ℝ)/4 := by
    push_cast
    linarith only [h]
  rw [neg_div]
  exact exp_neg_le_inverse_power_of_degree Dpos exponent needed

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)
variable (incident : I → Slot → Prop) (items : Finset I)

private theorem sampledCount_proposal_image_eq (separated : coordinates.Separated)
    (row : Finset I) (x : BitOutcome n) :
    sampledCount (row.image coordinates.proposal) x =
      ((row.filter (fun i => (coordinates.input x).proposal i)).card : ℝ) := by
  have he : ((row.image coordinates.proposal).filter (fun c => x c = true)) =
      (row.filter (fun i => (coordinates.input x).proposal i)).image coordinates.proposal := by
    ext c
    constructor
    · intro h
      obtain ⟨atImage, hx⟩ := Finset.mem_filter.mp h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp atImage
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨inRow, proposed⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, inRow, rfl⟩, proposed⟩
  unfold sampledCount
  rw [he, Finset.card_image_of_injective _ separated.proposals]

/-- Under the uniform proposal law the summed proposal probabilities
are p times the number of items, counted once each. -/
theorem proposal_image_mean_eq (separated : coordinates.Separated)
    (p : Fin n → ℝ) (row : Finset I) {rate : ℝ}
    (uniform : ∀ i, p (coordinates.proposal i) = rate) :
    (∑ c ∈ row.image coordinates.proposal, p c) = (row.card : ℝ)*rate := by
  calc
    _ = ∑ _c ∈ row.image coordinates.proposal, rate := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact uniform i
    _ = _ := by simp [Finset.card_image_of_injective _ separated.proposals, nsmul_eq_mul]

/-- A cap on the degree of a proposal row yields the mean-at-most-one
premise of the proposal tail. -/
theorem proposal_image_mean_le_one (separated : coordinates.Separated)
    (p : Fin n → ℝ) (row : Finset I) {h ε multiplier : ℝ}
    (hpos : 0 < h) (ε0 : 0 ≤ ε)
    (uniform : ∀ i, p (coordinates.proposal i) = ε/h)
    (cap : (row.card : ℝ) ≤ multiplier*h) (small : multiplier*ε ≤ 1) :
    (∑ c ∈ row.image coordinates.proposal, p c) ≤ 1 := by
  rw [proposal_image_mean_eq coordinates separated p row uniform]
  calc
    _ ≤ multiplier*h*(ε/h) := mul_le_mul_of_nonneg_right cap (div_nonneg ε0 hpos.le)
    _ = multiplier*ε := by rw [mul_assoc, mul_comm h, div_mul_cancel₀ _ hpos.ne']
    _ ≤ _ := small

/-- Items within two item-neighbor steps of the starting row, and the
slots on those items, suffice for the local certificate caps. -/
def witnessRegionItems (row : Finset I) : Finset I :=
  items.filter (fun j => ∃ i ∈ row, R.Within 2 i j)

def witnessRegionSlots (row : Finset I) (slots : I → Finset Slot) : Finset Slot :=
  (witnessRegionItems (R := R) items row).biUnion slots

/-- List enumeration of the two-step region gives a product bound for
its size, even if multiple walks reach the same item. -/
theorem witnessRegionItems_card_le (row : Finset I) (neighbors : I → List I) (cap : Nat)
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (bounded : ∀ i, (neighbors i).length ≤ cap) :
    (witnessRegionItems (R := R) items row).card ≤ row.card * cap^2 := by
  let endpoints := row.toList.flatMap (Nibble.ballList neighbors 2)
  have sub : witnessRegionItems (R := R) items row ⊆ endpoints.toFinset := by
    intro j hj
    obtain ⟨_, i, hi, reach⟩ := Finset.mem_filter.mp hj
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    exact ⟨i, Finset.mem_toList.mpr hi, (Nibble.mem_ballList_iff R neighbors adjacent 2 i j).mpr reach⟩
  have capList : endpoints.length ≤ row.card * cap^2 := by
    have h := Nibble.flatMap_length_le row.toList (Nibble.ballList neighbors 2) (cap^2)
      (fun i _ => Nibble.ballList_length_le neighbors cap bounded 2 i)
    simpa [endpoints] using h
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le (l := endpoints)).trans capList)

/-- The starting row, the host item-degree cap, and the item rank
bound the total number of local slot and conflict tests. -/
theorem witnessRegion_test_count_le (row : Finset I) (slots : I → Finset Slot)
    (neighbors : I → List I) (cap k : Nat)
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (bounded : ∀ i, (neighbors i).length ≤ cap)
    (rank : ∀ i, (slots i).card ≤ k) :
    (witnessRegionSlots (R := R) items row slots).card + (witnessRegionItems (R := R) items row).card ≤
      row.card * cap^2 * (k+1) := by
  let reached := witnessRegionItems (R := R) items row
  have slotsBound : (witnessRegionSlots (R := R) items row slots).card ≤ reached.card*k :=
    Finset.card_biUnion_le_card_mul reached slots k (fun i _ => rank i)
  have reachedBound : reached.card ≤ row.card*cap^2 :=
    witnessRegionItems_card_le (R := R) items row neighbors cap adjacent bounded
  calc
    _ ≤ reached.card*k + reached.card := Nat.add_le_add_right slotsBound _
    _ = reached.card*(k+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_right _ reachedBound

/-- Local concentration requires proposal caps on the two families
of tests, one for slots and one for conflict neighborhoods. -/
def RoundLocalGood (slotRegion : Finset Slot) (itemRegion : Finset I) (Q : Nat)
    (x : BitOutcome n) : Prop :=
  (∀ z ∈ slotRegion, ((items.filter (fun i => incident i z ∧
    state.Proposed (coordinates.input x).proposal i)).card : ℝ) ≤ Q) ∧
  (∀ j ∈ itemRegion, ((items.filter (fun i => R.conflicts j i ∧
    state.Proposed (coordinates.input x).proposal i)).card : ℝ) ≤ Q)

private theorem slotProposalTest_eq (separated : coordinates.Separated) (z : Slot) (x : BitOutcome n) :
    sampledCount ((liveThrough state items incident z).image coordinates.proposal) x =
      ((items.filter (fun i => incident i z ∧ state.Proposed (coordinates.input x).proposal i)).card : ℝ) := by
  rw [sampledCount_proposal_image_eq coordinates separated]
  apply congrArg (fun s : Finset I => (s.card : ℝ))
  ext i
  constructor
  · intro h
    obtain ⟨atSlot, proposed⟩ := Finset.mem_filter.mp h
    obtain ⟨inHost, live, incidentAt⟩ := Finset.mem_filter.mp atSlot
    exact Finset.mem_filter.mpr ⟨inHost, incidentAt, live, proposed⟩
  · intro h
    obtain ⟨inHost, incidentAt, live, proposed⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inHost, live, incidentAt⟩, proposed⟩

private theorem conflictProposalTest_eq (separated : coordinates.Separated) (j : I) (x : BitOutcome n) :
    sampledCount ((conflictingProposals state items (fun _ => True) j).image coordinates.proposal) x =
      ((items.filter (fun i => R.conflicts j i ∧ state.Proposed (coordinates.input x).proposal i)).card : ℝ) := by
  rw [sampledCount_proposal_image_eq coordinates separated]
  apply congrArg (fun s : Finset I => (s.card : ℝ))
  ext i
  constructor
  · intro h
    obtain ⟨atConflict, proposed⟩ := Finset.mem_filter.mp h
    obtain ⟨inHost, live, conflict, _⟩ :=
      (mem_conflictingProposals state items (fun _ => True) j i).mp atConflict
    exact Finset.mem_filter.mpr ⟨inHost, conflict, live, proposed⟩
  · intro h
    obtain ⟨inHost, conflict, live, proposed⟩ := Finset.mem_filter.mp h
    have atConflict := (mem_conflictingProposals state items (fun _ => True) j i).mpr
      ⟨inHost, live, conflict, trivial⟩
    exact Finset.mem_filter.mpr ⟨atConflict, proposed⟩

/-- The complement of RoundLocalGood has one mean-at-most-one tail
for each slot or conflict neighborhood in the local testing region. -/
theorem roundLocalGood_exception_mass (separated : coordinates.Separated)
    (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c) (p1 : ∀ c, p c ≤ 1)
    (slotRegion : Finset Slot) (itemRegion : Finset I) {Q : Nat} (cutoff : 4 ≤ Q)
    (slotMean : ∀ z ∈ slotRegion, ∑ c ∈ (liveThrough state items incident z).image coordinates.proposal,
      p c ≤ 1)
    (conflictMean : ∀ j ∈ itemRegion,
      ∑ c ∈ (conflictingProposals state items (fun _ => True) j).image coordinates.proposal, p c ≤ 1) :
    (bernoulliTrials p p0 p1).mass (fun x =>
      ¬ RoundLocalGood coordinates state incident items slotRegion itemRegion Q x) ≤
      ((slotRegion.card : ℝ) + itemRegion.card)*Real.exp (-(Q : ℝ)/4) := by
  let P := bernoulliTrials p p0 p1
  let S := fun x => ∃ z ∈ slotRegion, (Q : ℝ) <
    sampledCount ((liveThrough state items incident z).image coordinates.proposal) x
  let C := fun x => ∃ j ∈ itemRegion, (Q : ℝ) <
    sampledCount ((conflictingProposals state items (fun _ => True) j).image coordinates.proposal) x
  have massSlot := proposal_tests_tail p p0 p1 slotRegion
    (fun z => (liveThrough state items incident z).image coordinates.proposal) cutoff slotMean
  have massConflict := proposal_tests_tail p p0 p1 itemRegion
    (fun j => (conflictingProposals state items (fun _ => True) j).image coordinates.proposal) cutoff conflictMean
  calc
    _ ≤ P.mass (fun x => S x ∨ C x) := by
      apply P.mass_mono_of_almostSure
      intro entry _ _ h
      by_cases slotGood : ∀ z ∈ slotRegion, ((items.filter (fun i => incident i z ∧
          state.Proposed (coordinates.input entry.1).proposal i)).card : ℝ) ≤ Q
      · have conflictBad : ¬ ∀ j ∈ itemRegion, ((items.filter (fun i => R.conflicts j i ∧
            state.Proposed (coordinates.input entry.1).proposal i)).card : ℝ) ≤ Q :=
          fun good => h ⟨slotGood, good⟩
        push Not at conflictBad
        obtain ⟨j, hj, exceeded⟩ := conflictBad
        exact .inr ⟨j, hj, (conflictProposalTest_eq coordinates state items separated j entry.1).symm ▸ exceeded⟩
      · push Not at slotGood
        obtain ⟨z, hz, exceeded⟩ := slotGood
        exact .inl ⟨z, hz, (slotProposalTest_eq coordinates state incident items separated z entry.1).symm ▸ exceeded⟩
    _ ≤ P.mass S + P.mass C := P.mass_or_le S C
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add massSlot massConflict

/-- The explicit radius-two region supplies the proposal-count
premises used to derive the witness multiplicity bounds. -/
theorem roundLocalGood_witness_caps (row : Finset I) (slots : I → Finset Slot)
    (exhaustive : ∀ j, j ∈ items) {Q : Nat} {x : BitOutcome n}
    (good : RoundLocalGood coordinates state incident items (witnessRegionSlots (R := R) items row slots)
      (witnessRegionItems (R := R) items row) Q x) :
    (∀ j, (∃ i ∈ row, R.Within 2 i j) → ∀ z ∈ slots j, (items.filter (fun i => incident i z ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q) ∧
    (∀ j, (∃ i ∈ row, R.Within 2 i j) → (items.filter (fun i => R.conflicts j i ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q) := by
  have atItem (j : I) (reach : ∃ i ∈ row, R.Within 2 i j) :
      j ∈ witnessRegionItems (R := R) items row := Finset.mem_filter.mpr ⟨exhaustive j, reach⟩
  constructor
  · intro j reach z hz
    have near : z ∈ witnessRegionSlots (R := R) items row slots :=
      Finset.mem_biUnion.mpr ⟨j, atItem j reach, hz⟩
    exact_mod_cast good.1 z near
  · intro j reach
    exact_mod_cast good.2 j (atItem j reach)

/-- When the witness region contains only live items, its tests
suffice for proposal coordinates of live items. -/
theorem roundLocalGood_live_witness_caps (row : Finset I) (slots : I → Finset Slot)
    (host : ∀ j, state.live j → j ∈ items) {Q : Nat} {x : BitOutcome n}
    (good : RoundLocalGood coordinates state incident items
      (witnessRegionSlots (R := R) (items.filter state.live) row slots)
      (witnessRegionItems (R := R) (items.filter state.live) row) Q x) :
    (∀ j, state.live j → (∃ i ∈ row, R.Within 2 i j) → ∀ z ∈ slots j,
      (items.filter (fun i => incident i z ∧ state.Proposed (coordinates.input x).proposal i)).card ≤ Q) ∧
    (∀ j, state.live j → (∃ i ∈ row, R.Within 2 i j) →
      (items.filter (fun i => R.conflicts j i ∧ state.Proposed (coordinates.input x).proposal i)).card ≤ Q) := by
  have atItem (j : I) (live : state.live j) (reach : ∃ i ∈ row, R.Within 2 i j) :
      j ∈ witnessRegionItems (R := R) (items.filter state.live) row :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨host j live, live⟩, reach⟩
  constructor
  · intro j live reach z hz
    have near : z ∈ witnessRegionSlots (R := R) (items.filter state.live) row slots :=
      Finset.mem_biUnion.mpr ⟨j, atItem j live reach, hz⟩
    exact_mod_cast good.1 z near
  · intro j live reach
    exact_mod_cast good.2 j (atItem j live reach)

/-- The canonical local proposal tests have polynomially small bad
mass at the squared binary-log cutoff. -/
theorem witness_region_exception_le (separated : coordinates.Separated)
    (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c) (p1 : ∀ c, p c ≤ 1)
    (row : Finset I) (slots : I → Finset Slot) {D : Nat} (Dpos : 0 < D)
    (exponent : Nat) (large : 4*exponent ≤ Nat.log2 D + 1) (cutoff : 4 ≤ (Nat.log2 D + 1)^2)
    (slotMean : ∀ z ∈ witnessRegionSlots (R := R) items row slots,
      ∑ c ∈ (liveThrough state items incident z).image coordinates.proposal, p c ≤ 1)
    (conflictMean : ∀ j ∈ witnessRegionItems (R := R) items row,
      ∑ c ∈ (conflictingProposals state items (fun _ => True) j).image coordinates.proposal, p c ≤ 1) :
    let S := witnessRegionSlots (R := R) items row slots
    let C := witnessRegionItems (R := R) items row
    (bernoulliTrials p p0 p1).mass (fun x =>
      ¬ RoundLocalGood coordinates state incident items S C ((Nat.log2 D + 1)^2) x) ≤
      ((S.card : ℝ) + C.card)/(D : ℝ)^exponent := by
  dsimp only
  refine (roundLocalGood_exception_mass coordinates state incident items separated p p0 p1 _ _
    cutoff slotMean conflictMean).trans ?_
  let tested : ℝ := ((witnessRegionSlots (R := R) items row slots).card : ℝ) +
    (witnessRegionItems (R := R) items row).card
  change tested * _ ≤ tested / _
  calc
    _ ≤ tested * (1/(D : ℝ)^exponent) :=
      mul_le_mul_of_nonneg_left (binary_log_squared_exception_rate Dpos exponent large) (by positivity)
    _ = _ := by ring

end
end WeakTotalColoring.Talagrand.NibbleConcentration

import WeakTotalColoringMathlib.NibbleWitnessDegree
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

/-- Independence factors the event that a prescribed finite set of
Bernoulli coordinates has its prescribed values. -/
theorem bernoulli_mass_specified (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c)
    (p1 : ∀ c, p c ≤ 1) (tests : Finset (Fin n)) (value : Fin n → Bool) :
    (bernoulliTrials p p0 p1).mass (fun x => ∀ c ∈ tests, x c = value c) =
      ∏ c ∈ tests, if value c = true then p c else 1 - p c := by
  let trials := fun c => bernoulli (p c) (p0 c) (p1 c)
  let f := fun c b => if c ∈ tests ∧ b ≠ value c then (0 : ℝ) else 1
  have he :
      (fun x : BitOutcome n => @ite ℝ (∀ c ∈ tests, x c = value c)
        (Classical.propDecidable _) 1 0) =
        (fun x => ∏ c, f c (x c)) := by
    funext x
    by_cases hx : ∀ c ∈ tests, x c = value c
    · rw [if_pos hx]
      symm
      apply Finset.prod_eq_one
      intro c _
      by_cases hc : c ∈ tests
      · simp [f, hx c hc]
      · simp [f, hc]
    · rw [if_neg hx]
      symm
      push Not at hx
      obtain ⟨c, hc, disagree⟩ := hx
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      simp [f, hc, disagree]
  change (independentTrials trials).expectation _ = _
  rw [he, expectation_product_independentTrials]
  have factors (c : Fin n) : (trials c).expectation (f c) =
      if c ∈ tests then (if value c = true then p c else 1 - p c) else 1 := by
    by_cases hc : c ∈ tests
    · cases hvalue : value c <;> simp [trials, expectation, bernoulli, weightedSum, f, hc, hvalue]
    · simp [f, hc]
  simp_rw [factors]
  rw [← Finset.prod_filter]
  simp

/-- The clean test consists of one successful trial and distinct
proposal bits set to false. -/
theorem bernoulli_mass_trial_and_no_proposal (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c)
    (p1 : ∀ c, p c ≤ 1) (off : Finset (Fin n)) (trial : Fin n) (disjoint : trial ∉ off) :
    (bernoulliTrials p p0 p1).mass
      (fun x => x trial = true ∧ ∀ c ∈ off, x c = false) =
        p trial * ∏ c ∈ off, (1 - p c) := by
  let value := fun c => decide (c = trial)
  have he : (fun x : BitOutcome n => x trial = true ∧ ∀ c ∈ off, x c = false) =
      (fun x => ∀ c ∈ insert trial off, x c = value c) := by
    funext x
    apply propext
    constructor
    · intro h c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simpa [value] using h.1
      · have ne : c ≠ trial := fun e => disjoint (e ▸ hc)
        simpa [value, ne] using h.2 c hc
    · intro h
      refine ⟨by simpa [value] using h trial (Finset.mem_insert_self _ _), ?_⟩
      intro c hc
      have ne : c ≠ trial := fun e => disjoint (e ▸ hc)
      simpa [value, ne] using h c (Finset.mem_insert_of_mem hc)
  rw [he, bernoulli_mass_specified, Finset.prod_insert disjoint]
  have tail :
      (∏ c ∈ off, if value c = true then p c else 1 - p c) = ∏ c ∈ off, (1 - p c) := by
    apply Finset.prod_congr rfl
    intro c hc
    have ne : c ≠ trial := fun e => disjoint (e ▸ hc)
    simp [value, ne]
  rw [tail]
  simp [value]

/-- The expectation of a finite row count is the sum of its item
probabilities. -/
theorem expectation_countingStatistic (P : RealFiniteProbability (BitOutcome n)) (row : Finset I)
    (counted : BitOutcome n → I → Prop) :
    P.expectation (countingStatistic row counted) = ∑ i ∈ row, P.mass (fun x => counted x i) := by
  induction row using Finset.induction_on with
  | empty =>
    have he : countingStatistic (∅ : Finset I) counted = fun _ => 0 := by
      funext x
      change (((∅ : Finset I).filter (counted x)).card : ℝ) = 0
      simp
    rw [he]
    simp
  | insert i row absent ih =>
    have he : countingStatistic (insert i row) counted = fun x =>
        (if counted x i then (1 : ℝ) else 0) + countingStatistic row counted x := by
      funext x
      change (((insert i row).filter (counted x)).card : ℝ) =
        (if counted x i then (1 : ℝ) else 0) + ((row.filter (counted x)).card : ℝ)
      by_cases h : counted x i
      · have hf : (insert i row).filter (counted x) = insert i (row.filter (counted x)) := by
          ext j
          by_cases e : j = i
          · subst j; simp [h]
          · simp [e]
        have hn : i ∉ row.filter (counted x) := fun hi => absent (Finset.mem_filter.mp hi).1
        simp [hf, hn, h, add_comm]
      · have hf : (insert i row).filter (counted x) = row.filter (counted x) := by
          ext j
          by_cases e : j = i
          · subst j; simp [h]
          · simp [e]
        simp [hf, h]
    rw [he, P.expectation_add, ih, Finset.sum_insert absent]
    rfl

section Geometry

/-- Counting an incident union loses at most twice the square of the
number of slots when every distinct slot pair has codegree at most three. -/
theorem sum_card_le_biUnion_add_two_square (tests : Finset Slot) (through : Slot → Finset I)
    (codegree : ∀ a ∈ tests, ∀ b ∈ tests, a ≠ b → ((through a) ∩ (through b)).card ≤ 3) :
    (∑ z ∈ tests, (through z).card) ≤ (tests.biUnion through).card + 2 * tests.card^2 := by
  induction tests using Finset.induction_on with
  | empty => simp
  | insert a tests absent ih =>
    have old := ih (fun z hz w hw ne =>
      codegree z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_of_mem hw) ne)
    have interBound : ((through a) ∩ tests.biUnion through).card ≤ tests.card * 3 := by
      have hs : (through a) ∩ tests.biUnion through ⊆
          tests.biUnion (fun z => (through a) ∩ (through z)) := by
        intro i h
        obtain ⟨ha, hu⟩ := Finset.mem_inter.mp h
        obtain ⟨z, hz, hi⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_inter.mpr ⟨ha, hi⟩⟩
      exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul tests _ 3
        (fun z hz => codegree a (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz)
          (fun he => absent (he.symm ▸ hz))))
    have step := Finset.card_union_add_card_inter (through a) (tests.biUnion through)
    rw [Finset.sum_insert absent, Finset.biUnion_insert, Finset.card_insert_of_notMem absent]
    have expand : 2 * (tests.card+1)^2 = 2 * tests.card^2 + 4 * tests.card + 2 := by ring
    rw [expand]
    omega

/-- The live items through a slot of the current host. -/
def liveThrough (state : Nibble.State R) (items : Finset I) (incident : I → Slot → Prop)
    (z : Slot) : Finset I := items.filter (fun i => state.live i ∧ incident i z)

/-- Distinct live proposal items touching an allowed slot of a tested item. -/
def touchingProposals (state : Nibble.State R) (items : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot) (allowed : Slot → Prop)
    (i : I) : Finset I :=
  ((slots i).filter allowed).biUnion (liveThrough state items incident)

theorem mem_touchingProposals (state : Nibble.State R) (items : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot) (allowed : Slot → Prop)
    (live : ∀ i, state.live i → i ∈ items)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (i j : I) :
    j ∈ touchingProposals state items incident slots allowed i ↔
      state.live j ∧ touchThrough incident allowed i j := by
  rw [touchingProposals, Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hzi, hzj⟩
    have ⟨atItem, eligible⟩ := Finset.mem_filter.mp hzi
    have ⟨_, hj, atSlot⟩ := Finset.mem_filter.mp hzj
    exact ⟨hj, z, eligible, (slots_exact i z).mp atItem, atSlot⟩
  · rintro ⟨hj, z, eligible, atItem, atSlot⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨(slots_exact i z).mpr atItem, eligible⟩,
      Finset.mem_filter.mpr ⟨live j hj, hj, atSlot⟩⟩

/-- The number of distinct proposal bits for a slot test lies between
the sum of tested slot degrees and this sum minus the overlap allowance. -/
theorem touchingProposals_card_bounds (state : Nibble.State R) (items : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot) (allowed : Slot → Prop) (i : I)
    (codegree : ∀ a b, a ≠ b →
      ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3) :
    let tested := (slots i).filter allowed
    let N := (touchingProposals state items incident slots allowed i).card
    let total := ∑ z ∈ tested, (liveThrough state items incident z).card
    N ≤ total ∧ total ≤ N + 2 * tested.card^2 := by
  constructor
  · exact Finset.card_biUnion_le
  · exact sum_card_le_biUnion_add_two_square _ _ (fun a _ b _ ne => codegree a b ne)

/-- Uniform slot-degree bounds convert the incident-union count into
the interval used for the clean probability. -/
theorem touchingProposals_card_interval (state : Nibble.State R) (items : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot) (allowed : Slot → Prop) (i : I)
    (codegree : ∀ a b, a ≠ b →
      ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3)
    {lower upper : ℝ} {m : Nat} (uniform : ((slots i).filter allowed).card = m)
    (degrees : ∀ z ∈ (slots i).filter allowed,
      lower ≤ ((liveThrough state items incident z).card : ℝ) ∧
      ((liveThrough state items incident z).card : ℝ) ≤ upper) :
    (m : ℝ) * lower - 2 * (m : ℝ)^2 ≤ (touchingProposals state items incident slots allowed i).card ∧
      ((touchingProposals state items incident slots allowed i).card : ℝ) ≤ (m : ℝ) * upper := by
  let tested := (slots i).filter allowed
  let total := ∑ z ∈ tested, ((liveThrough state items incident z).card : ℝ)
  have hbounds := touchingProposals_card_bounds state items incident slots allowed i codegree
  dsimp only at hbounds
  have lowerSum : (m : ℝ) * lower ≤ total := by
    have h := Finset.sum_le_sum (s := tested) (f := fun _ => lower)
      (fun z hz => (degrees z hz).1)
    simpa [total, tested, uniform, nsmul_eq_mul] using h
  have upperSum : total ≤ (m : ℝ) * upper := by
    have h := Finset.sum_le_sum (s := tested) (g := fun _ => upper)
      (fun z hz => (degrees z hz).2)
    simpa [total, tested, uniform, nsmul_eq_mul] using h
  have low : total ≤ ((touchingProposals state items incident slots allowed i).card : ℝ) +
      2*(m : ℝ)^2 := by
    rw [uniform] at hbounds
    unfold total tested
    exact_mod_cast hbounds.2
  have upper : ((touchingProposals state items incident slots allowed i).card : ℝ) ≤ total := by
    unfold total tested
    exact_mod_cast hbounds.1
  exact ⟨by linarith, upper.trans upperSum⟩

/-- The active conflict neighbors whose proposal bits are checked. -/
def conflictingProposals (state : Nibble.State R) (items : Finset I) (allowed : I → Prop)
    (i : I) : Finset I := items.filter (fun j => state.live j ∧ R.conflicts i j ∧ allowed j)

theorem mem_conflictingProposals (state : Nibble.State R) (items : Finset I)
    (allowed : I → Prop) (i j : I) :
    j ∈ conflictingProposals state items allowed i ↔
      j ∈ items ∧ state.live j ∧ R.conflicts i j ∧ allowed j :=
  Finset.mem_filter

theorem touching_disjoint_conflicting (state : Nibble.State R) (items : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot)
    (allowSlot : Slot → Prop) (allowConflict : I → Prop)
    (live : ∀ i, state.live i → i ∈ items) (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z) (i : I) :
    Disjoint (touchingProposals state items incident slots allowSlot i)
      (conflictingProposals state items allowConflict i) := by
  apply Finset.disjoint_left.mpr
  intro j hSlot hConflict
  obtain ⟨_, z, _, hi, hj⟩ :=
    (mem_touchingProposals state items incident slots allowSlot live slots_exact i j).mp hSlot
  exact conflict_disjoint i j (Finset.mem_filter.mp hConflict).2.2.1 z hi hj

end Geometry

section ExactMean

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)
variable (items : Finset I) (incident : I → Slot → Prop) (slots : I → Finset Slot)
variable (p : Fin n → ℝ) (nonneg : ∀ c, 0 ≤ p c) (leOne : ∀ c, p c ≤ 1)

private theorem bool_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

/-- The exact probability for either clean test is the successful
trial probability times one factor for each distinct proposal bit. -/
theorem clean_item_mass (separated : coordinates.Separated) {pProposal : ℝ}
    (uniform : ∀ j, p (coordinates.proposal j) = pProposal)
    (live : ∀ j, state.live j → j ∈ items) (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (allowSlot : Slot → Prop) (allowConflict : I → Prop) (i : I) :
    (bernoulliTrials p nonneg leOne).mass (fun x =>
      ¬ slotFailure coordinates state incident allowSlot x i ∧
        ¬ trialFailure coordinates state allowConflict x i) =
      p (coordinates.trial i) * (1-pProposal) ^
        ((touchingProposals state items incident slots allowSlot i).card +
          (conflictingProposals state items allowConflict i).card) := by
  let S := touchingProposals state items incident slots allowSlot i
  let C := conflictingProposals state items allowConflict i
  let off := (S ∪ C).image coordinates.proposal
  have touch (j : I) : j ∈ S ↔ state.live j ∧ touchThrough incident allowSlot i j :=
    mem_touchingProposals state items incident slots allowSlot live slots_exact i j
  have conflict (j : I) : j ∈ C ↔ state.live j ∧ R.conflicts i j ∧ allowConflict j := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨live j h.1, h⟩
  have separatedTrial : coordinates.trial i ∉ off := by
    intro h
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h
    exact separated.disjoint j i eq
  have he : (fun x => ¬ slotFailure coordinates state incident allowSlot x i ∧
      ¬ trialFailure coordinates state allowConflict x i) =
      (fun x : BitOutcome n => x (coordinates.trial i) = true ∧ ∀ c ∈ off, x c = false) := by
    funext x
    apply propext
    constructor
    · intro ⟨clearSlots, clearTrial⟩
      have clean : state.OutsideF (fun j => allowConflict j ∧ (coordinates.input x).proposal j)
          (coordinates.input x).trial i := Classical.not_not.mp clearTrial
      refine ⟨clean.1, ?_⟩
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      apply bool_false_of_not_true
      intro proposal
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨hlive, htouch⟩ := (touch j).mp hj
        exact clearSlots ⟨j, htouch, hlive, proposal⟩
      · obtain ⟨hlive, hconflict, eligible⟩ := (conflict j).mp hj
        exact clean.2 j hconflict ⟨hlive, eligible, proposal⟩
    · intro ⟨trial, offBits⟩
      constructor
      · rintro ⟨j, htouch, hlive, proposal⟩
        have hj := (touch j).mpr ⟨hlive, htouch⟩
        have hc : coordinates.proposal j ∈ off := Finset.mem_image.mpr
          ⟨j, Finset.mem_union.mpr (.inl hj), rfl⟩
        exact Bool.false_ne_true ((offBits _ hc).symm.trans proposal)
      · intro bad
        apply bad
        refine ⟨trial, ?_⟩
        rintro j hconflict ⟨hlive, eligible, proposal⟩
        have hj := (conflict j).mpr ⟨hlive, hconflict, eligible⟩
        have hc : coordinates.proposal j ∈ off := Finset.mem_image.mpr
          ⟨j, Finset.mem_union.mpr (.inr hj), rfl⟩
        exact Bool.false_ne_true ((offBits _ hc).symm.trans proposal)
  rw [he, bernoulli_mass_trial_and_no_proposal p nonneg leOne off _ separatedTrial]
  have factor : (∏ c ∈ off, (1-p c)) = (1-pProposal) ^ off.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    rw [uniform j]
  have disjoint : Disjoint S C := touching_disjoint_conflicting state items incident slots
    allowSlot allowConflict live slots_exact conflict_disjoint i
  rw [factor, show off.card = S.card + C.card from
    (Finset.card_image_of_injective _ separated.proposals).trans (Finset.card_union_of_disjoint disjoint)]

/-- The exact expectation of A_v with a calibrated F test. -/
theorem expectation_clean_slot (separated : coordinates.Separated) {pProposal keep : ℝ}
    (uniform : ∀ j, p (coordinates.proposal j) = pProposal)
    (live : ∀ j, state.live j → j ∈ items) (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (slot : Slot)
    (calibrated : ∀ i ∈ slotRow state incident items slot, p (coordinates.trial i) *
      (1 - pProposal) ^ (conflictingProposals state items (fun _ => True) i).card = keep) :
    (bernoulliTrials p nonneg leOne).expectation
      (cleanRowCount state incident items coordinates.input slot) =
      ∑ i ∈ slotRow state incident items slot,
        (1 - pProposal) ^ (touchingProposals state items incident slots (· ≠ slot) i).card * keep := by
  rw [cleanRowCount_eq, expectation_countingStatistic]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun x => ¬ slotTestFails state incident coordinates.input slot x i ∧
      ¬ trialTestFails state coordinates.input x i) =
      (fun x => ¬ slotFailure coordinates state incident (· ≠ slot) x i ∧
        ¬ trialFailure coordinates state (fun _ => True) x i) := by
    funext x
    exact propext (and_congr (not_congr (fixed_slot_test_iff coordinates state incident slot x i).symm)
      (not_congr (fixed_slot_trial_iff coordinates state x i).symm))
  rw [he, clean_item_mass coordinates state items incident slots p nonneg leOne separated uniform
    live slots_exact conflict_disjoint, pow_add]
  rw [← calibrated i hi]
  ring

/-- The exact expectation of A_e after turning off the live root's
proposal, while retaining the trial law calibrated with the root present. -/
theorem expectation_clean_item (separated : coordinates.Separated) {pProposal keep : ℝ}
    (uniform : ∀ j, p (coordinates.proposal j) = pProposal) (p_lt_one : pProposal < 1)
    (live : ∀ j, state.live j → j ∈ items) (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (root : I) (rootLive : state.live root)
    (calibrated : ∀ i ∈ conflictRow state items root, p (coordinates.trial i) *
      (1 - pProposal) ^ (conflictingProposals state items (fun _ => True) i).card = keep) :
    (bernoulliTrials p nonneg leOne).expectation
      (cleanConflictCount state incident items coordinates.input root) =
      ∑ i ∈ conflictRow state items root,
        (1 - pProposal) ^ (touchingProposals state items incident slots (fun _ => True) i).card *
          (keep / (1 - pProposal)) := by
  unfold cleanConflictCount
  rw [expectation_countingStatistic]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun x => ¬ conflictSlotTestFails state incident coordinates.input x i ∧
      ¬ conflictTrialTestFails state coordinates.input root x i) =
      (fun x => ¬ slotFailure coordinates state incident (fun _ => True) x i ∧
        ¬ trialFailure coordinates state (· ≠ root) x i) := by
    funext x
    exact propext (and_congr (not_congr (fixed_item_test_iff coordinates state incident x i).symm) Iff.rfl)
  rw [he, clean_item_mass coordinates state items incident slots p nonneg leOne separated uniform
    live slots_exact conflict_disjoint, pow_add]
  let full := conflictingProposals state items (fun _ => True) i
  let modified := conflictingProposals state items (· ≠ root) i
  have root_mem : root ∈ full :=
    (mem_conflictingProposals state items (fun _ => True) i root).mpr ⟨live root rootLive, rootLive,
      R.conflicts_symm (Finset.mem_filter.mp hi).2.2, trivial⟩
  have eq : modified = full.erase root := by
    ext j
    simp [modified, full, conflictingProposals, and_comm, and_left_comm, and_assoc]
  have hcard : modified.card + 1 = full.card := eq.symm ▸ Finset.card_erase_add_one root_mem
  have mass_eq : p (coordinates.trial i) * (1-pProposal)^modified.card = keep / (1-pProposal) := by
    apply (eq_div_iff (ne_of_gt (sub_pos.mpr p_lt_one))).mpr
    have h := calibrated i hi
    change p (coordinates.trial i) * (1-pProposal)^full.card = keep at h
    rwa [← hcard, pow_succ, ← mul_assoc] at h
  change p (coordinates.trial i) * (_ * (1-pProposal)^modified.card) = _
  rw [← mass_eq]
  ring

end ExactMean

section DeferredMean

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)
variable (incident : I → Slot → Prop) (slots : I → Finset Slot)
variable (P : RealFiniteProbability (BitOutcome n))

/-- A deferred item must have a disturbed slot among its tested slots. -/
theorem deferred_item_mass_le (allowSlot : Slot → Prop) (i : I)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) {q : ℝ}
    (disturbed : ∀ z ∈ (slots i).filter allowSlot, P.mass (fun x =>
      state.Disturbed incident (coordinates.input x).proposal (coordinates.input x).trial z) ≤ q) :
    P.mass (fun x => deferredFailure coordinates state incident allowSlot x i) ≤
      (((slots i).filter allowSlot).card : ℝ) * q := by
  let tested := (slots i).filter allowSlot
  let D := fun z x => state.Disturbed incident (coordinates.input x).proposal (coordinates.input x).trial z
  calc
    _ ≤ P.mass (fun x => ∃ z ∈ tested, D z x) := by
      apply P.mass_mono_of_almostSure
      rintro entry _ _ ⟨j, ⟨z, hz, hzi, hzj⟩, proposed, rejected⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨(slots_exact i z).mpr hzi, hz⟩, j, hzj, proposed, rejected⟩
    _ ≤ ∑ z ∈ tested, P.mass (D z) := mass_exists_finset_le P tested D
    _ ≤ ∑ _z ∈ tested, q := Finset.sum_le_sum disturbed
    _ = _ := by simp [tested, nsmul_eq_mul]

/-- From a uniform per-slot disturbance bound, the expected deferred
count is at most row size times the tested slots per item times that bound. -/
theorem expectation_deferred_count_le (row : Finset I) (allowSlot : Slot → Prop)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) {m : Nat} {q : ℝ} (q0 : 0 ≤ q)
    (testedBound : ∀ i ∈ row, ((slots i).filter allowSlot).card ≤ m)
    (disturbed : ∀ i ∈ row, ∀ z ∈ (slots i).filter allowSlot, P.mass (fun x =>
      state.Disturbed incident (coordinates.input x).proposal (coordinates.input x).trial z) ≤ q) :
    P.expectation (countingStatistic row (deferredFailure coordinates state incident allowSlot)) ≤
      (row.card : ℝ) * m * q := by
  rw [expectation_countingStatistic]
  calc
    _ ≤ ∑ _i ∈ row, (m : ℝ) * q := by
      apply Finset.sum_le_sum
      intro i hi
      exact (deferred_item_mass_le coordinates state incident slots P allowSlot i slots_exact
        (disturbed i hi)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast testedBound i hi) q0)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end DeferredMean

end
end WeakTotalColoring.Talagrand.NibbleConcentration

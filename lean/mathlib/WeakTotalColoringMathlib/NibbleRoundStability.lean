import WeakTotalColoringMathlib.NibbleMeanBounds
import WeakTotalColoringMathlib.NibbleDeferredExpectations
import WeakTotalColoringMathlib.NibbleRoundWindows
import WeakTotalColoringMathlib.NibbleRoundExceptions

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

/-- The deterministic host hypotheses used in one round. The last
field expresses the absence of a quadrilateral in the conflict graph
by uniqueness of a common neighbor for two distinct items. -/
structure RoundHostGeometry (state : Nibble.State R) (items : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot) (k ℓ : Nat) : Prop where
  exhaustive : ∀ i, i ∈ items
  slots_exact : ∀ i z, z ∈ slots i ↔ incident i z
  uniform : ∀ i, (slots i).card = k
  intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z
  disjoint_conflict : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z
  conflict_loopless : ∀ i, ¬ R.conflicts i i
  codegree : ∀ a b, a ≠ b →
    ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3
  mixed : ∀ i z, ((conflictRow state items i).filter (fun j => incident j z)).card ≤ ℓ
  common_neighbor : ∀ e f i j, e ≠ f → R.conflicts e i → R.conflicts i f →
    R.conflicts e j → R.conflicts j f → i = j

/-- The independent real Bernoulli law at the start of a round. -/
structure CalibratedRoundLaw (coordinates : RoundCoordinates I n) (state : Nibble.State R)
    (items : Finset I) (h ε w : ℝ) where
  rate : Fin n → ℝ
  nonnegative : ∀ c, 0 ≤ rate c
  atMostOne : ∀ c, rate c ≤ 1
  proposal : ∀ i, rate (coordinates.proposal i) = ε/h
  calibrated : ∀ i, state.live i → ((conflictRow state items i).card : ℝ) ≤ w*h →
    rate (coordinates.trial i) *
    (1-ε/h) ^ (conflictingProposals state items (fun _ => True) i).card = 1-ε*w

def CalibratedRoundLaw.measure {coordinates : RoundCoordinates I n} {state : Nibble.State R}
    {items : Finset I} {h ε w : ℝ} (law : CalibratedRoundLaw coordinates state items h ε w) :
    RealFiniteProbability (BitOutcome n) :=
  bernoulliTrials law.rate law.nonnegative law.atMostOne

section Geometry

variable {state : Nibble.State R} {items : Finset I} {incident : I → Slot → Prop}
variable {slots : I → Finset Slot} {k ℓ : Nat}
variable (geometry : RoundHostGeometry state items incident slots k ℓ)
include geometry

theorem RoundHostGeometry.slot_test_row_cap (root z : Slot) (different : z ≠ root) :
    ((slotRow state incident items root).filter (fun i => incident i z)).card ≤ 3 := by
  apply le_trans (Finset.card_le_card ?_) (geometry.codegree root z different.symm)
  intro i hi
  obtain ⟨atRoot, atZ⟩ := Finset.mem_filter.mp hi
  obtain ⟨inItems, liveI, rootI⟩ := Finset.mem_filter.mp atRoot
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨inItems, liveI, rootI⟩,
    Finset.mem_filter.mpr ⟨inItems, liveI, atZ⟩⟩

theorem RoundHostGeometry.slot_conflict_test_row_cap (root : Slot) (witness : I) :
    ((slotRow state incident items root).filter (fun i => R.conflicts i witness)).card ≤ ℓ := by
  apply le_trans (Finset.card_le_card ?_) (geometry.mixed witness root)
  intro i hi
  obtain ⟨atRoot, fromWitness⟩ := Finset.mem_filter.mp hi
  obtain ⟨inItems, liveI, rootI⟩ := Finset.mem_filter.mp atRoot
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨inItems, liveI, R.conflicts_symm fromWitness⟩, rootI⟩

theorem RoundHostGeometry.item_conflict_test_row_cap (root witness : I) (different : witness ≠ root) :
    ((conflictRow state items root).filter (fun i => R.conflicts i witness)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨rowI, conflictI⟩ := Finset.mem_filter.mp hi
  obtain ⟨rowJ, conflictJ⟩ := Finset.mem_filter.mp hj
  exact geometry.common_neighbor root witness i j different.symm
    (Finset.mem_filter.mp rowI).2.2 conflictI (Finset.mem_filter.mp rowJ).2.2 conflictJ

theorem RoundHostGeometry.row_member_in_region {row : Finset I} {i : I}
    (hi : i ∈ row) (live : state.live i) :
    i ∈ witnessRegionItems (R := R) (items.filter state.live) row :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨geometry.exhaustive i, live⟩, i, hi, R.within_self 2 i⟩

theorem RoundHostGeometry.row_slot_in_region {row : Finset I} {i : I} {z : Slot}
    (hi : i ∈ row) (live : state.live i) (hz : z ∈ slots i) :
    z ∈ witnessRegionSlots (R := R) (items.filter state.live) row slots :=
  Finset.mem_biUnion.mpr ⟨i, geometry.row_member_in_region hi live, hz⟩

theorem RoundHostGeometry.row_neighbor_in_region {row : Finset I} {i j : I} {z : Slot}
    (hi : i ∈ row) (hz : incident i z) (hjz : incident j z) (live : state.live j) :
    j ∈ witnessRegionItems (R := R) (items.filter state.live) row :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨geometry.exhaustive j, live⟩, i, hi,
    R.within_two (.inl ((geometry.intersection i j).mpr ⟨z, hz, hjz⟩)) (R.neighbor_refl j)⟩

end Geometry

/-- The exception test for the precise two-step witness region
around a fixed slot row or item row. -/
def CanonicalRoundGood (coordinates : RoundCoordinates I n) (state : Nibble.State R)
    (items row : Finset I) (incident : I → Slot → Prop) (slots : I → Finset Slot) (Q : Nat) :
    BitOutcome n → Prop :=
  RoundLocalGood coordinates state incident items (witnessRegionSlots (R := R) (items.filter state.live) row slots)
    (witnessRegionItems (R := R) (items.filter state.live) row) Q

def localWitnessBound (k Q : Nat) : Nat := 100 * (k+1)^3 * (Q+1)^3

def localCountBound (k : Nat) (h w : ℝ) : ℝ := 2 * ((k : ℝ)+w+2) * h

def nextHeight (k : Nat) (h ε w : ℝ) : ℝ := h * Real.exp (-ε*((k : ℝ)-1+w))

def oneRoundTolerance (k : Nat) (h γ ε w : ℝ) : ℝ :=
  min (γ*ε*nextHeight k h ε w/8) (ε*w*nextHeight k h ε w/32)

def localFailureBound (k Q : Nat) (h γ ε w θ : ℝ) : ℝ :=
  100 * Real.exp (-((oneRoundTolerance k h γ ε w)^2 /
    (10000 * (localWitnessBound k Q : ℝ) * localCountBound k h w))) + 100*θ

def localExceptionEnvelope (R : Nibble.Relations I) (items row : Finset I)
    (slots : I → Finset Slot) (Q : Nat) : ℝ :=
  (((witnessRegionSlots (R := R) items row slots).card : ℝ) +
    (witnessRegionItems (R := R) items row).card)*Real.exp (-(Q : ℝ)/4)

/-- Previous-round degree bounds needed at the slots and items in the
fixed row's certificate region. -/
structure RoundRegionDegreeBounds (state : Nibble.State R) (items row : Finset I)
    (incident : I → Slot → Prop) (slots : I → Finset Slot) (h γ w : ℝ) : Prop where
  slot : ∀ z ∈ witnessRegionSlots (R := R) (items.filter state.live) row slots,
    h*(1-γ) ≤ ((liveThrough state items incident z).card : ℝ) ∧
      ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ)
  conflict : ∀ i ∈ witnessRegionItems (R := R) (items.filter state.live) row,
    ((conflictRow state items i).card : ℝ) ≤ w*h

section Probability

variable {coordinates : RoundCoordinates I n} {state : Nibble.State R} {items : Finset I}
variable {incident : I → Slot → Prop} {slots : I → Finset Slot}
variable {k ℓ : Nat} {h γ ε w : ℝ}
variable (geometry : RoundHostGeometry state items incident slots k ℓ)
variable (step : SmallRoundParameters (k : ℝ) h γ ε w)
variable (law : CalibratedRoundLaw coordinates state items h ε w)
variable (separated : coordinates.Separated)

include step in
private theorem nextHeight_half : h/2 ≤ nextHeight k h ε w := by
  have rate_le : ε*((k : ℝ)-1+w) ≤ γ/1000 := by
    have scaled := mul_le_mul_of_nonneg_left (show (k : ℝ)-1+w ≤ (k : ℝ)+w+w^2+1 by
      nlinarith [sq_nonneg w]) step.epsilon_nonneg
    exact scaled.trans step.epsilon_scale
  have e : (1/2 : ℝ) ≤ Real.exp (-ε*((k : ℝ)-1+w)) := by
    linarith only [Real.add_one_le_exp (-ε*((k : ℝ)-1+w)), rate_le, step.gamma_le]
  unfold nextHeight
  calc
    _ = h*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e step.height_pos.le

include step in
private theorem live_slot_count_le_two
    (z : Slot) (degree : ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ)) :
    ((liveThrough state items incident z).card : ℝ) ≤ 2*h := by
  have hz := mul_le_mul_of_nonneg_left (show 1+γ ≤ 2 by linarith [step.gamma_le]) step.height_pos.le
  linarith only [degree, hz]

include geometry law separated in
private theorem outsideF_mass_calibrated (i : I) (live : state.live i)
    (cap : ((conflictRow state items i).card : ℝ) ≤ w*h) :
    law.measure.mass (fun x => state.OutsideF (coordinates.input x).proposal
      (coordinates.input x).trial i) = 1-ε*w := by
  have factor := clean_item_mass coordinates state items incident slots law.rate law.nonnegative
    law.atMostOne separated law.proposal (fun j _ => geometry.exhaustive j) geometry.slots_exact
    geometry.disjoint_conflict (fun _ => False) (fun _ => True) i
  have event : (fun x => ¬ slotFailure coordinates state incident (fun _ => False) x i ∧
      ¬ trialFailure coordinates state (fun _ => True) x i) =
      (fun x => state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i) := by
    funext x
    simp [slotFailure, touchThrough, trialFailure]
  have noSlots : touchingProposals state items incident slots (fun _ => False) i = ∅ := by
    ext j
    rw [mem_touchingProposals state items incident slots _ (fun j _ => geometry.exhaustive j)
      geometry.slots_exact]
    simp [touchThrough]
  rw [event, noSlots, Finset.card_empty, zero_add, law.calibrated i live cap] at factor
  exact factor

include geometry step law separated in
private theorem calibrated_rejection_bound (i : I) (live : state.live i)
    (conflict_cap : ((conflictRow state items i).card : ℝ) ≤ w*h)
    (slot_caps : ∀ s ∈ slots i, ((liveThrough state items incident s).card : ℝ) ≤ h*(1+γ)) :
    law.measure.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) ≤
      (ε/h)*(ε*(2*(k : ℝ)+w)) := by
  have liveHost (i : I) (_ : state.live i) := geometry.exhaustive i
  have cap := liveIntersectionCompetitors_card_le state incident slots items i geometry.slots_exact
    geometry.intersection (geometry.uniform i).le step.height_pos.le
    (fun s hs => live_slot_count_le_two step s (slot_caps s hs))
  apply rejected_proposal_manuscript_le coordinates state items law.measure i step.height_pos liveHost cap
  · have eq := bernoulli_proposed_failsF_mass_eq coordinates state items law.rate law.nonnegative law.atMostOne
      separated liveHost geometry.conflict_loopless i live
      (outsideF_mass_calibrated geometry law separated i live conflict_cap)
    rw [law.proposal i, show 1-(1-ε*w) = ε*w by ring] at eq
    exact eq.le
  · intro j hj
    have h := bernoulli_joint_proposals_le coordinates state law.rate law.nonnegative law.atMostOne separated
      (Finset.mem_filter.mp hj).2.2.1
    rwa [law.proposal, law.proposal, ← pow_two] at h

include geometry step law separated in
private theorem disturbance_bound
    (z : Slot) (degree : ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ))
    (neighborhood : ∀ i ∈ liveThrough state items incident z,
      ((conflictRow state items i).card : ℝ) ≤ w*h ∧ ∀ s ∈ slots i,
        ((liveThrough state items incident s).card : ℝ) ≤ h*(1+γ)) :
    law.measure.mass (fun x => state.Disturbed incident (coordinates.input x).proposal
      (coordinates.input x).trial z) ≤ 2*ε^2*(2*(k : ℝ)+w) := by
  apply disturbed_mass_le coordinates state incident items law.measure z step.height_pos
    step.epsilon_nonneg step.conflict_nonneg (fun i _ => geometry.exhaustive i)
    (live_slot_count_le_two step z degree)
  intro i hi
  exact calibrated_rejection_bound geometry step law separated i (Finset.mem_filter.mp hi).2.1
    (neighborhood i hi).1 (neighborhood i hi).2

include geometry step law separated in
private theorem disturbance_from_region (row : Finset I)
    (degrees : RoundRegionDegreeBounds state items row incident slots h γ w)
    {i : I} (hi : i ∈ row) (live : state.live i) {z : Slot} (hz : z ∈ slots i) :
    law.measure.mass (fun x => state.Disturbed incident (coordinates.input x).proposal
      (coordinates.input x).trial z) ≤ 2*ε^2*(2*(k : ℝ)+w) := by
  apply disturbance_bound geometry step law separated z (degrees.slot z (geometry.row_slot_in_region hi live hz)).2
  intro j hj
  have atSlot := (Finset.mem_filter.mp hj).2
  have jNear := geometry.row_neighbor_in_region hi ((geometry.slots_exact i z).mp hz) atSlot.2 atSlot.1
  exact ⟨degrees.conflict j jNear, fun s hs =>
    (degrees.slot s (Finset.mem_biUnion.mpr ⟨j, jNear, hs⟩)).2⟩

include step law separated in
private theorem canonical_exception
    (row : Finset I) (degrees : RoundRegionDegreeBounds state items row incident slots h γ w)
    {Q : Nat} (cutoff : 4 ≤ Q) {θ : ℝ}
    (region_bound : localExceptionEnvelope R (items.filter state.live) row slots Q ≤ θ) :
    law.measure.mass (fun x => ¬ CanonicalRoundGood coordinates state items row incident slots Q x) ≤ θ := by
  have ep := step.epsilon_le
  have two_e : 2*ε ≤ 1 := by linarith only [ep, step.gamma_le]
  have conflict_e : w*ε ≤ 1 := by
    have part := mul_le_mul_of_nonneg_left (show w ≤ (k : ℝ)+w+w^2+1 by
      nlinarith only [step.rank, sq_nonneg w]) step.epsilon_nonneg
    linarith only [part, step.epsilon_scale, step.gamma_le]
  apply le_trans _ region_bound
  apply roundLocalGood_exception_mass coordinates state incident items separated law.rate law.nonnegative
    law.atMostOne _ _ cutoff
  · intro z hz
    exact proposal_image_mean_le_one coordinates separated law.rate
      (liveThrough state items incident z) step.height_pos step.epsilon_nonneg law.proposal
      (live_slot_count_le_two step z (degrees.slot z hz).2) two_e
  · intro j hj
    have eq : conflictingProposals state items (fun _ => True) j = conflictRow state items j := by
      ext i
      rw [mem_conflictingProposals]
      change _ ↔ i ∈ items.filter (fun i => state.live i ∧ R.conflicts j i)
      rw [Finset.mem_filter]
      simp
    rw [eq]
    exact proposal_image_mean_le_one coordinates separated law.rate (conflictRow state items j)
      step.height_pos step.epsilon_nonneg law.proposal (degrees.conflict j hj) conflict_e

include geometry separated in
private theorem canonical_witness_bounds (row : Finset I) (allowedSlot : Slot → Prop)
    (allowedConflict : I → Prop) {Q L M : Nat}
    (Lcap : L ≤ 3*(Q+1)) (Mcap : M ≤ Q+1)
    (through : ∀ z, allowedSlot z → (row.filter (fun i => incident i z)).card ≤ L)
    (conflictCap : ∀ j, allowedConflict j → (row.filter (fun i => R.conflicts i j)).card ≤ M) :
    RowWitnessBounds incident coordinates state row allowedSlot allowedConflict
      (CanonicalRoundGood coordinates state items row incident slots Q) (localWitnessBound k Q) := by
  obtain ⟨joint, deferred⟩ := manuscript_witness_cap (k := k) Lcap Mcap
  exact rowWitnessBounds_of_live_geometry incident slots coordinates state separated row items allowedSlot
    allowedConflict _ (fun i z => (geometry.slots_exact i z).mpr)
    (fun i => (geometry.uniform i).le) geometry.intersection (fun i _ => geometry.exhaustive i)
    through conflictCap (fun _ hx => (roundLocalGood_live_witness_caps coordinates state incident items
      row slots (fun i _ => geometry.exhaustive i) hx).1)
    (fun _ hx => (roundLocalGood_live_witness_caps coordinates state incident items
      row slots (fun i _ => geometry.exhaustive i) hx).2) joint deferred

include step in
private theorem localCountBound_caps : 2*h ≤ localCountBound k h w ∧ w*h ≤ localCountBound k h w := by
  have k0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have two := mul_nonneg (show 0 ≤ 2*((k : ℝ)+w+1) by linarith [step.conflict_nonneg])
    step.height_pos.le
  have conflict := mul_nonneg (show 0 ≤ 2*(k : ℝ)+w+4 by linarith [step.conflict_nonneg])
    step.height_pos.le
  unfold localCountBound
  exact ⟨by linarith only [two], by linarith only [conflict]⟩

include step in
private theorem oneRoundTolerance_bounds :
    let H := nextHeight k h ε w
    let t := oneRoundTolerance k h γ ε w
    0 ≤ t ∧ t ≤ γ*ε*H/4 ∧ t ≤ ε*w*H/16 := by
  let H := nextHeight k h ε w
  have H0 : 0 ≤ H := (div_nonneg step.height_pos.le (by norm_num : 0 ≤ (2 : ℝ))).trans
    (nextHeight_half step)
  have γ0 := step.gamma_nonneg
  have ε0 := step.epsilon_nonneg
  have w0 := step.conflict_nonneg
  have slot0 : 0 ≤ γ*ε*H := by positivity
  have item0 : 0 ≤ ε*w*H := by positivity
  change 0 ≤ min (γ*ε*H/8) (ε*w*H/32) ∧
    min (γ*ε*H/8) (ε*w*H/32) ≤ γ*ε*H/4 ∧
    min (γ*ε*H/8) (ε*w*H/32) ≤ ε*w*H/16
  exact ⟨le_min (by positivity) (by positivity),
    (min_le_left _ _).trans (by linarith only [slot0]),
    (min_le_right _ _).trans (by linarith only [item0])⟩

include step in
private theorem slot_interval_targets {EA EB : ℝ} (EB0 : 0 ≤ EB)
    (meanA : nextHeight k h ε w*(1-γ)*(1-2*(k : ℝ)*γ*ε) ≤ EA ∧
      EA ≤ nextHeight k h ε w*(1+γ)*(1+2*(k : ℝ)*γ*ε))
    (meanB : EB ≤ 4*(k : ℝ)*(2*(k : ℝ)+w)*ε^2*h) :
    let H := nextHeight k h ε w
    let t := oneRoundTolerance k h γ ε w
    H*(1-γ*(1+20*(k : ℝ)*ε)) ≤ EA-t ∧
      EA+EB+2*t ≤ H*(1+γ*(1+20*(k : ℝ)*ε)) := by
  let H := nextHeight k h ε w
  let t := oneRoundTolerance k h γ ε w
  obtain ⟨t0, htol, _⟩ := oneRoundTolerance_bounds step
  change 0 ≤ t at t0
  change t ≤ γ*ε*H/4 at htol
  constructor
  · exact (slot_degree_window_of_means (A := EA-t) (B := EB) (d := EA-t) step
      (nextHeight_half step) ⟨le_rfl, by linarith⟩ meanA meanB
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).1
  · exact (slot_degree_window_of_means (A := EA+t) (B := EB+t) (d := EA+EB+2*t) step
      (nextHeight_half step) ⟨by linarith, by linarith⟩ meanA meanB
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).2

include step in
private theorem item_interval_target {EA EB : ℝ}
    (meanA : EA ≤ (1-(19/20)*ε)*w*nextHeight k h ε w)
    (meanB : EB ≤ 2*(k : ℝ)*(2*(k : ℝ)+w)*w*ε^2*h) :
    EA+EB+2*oneRoundTolerance k h γ ε w ≤ (1-ε/2)*w*nextHeight k h ε w := by
  let H := nextHeight k h ε w
  let t := oneRoundTolerance k h γ ε w
  obtain ⟨t0, _, htol⟩ := oneRoundTolerance_bounds step
  change 0 ≤ t at t0
  change t ≤ ε*w*H/16 at htol
  exact item_degree_window_of_means (A := EA+t) (B := EB+t) step (nextHeight_half step)
    (by linarith) meanA meanB (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

include geometry law in
private theorem covered_mass_eq_accepted_sum (root : Slot) :
    law.measure.mass (fun x => state.Covered incident (coordinates.input x).proposal
      (coordinates.input x).trial root) = ∑ i ∈ slotRow state incident items root,
        law.measure.mass (fun x => state.Accepted (coordinates.input x).proposal
          (coordinates.input x).trial i) := by
  let row := slotRow state incident items root
  let event := fun x => state.Covered incident (coordinates.input x).proposal (coordinates.input x).trial root
  let accepted := fun x i => state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i
  have he : (fun x : BitOutcome n => @ite ℝ (event x) (Classical.propDecidable _) 1 0) =
      countingStatistic row accepted := by
    funext x
    change _ = ((row.filter (accepted x)).card : ℝ)
    by_cases covered : event x
    · obtain ⟨i, hi, ha⟩ := covered
      have he : row.filter (accepted x) = {i} := by
        ext j
        constructor
        · intro hj
          have mem := Finset.mem_filter.mp hj
          apply Finset.mem_singleton.mpr
          by_contra different
          have overlap := (geometry.intersection i j).mpr
            ⟨root, hi, (Finset.mem_filter.mp mem.1).2.2⟩
          exact ha.2.2 j (Ne.symm different) overlap mem.2.1
        · intro hj
          have eq := Finset.mem_singleton.mp hj
          subst j
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨geometry.exhaustive i, ha.1.1, hi⟩, ha⟩
      have yes : event x := ⟨i, hi, ha⟩
      simp [yes, he]
    · have empty : row.filter (accepted x) = ∅ := by
        ext i
        simp only [Finset.notMem_empty, iff_false]
        intro hi
        obtain ⟨atRow, ha⟩ := Finset.mem_filter.mp hi
        exact covered ⟨i, (Finset.mem_filter.mp atRow).2.2, ha⟩
      simp [covered, empty]
  change law.measure.mass event = ∑ i ∈ row, law.measure.mass (fun x => accepted x i)
  change law.measure.expectation _ = _
  rw [he]
  exact expectation_countingStatistic law.measure row accepted

include geometry step law separated in
/-- A good uncovered slot is selected in the fresh round with
probability at least ε/2. -/
theorem fixed_slot_round_coverage (root : Slot)
    (degree : h*(1-γ) ≤ ((liveThrough state items incident root).card : ℝ))
    (degrees : RoundRegionDegreeBounds state items (slotRow state incident items root) incident slots h γ w) :
    ε/2 ≤ law.measure.mass (fun x => state.Covered incident (coordinates.input x).proposal
      (coordinates.input x).trial root) := by
  let row := slotRow state incident items root
  let a := (ε/h)*(1-ε*(2*(k : ℝ)+w))
  have small : ε*(2*(k : ℝ)+w) ≤ 1/10 := by
    have rate := mul_le_mul_of_nonneg_left (show 2*(k : ℝ)+w ≤ 2*((k : ℝ)+w+w^2+1) by
      nlinarith only [step.conflict_nonneg, sq_nonneg w]) step.epsilon_nonneg
    linarith only [rate, step.epsilon_scale, step.gamma_le]
  have a0 : 0 ≤ a := mul_nonneg (div_nonneg step.epsilon_nonneg step.height_pos.le) (by linarith)
  have pointwise (i : I) (hi : i ∈ row) :
      a ≤ law.measure.mass (fun x => state.Accepted (coordinates.input x).proposal
        (coordinates.input x).trial i) := by
    have live : state.live i := (Finset.mem_filter.mp hi).2.1
    have rejected := calibrated_rejection_bound geometry step law separated i live
      (degrees.conflict i (geometry.row_member_in_region hi live))
      (fun z hz => (degrees.slot z (geometry.row_slot_in_region hi live hz)).2)
    apply accepted_mass_manuscript_ge coordinates state law.measure i _ rejected
    have event : (fun x => state.Proposed (coordinates.input x).proposal i) =
        (fun x => x (coordinates.proposal i) = true) := by
      funext x
      simp [Nibble.State.Proposed, RoundCoordinates.input, live]
    rw [event]
    change (bernoulliTrials law.rate law.nonnegative law.atMostOne).mass _ = _
    rw [bernoulli_mass_true, law.proposal]
  have product : (1/2 : ℝ) ≤ (1-γ)*(1-ε*(2*(k : ℝ)+w)) := by
    calc
      _ ≤ (9/10 : ℝ)*(9/10) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith [step.gamma_le]) (by linarith)
        (by norm_num) (by linarith [step.gamma_le])
  rw [covered_mass_eq_accepted_sum geometry law root]
  calc
    _ = ε*(1/2) := by ring
    _ ≤ ε*((1-γ)*(1-ε*(2*(k : ℝ)+w))) := mul_le_mul_of_nonneg_left product step.epsilon_nonneg
    _ = h*(1-γ)*a := by unfold a; field_simp [step.height_pos.ne']
    _ ≤ (row.card : ℝ)*a := mul_le_mul_of_nonneg_right degree a0
    _ = ∑ _i ∈ row, a := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum pointwise

include geometry step law separated in
/-- One calibrated Bernoulli round preserves the degree window at a
fixed uncovered slot except with the stated root failure probability. -/
theorem fixed_slot_round_stability
    (root : Slot)
    (root_degree : h*(1-γ) ≤ ((liveThrough state items incident root).card : ℝ) ∧
      ((liveThrough state items incident root).card : ℝ) ≤ h*(1+γ))
    (degrees : RoundRegionDegreeBounds state items (slotRow state incident items root) incident slots h γ w)
    {Q : Nat} (cutoff : 4 ≤ Q) (mixed_le : ℓ ≤ Q) {θ : ℝ}
    (region : localExceptionEnvelope R (items.filter state.live) (slotRow state incident items root) slots Q ≤ θ)
    (large : 1000 * Real.sqrt ((localWitnessBound k Q : ℝ)*localCountBound k h w) +
      2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k h w <
      oneRoundTolerance k h γ ε w) :
    let H := nextHeight k h ε w
    law.measure.mass (fun x => ¬ state.Covered incident (coordinates.input x).proposal
      (coordinates.input x).trial root ∧
      (nextDegree state incident items coordinates.input root x < H*(1-γ*(1+20*(k : ℝ)*ε)) ∨
        H*(1+γ*(1+20*(k : ℝ)*ε)) < nextDegree state incident items coordinates.input root x)) ≤
      localFailureBound k Q h γ ε w θ := by
  let row := slotRow state incident items root
  let P := law.measure
  let good := CanonicalRoundGood coordinates state items row incident slots Q
  let trials := fun c => bernoulli (law.rate c) (law.nonnegative c) (law.atMostOne c)
  have Wpos : 0 < localWitnessBound k Q := by unfold localWitnessBound; positivity
  have caps := canonical_witness_bounds geometry separated row (· ≠ root) (fun _ => True)
    (Q := Q) (L := 3) (M := ℓ) (by omega) (by omega)
    (geometry.slot_test_row_cap root) (fun j _ => geometry.slot_conflict_test_row_cap root j)
  have exception : P.mass (fun x => ¬ good x) ≤ θ :=
    canonical_exception step law separated row degrees cutoff region
  have boundRow : (row.card : ℝ) ≤ localCountBound k h w :=
    (live_slot_count_le_two step root root_degree.2).trans (localCountBound_caps step).1
  have meanA := expectation_clean_slot_local_bounds coordinates state items incident slots
    law.rate law.nonnegative law.atMostOne step separated law.proposal (fun i _ => geometry.exhaustive i)
    geometry.slots_exact geometry.uniform geometry.disjoint_conflict geometry.codegree root root_degree
    (fun _ hi z hz => degrees.slot z (geometry.row_slot_in_region hi (Finset.mem_filter.mp hi).2.1 hz))
    (fun i hi => law.calibrated i (Finset.mem_filter.mp hi).2.1
      (degrees.conflict i (geometry.row_member_in_region hi (Finset.mem_filter.mp hi).2.1)))
  have meanB := expectation_deferred_slot_manuscript_le coordinates state incident slots items P root
    step.conflict_nonneg geometry.slots_exact geometry.uniform
    (live_slot_count_le_two step root root_degree.2)
    (fun _ hi _ hz => disturbance_from_region geometry step law separated row degrees hi
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hz).1)
  have meanB0 : 0 ≤ P.expectation (deferredRowCount state incident items coordinates.input root) :=
    P.expectation_nonneg _ (fun entry _ _ => (count_bounds row _ entry.1).1)
  have endpoint := slot_interval_targets step meanB0 meanA meanB
  have tail := fixed_slot_degree_failure_of_bounds incident coordinates state items root trials
    geometry.intersection good Wpos caps boundRow exception large
  dsimp only
  apply le_trans (P.mass_mono_of_almostSure ?_) tail
  rintro entry _ _ ⟨uncovered, below | above⟩
  · exact ⟨uncovered, .inl (below.trans_le endpoint.1)⟩
  · exact ⟨uncovered, .inr (endpoint.2.trans_lt above)⟩

include geometry step law separated in
/-- One calibrated Bernoulli round decreases the conflict degree at a
fixed live item except with the stated root failure probability. -/
theorem fixed_item_round_stability
    (root : I) (root_live : state.live root) (root_cap : ((conflictRow state items root).card : ℝ) ≤ w*h)
    (degrees : RoundRegionDegreeBounds state items (conflictRow state items root) incident slots h γ w)
    {Q : Nat} (cutoff : 4 ≤ Q) (mixed_le : ℓ ≤ Q) {θ : ℝ}
    (region : localExceptionEnvelope R (items.filter state.live) (conflictRow state items root) slots Q ≤ θ)
    (large : 1000 * Real.sqrt ((localWitnessBound k Q : ℝ)*localCountBound k h w) +
      2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k h w <
      oneRoundTolerance k h γ ε w) :
    law.measure.mass (fun x => (1-ε/2)*w*nextHeight k h ε w <
      nextConflictDegree state items coordinates.input root x) ≤ localFailureBound k Q h γ ε w θ := by
  let row := conflictRow state items root
  let P := law.measure
  let good := CanonicalRoundGood coordinates state items row incident slots Q
  let trials := fun c => bernoulli (law.rate c) (law.nonnegative c) (law.atMostOne c)
  have Wpos : 0 < localWitnessBound k Q := by unfold localWitnessBound; positivity
  have caps := canonical_witness_bounds geometry separated row (fun _ => True) (· ≠ root)
    (Q := Q) (L := ℓ) (M := 1) (by omega) (by omega)
    (fun z _ => geometry.mixed root z) (geometry.item_conflict_test_row_cap root)
  have exception : P.mass (fun x => ¬ good x) ≤ θ :=
    canonical_exception step law separated row degrees cutoff region
  have boundRow : (row.card : ℝ) ≤ localCountBound k h w :=
    root_cap.trans (localCountBound_caps step).2
  have meanA := expectation_clean_item_local_le coordinates state items incident slots
    law.rate law.nonnegative law.atMostOne step separated law.proposal (fun i _ => geometry.exhaustive i)
    geometry.slots_exact geometry.uniform geometry.disjoint_conflict geometry.codegree root root_live root_cap
    (fun _ hi z hz => degrees.slot z (geometry.row_slot_in_region hi (Finset.mem_filter.mp hi).2.1 hz))
    (fun i hi => law.calibrated i (Finset.mem_filter.mp hi).2.1
      (degrees.conflict i (geometry.row_member_in_region hi (Finset.mem_filter.mp hi).2.1)))
  have meanB := expectation_deferred_item_manuscript_le coordinates state incident slots items P root
    step.conflict_nonneg geometry.slots_exact geometry.uniform root_cap
    (fun _ hi _ hz => disturbance_from_region geometry step law separated row degrees hi
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hz).1)
  have endpoint := item_interval_target step meanA meanB
  have tail := fixed_item_degree_failure_of_bounds incident coordinates state items root trials
    geometry.intersection good Wpos caps boundRow exception large
  exact (P.mass_mono_of_almostSure (fun entry _ _ exceed => endpoint.trans_lt exceed)).trans tail

end Probability

end
end WeakTotalColoring.Talagrand.NibbleConcentration

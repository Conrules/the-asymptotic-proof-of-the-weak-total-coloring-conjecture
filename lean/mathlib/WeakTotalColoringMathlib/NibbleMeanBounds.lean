import WeakTotalColoringMathlib.NibbleExpectations
import WeakTotalColoringMathlib.NibbleRateBounds

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)
variable (items : Finset I) (incident : I → Slot → Prop) (slots : I → Finset Slot)
variable (p : Fin n → ℝ) (nonneg : ∀ c, 0 ≤ p c) (leOne : ∀ c, p c ≤ 1)

private theorem exclude_root_slot_card {k : Nat} (slots : Finset Slot) {slot : Slot}
    (incl : slot ∈ slots) (hcard : slots.card = k) :
    (@Finset.filter _ (· ≠ slot) (fun z => Classical.propDecidable (z ≠ slot)) slots).card = k-1 := by
  have he : @Finset.filter _ (· ≠ slot) (fun z => Classical.propDecidable (z ≠ slot)) slots =
      slots.erase slot := by
    ext z
    simp [and_comm]
  rw [he]
  have h := Finset.card_erase_add_one incl
  omega

private theorem rate_perturbation_le_one {k h γ ε w : ℝ} (step : SmallRoundParameters k h γ ε w) :
    2*k*γ*ε ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right step.rank_gamma step.epsilon_nonneg
  linarith only [h, step.epsilon_le, step.gamma_le]

/-- The clean-slot mean falls in the manuscript's two-sided window. -/
theorem expectation_clean_slot_local_bounds {k : Nat} {h γ ε w : ℝ}
    (step : SmallRoundParameters (k : ℝ) h γ ε w)
    (separated : coordinates.Separated) (proposal : ∀ j, p (coordinates.proposal j) = ε/h)
    (live : ∀ j, state.live j → j ∈ items)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (uniform : ∀ i, (slots i).card = k)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (codegree : ∀ a b, a ≠ b →
      ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3)
    (slot : Slot)
    (root_degree : h*(1-γ) ≤ ((liveThrough state items incident slot).card : ℝ) ∧
      ((liveThrough state items incident slot).card : ℝ) ≤ h*(1+γ))
    (degrees : ∀ i ∈ slotRow state incident items slot, ∀ z ∈ slots i,
      h*(1-γ) ≤ ((liveThrough state items incident z).card : ℝ) ∧
        ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ))
    (calibrated : ∀ i ∈ slotRow state incident items slot, p (coordinates.trial i) *
      (1-ε/h) ^ (conflictingProposals state items (fun _ => True) i).card = 1-ε*w) :
    let h' := h * Real.exp (-ε*((k : ℝ)-1+w))
    let E := (bernoulliTrials p nonneg leOne).expectation
      (cleanRowCount state incident items coordinates.input slot)
    h'*(1-γ)*(1-2*(k : ℝ)*γ*ε) ≤ E ∧ E ≤ h'*(1+γ)*(1+2*(k : ℝ)*γ*ε) := by
  dsimp only
  rw [expectation_clean_slot coordinates state items incident slots p nonneg leOne separated proposal
    live slots_exact conflict_disjoint slot calibrated]
  let ratio := Real.exp (-ε*((k : ℝ)-1+w))
  let lo := ratio * (1-2*(k : ℝ)*γ*ε)
  let hi := ratio * (1+2*(k : ℝ)*γ*ε)
  have lo0 : 0 ≤ lo := mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (rate_perturbation_le_one step))
  have hi0 : 0 ≤ hi := by
    have g0 := step.gamma_nonneg
    have e0 := step.epsilon_nonneg
    dsimp [hi, ratio]
    positivity
  let row := slotRow state incident items slot
  have bounds : h*(1-γ) ≤ (row.card : ℝ) ∧ (row.card : ℝ) ≤ h*(1+γ) := root_degree
  let term := fun i => (1-ε/h) ^ (touchingProposals state items incident slots (· ≠ slot) i).card * (1-ε*w)
  have pointwise (i : I) (inRow : i ∈ row) : lo ≤ term i ∧ term i ≤ hi := by
    let j := (touchingProposals state items incident slots (· ≠ slot) i).card
    have inSlot : slot ∈ slots i := (slots_exact i slot).mpr (Finset.mem_filter.mp inRow).2.2
    have m := exclude_root_slot_card (slots i) inSlot (uniform i)
    have kpos : 1 ≤ k := by exact_mod_cast step.rank
    have geom := touchingProposals_card_interval state items incident slots (· ≠ slot) i codegree
      m (fun z hz => degrees i inRow z
        ((@Finset.mem_filter _ (· ≠ slot) (fun s => Classical.propDecidable (s ≠ slot)) _ _).mp hz).1)
    rw [Nat.cast_sub kpos, Nat.cast_one] at geom
    have square : ((k : ℝ)-1)^2 ≤ (k : ℝ)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr step.rank) (by linarith) _
    have lower : ((k : ℝ)-1)*(1-γ)*h - 2*(k : ℝ)^2 ≤ (j : ℝ) := by
      change _ ≤ ((touchingProposals state items incident slots (· ≠ slot) i).card : ℝ)
      linarith only [geom.1, square]
    have upper : (j : ℝ) ≤ ((k : ℝ)-1)*(1+γ)*h := by
      change ((touchingProposals state items incident slots (· ≠ slot) i).card : ℝ) ≤ _
      linarith only [geom.2]
    exact clean_slot_rate_window j step lower upper
  change h*ratio*(1-γ)*(1-2*(k : ℝ)*γ*ε) ≤ ∑ i ∈ row, term i ∧
    (∑ i ∈ row, term i) ≤ h*ratio*(1+γ)*(1+2*(k : ℝ)*γ*ε)
  constructor
  · calc
      _ = h*(1-γ)*lo := by unfold lo; ring
      _ ≤ (row.card : ℝ)*lo := mul_le_mul_of_nonneg_right bounds.1 lo0
      _ = ∑ _i ∈ row, lo := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (pointwise i hi).1)
  · calc
      _ ≤ ∑ _i ∈ row, hi := Finset.sum_le_sum (fun i hj => (pointwise i hj).2)
      _ = (row.card : ℝ)*hi := by simp [nsmul_eq_mul]
      _ ≤ h*(1+γ)*hi := mul_le_mul_of_nonneg_right bounds.2 hi0
      _ = _ := by unfold hi; ring

/-- The clean conflict-neighbor mean has the manuscript's 0.95ε deficit. -/
theorem expectation_clean_item_local_le {k : Nat} {h γ ε w : ℝ}
    (step : SmallRoundParameters (k : ℝ) h γ ε w)
    (separated : coordinates.Separated) (proposal : ∀ j, p (coordinates.proposal j) = ε/h)
    (live : ∀ j, state.live j → j ∈ items)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (uniform : ∀ i, (slots i).card = k)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (codegree : ∀ a b, a ≠ b →
      ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3)
    (root : I) (rootLive : state.live root) (rowCap : ((conflictRow state items root).card : ℝ) ≤ w*h)
    (degrees : ∀ i ∈ conflictRow state items root, ∀ z ∈ slots i,
      h*(1-γ) ≤ ((liveThrough state items incident z).card : ℝ) ∧
        ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ))
    (calibrated : ∀ i ∈ conflictRow state items root, p (coordinates.trial i) *
      (1-ε/h) ^ (conflictingProposals state items (fun _ => True) i).card = 1-ε*w) :
    (bernoulliTrials p nonneg leOne).expectation
      (cleanConflictCount state incident items coordinates.input root) ≤
        (1-(19/20)*ε)*w*(h*Real.exp (-ε*((k : ℝ)-1+w))) := by
  have p_lt_one : ε/h < 1 := by linarith [step.proposal_le_epsilon, step.epsilon_le, step.gamma_le]
  rw [expectation_clean_item coordinates state items incident slots p nonneg leOne separated proposal p_lt_one
    live slots_exact conflict_disjoint root rootLive calibrated]
  let row := conflictRow state items root
  let bound := Real.exp (-ε*((k : ℝ)-1+w))*(1-(19/20)*ε)
  have bound0 : 0 ≤ bound := mul_nonneg (Real.exp_pos _).le
    (by linarith only [step.epsilon_le, step.gamma_le])
  let term := fun i => (1-ε/h) ^ (touchingProposals state items incident slots (fun _ => True) i).card *
    ((1-ε*w)/(1-ε/h))
  have pointwise (i : I) (inRow : i ∈ row) : term i ≤ bound := by
    let j := (touchingProposals state items incident slots (fun _ => True) i).card
    have m : (@Finset.filter _ (fun _ => True) (fun _ => Classical.propDecidable True) (slots i)).card = k := by
      have he : @Finset.filter _ (fun _ => True) (fun _ => Classical.propDecidable True) (slots i) = slots i := by
        ext z
        simp
      rw [he, uniform]
    have geom := touchingProposals_card_interval state items incident slots (fun _ => True) i codegree
      m (fun z hz => degrees i inRow z
        ((@Finset.mem_filter _ (fun _ => True) (fun _ => Classical.propDecidable True) _ _).mp hz).1)
    have lower : (k : ℝ)*(1-γ)*h - 2*(k : ℝ)^2 ≤ (j : ℝ) := by
      change _ ≤ ((touchingProposals state items incident slots (fun _ => True) i).card : ℝ)
      linarith only [geom.1]
    have rate := clean_conflict_rate_upper j step lower
    unfold term
    rw [← mul_div_assoc]
    exact rate
  change (∑ i ∈ row, term i) ≤ _
  calc
    _ ≤ ∑ _i ∈ row, bound := Finset.sum_le_sum pointwise
    _ = (row.card : ℝ)*bound := by simp [nsmul_eq_mul]
    _ ≤ (w*h)*bound := mul_le_mul_of_nonneg_right rowCap bound0
    _ = _ := by unfold bound; ring

theorem expectation_clean_slot_manuscript_bounds {k : Nat} {h γ ε w : ℝ}
    (step : SmallRoundParameters (k : ℝ) h γ ε w)
    (separated : coordinates.Separated) (proposal : ∀ j, p (coordinates.proposal j) = ε/h)
    (live : ∀ j, state.live j → j ∈ items)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (uniform : ∀ i, (slots i).card = k)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (codegree : ∀ a b, a ≠ b →
      ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3)
    (degrees : ∀ z, h*(1-γ) ≤ ((liveThrough state items incident z).card : ℝ) ∧
      ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ))
    (slot : Slot)
    (calibrated : ∀ i ∈ slotRow state incident items slot, p (coordinates.trial i) *
      (1-ε/h) ^ (conflictingProposals state items (fun _ => True) i).card = 1-ε*w) :
    let h' := h * Real.exp (-ε*((k : ℝ)-1+w))
    let E := (bernoulliTrials p nonneg leOne).expectation
      (cleanRowCount state incident items coordinates.input slot)
    h'*(1-γ)*(1-2*(k : ℝ)*γ*ε) ≤ E ∧ E ≤ h'*(1+γ)*(1+2*(k : ℝ)*γ*ε) :=
  expectation_clean_slot_local_bounds coordinates state items incident slots p nonneg leOne step separated
    proposal live slots_exact uniform conflict_disjoint codegree slot (degrees slot)
    (fun _ _ z _ => degrees z) calibrated

theorem expectation_clean_item_manuscript_le {k : Nat} {h γ ε w : ℝ}
    (step : SmallRoundParameters (k : ℝ) h γ ε w)
    (separated : coordinates.Separated) (proposal : ∀ j, p (coordinates.proposal j) = ε/h)
    (live : ∀ j, state.live j → j ∈ items)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (uniform : ∀ i, (slots i).card = k)
    (conflict_disjoint : ∀ i j, R.conflicts i j → ∀ z, incident i z → ¬ incident j z)
    (codegree : ∀ a b, a ≠ b →
      ((liveThrough state items incident a) ∩ (liveThrough state items incident b)).card ≤ 3)
    (degrees : ∀ z, h*(1-γ) ≤ ((liveThrough state items incident z).card : ℝ) ∧
      ((liveThrough state items incident z).card : ℝ) ≤ h*(1+γ))
    (root : I) (rootLive : state.live root) (rowCap : ((conflictRow state items root).card : ℝ) ≤ w*h)
    (calibrated : ∀ i ∈ conflictRow state items root, p (coordinates.trial i) *
      (1-ε/h) ^ (conflictingProposals state items (fun _ => True) i).card = 1-ε*w) :
    (bernoulliTrials p nonneg leOne).expectation
      (cleanConflictCount state incident items coordinates.input root) ≤
        (1-(19/20)*ε)*w*(h*Real.exp (-ε*((k : ℝ)-1+w))) :=
  expectation_clean_item_local_le coordinates state items incident slots p nonneg leOne step separated
    proposal live slots_exact uniform conflict_disjoint codegree root rootLive rowCap
    (fun _ _ z _ => degrees z) calibrated

end
end WeakTotalColoring.Talagrand.NibbleConcentration

import Std

namespace WeakTotalColoring

universe u v

/-! Finite probability distributions with rational weights. -/

namespace FiniteProbability

/-- Sum of a function's values weighted by a finite list of masses. -/
def weightedSum {Ω : Type u} (f : Ω → Rat) : List (Ω × Rat) → Rat
  | [] => 0
  | (a, w) :: rows => w * f a + weightedSum f rows

end FiniteProbability

/-- A finite probability distribution. Repeated outcomes are allowed, and their masses add. -/
structure FiniteProbability (Ω : Type u) where
  support : List (Ω × Rat)
  nonneg : ∀ row ∈ support, 0 ≤ row.2
  normalized : FiniteProbability.weightedSum (fun _ => 1) support = 1

namespace FiniteProbability

variable {Ω : Type u} {A : Type v}

/-- Expectation of a rational-valued random variable. -/
def expectation (P : FiniteProbability Ω) (f : Ω → Rat) : Rat :=
  weightedSum f P.support

/-- Mass of an event indicated by a Boolean predicate. -/
def mass (P : FiniteProbability Ω) (event : Ω → Bool) : Rat :=
  P.expectation (fun ω => if event ω then 1 else 0)

/-- A property holds on every outcome with positive mass. -/
def AlmostSure (P : FiniteProbability Ω) (property : Ω → Prop) : Prop :=
  ∀ row ∈ P.support, 0 < row.2 → property row.1

theorem AlmostSure.mono {P : FiniteProbability Ω} {p q : Ω → Prop}
    (h : P.AlmostSure p) (hpq : ∀ ω, p ω → q ω) : P.AlmostSure q :=
  fun row hrow hw => hpq row.1 (h row hrow hw)

theorem expectation_indicator (P : FiniteProbability Ω) (event : Ω → Bool) :
    P.expectation (fun ω => if event ω then 1 else 0) = P.mass event :=
  rfl

@[simp] theorem mass_univ (P : FiniteProbability Ω) : P.mass (fun _ => true) = 1 :=
  P.normalized

@[simp] theorem expectation_one (P : FiniteProbability Ω) : P.expectation (fun _ => 1) = 1 :=
  P.normalized

private theorem weightedSum_add (f g : Ω → Rat) (rows : List (Ω × Rat)) :
    weightedSum (fun ω => f ω + g ω) rows = weightedSum f rows + weightedSum g rows := by
  induction rows with
  | nil => exact (Rat.zero_add 0).symm
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp only [weightedSum, Rat.mul_add, ih]
    ac_rfl

theorem expectation_add (P : FiniteProbability Ω) (f g : Ω → Rat) :
    P.expectation (fun ω => f ω + g ω) = P.expectation f + P.expectation g :=
  weightedSum_add f g P.support

private theorem weightedSum_mul_left (c : Rat) (f : Ω → Rat) (rows : List (Ω × Rat)) :
    weightedSum (fun ω => c * f ω) rows = c * weightedSum f rows := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp only [weightedSum, ih, Rat.mul_add]
    rw [← Rat.mul_assoc, Rat.mul_comm w c, Rat.mul_assoc]

theorem expectation_mul_left (P : FiniteProbability Ω) (c : Rat) (f : Ω → Rat) :
    P.expectation (fun ω => c * f ω) = c * P.expectation f :=
  weightedSum_mul_left c f P.support

theorem expectation_mul_right (P : FiniteProbability Ω) (c : Rat) (f : Ω → Rat) :
    P.expectation (fun ω => f ω * c) = P.expectation f * c := by
  simpa only [Rat.mul_comm _ c] using P.expectation_mul_left c f

@[simp] theorem expectation_const (P : FiniteProbability Ω) (c : Rat) :
    P.expectation (fun _ => c) = c := by
  simpa only [Rat.mul_one, P.expectation_one] using P.expectation_mul_left c (fun _ => 1)

theorem mass_const (P : FiniteProbability Ω) (b : Bool) :
    P.mass (fun _ => b) = if b then 1 else 0 := by
  cases b <;> simp [mass]

private theorem weightedSum_mono {rows : List (Ω × Rat)}
    (hrows : ∀ row ∈ rows, 0 ≤ row.2) {f g : Ω → Rat}
    (h : ∀ row ∈ rows, 0 < row.2 → f row.1 ≤ g row.1) : weightedSum f rows ≤ weightedSum g rows := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    have hw : 0 ≤ w := hrows (ω, w) List.mem_cons_self
    have htail := ih (fun row hr => hrows row (List.mem_cons_of_mem _ hr))
      (fun row hr => h row (List.mem_cons_of_mem _ hr))
    have hhead : w * f ω ≤ w * g ω := by
      rcases Rat.le_iff_lt_or_eq.mp hw with hpos | hzero
      · exact Rat.mul_le_mul_of_nonneg_left (h (ω, w) List.mem_cons_self hpos) hw
      · rw [← hzero, Rat.zero_mul, Rat.zero_mul]
        exact Rat.le_refl
    exact Rat.le_trans (Rat.add_le_add_right.mpr hhead) (Rat.add_le_add_left.mpr htail)

theorem expectation_mono_of_almostSure (P : FiniteProbability Ω) {f g : Ω → Rat}
    (h : P.AlmostSure (fun ω => f ω ≤ g ω)) : P.expectation f ≤ P.expectation g :=
  weightedSum_mono P.nonneg h

theorem expectation_congr_of_almostSure (P : FiniteProbability Ω) {f g : Ω → Rat}
    (h : P.AlmostSure (fun ω => f ω = g ω)) : P.expectation f = P.expectation g := by
  apply Rat.le_antisymm
  · exact P.expectation_mono_of_almostSure (h.mono fun _ he => he ▸ Rat.le_refl)
  · exact P.expectation_mono_of_almostSure (h.mono fun _ he => he ▸ Rat.le_refl)

theorem expectation_mono (P : FiniteProbability Ω) {f g : Ω → Rat}
    (h : ∀ ω, f ω ≤ g ω) : P.expectation f ≤ P.expectation g :=
  P.expectation_mono_of_almostSure (fun row _ _ => h row.1)

theorem expectation_nonneg (P : FiniteProbability Ω) {f : Ω → Rat}
    (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expectation f := by
  simpa only [P.expectation_const] using P.expectation_mono h

theorem mass_mono (P : FiniteProbability Ω) {a b : Ω → Bool}
    (h : ∀ ω, a ω = true → b ω = true) : P.mass a ≤ P.mass b := by
  apply P.expectation_mono
  intro ω
  specialize h ω
  cases ha : a ω <;> cases hb : b ω <;> simp_all <;> decide

theorem mass_nonneg (P : FiniteProbability Ω) (event : Ω → Bool) : 0 ≤ P.mass event := by
  apply P.expectation_nonneg
  intro ω
  split
  · decide
  · exact Rat.le_refl

theorem mass_le_one (P : FiniteProbability Ω) (event : Ω → Bool) : P.mass event ≤ 1 := by
  simpa only [mass_univ] using P.mass_mono (a := event) (b := fun _ => true) (fun _ _ => rfl)

/-- Partition an event according to whether a second event occurs. -/
theorem mass_partition (P : FiniteProbability Ω) (a b : Ω → Bool) :
    P.mass (fun ω => !b ω && a ω) + P.mass (fun ω => b ω && a ω) = P.mass a := by
  simp only [mass, ← expectation_add]
  apply congrArg P.expectation
  funext ω
  rcases Bool.eq_false_or_eq_true (a ω) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (b ω) with hb | hb <;> simp [ha, hb, Rat.zero_add, Rat.add_zero]

private theorem weightedSum_eq_zero (f : Ω → Rat) (rows : List (Ω × Rat))
    (h : ∀ row ∈ rows, f row.1 = 0) : weightedSum f rows = 0 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row with
    | mk ω w =>
      have hhead := h (ω, w) List.mem_cons_self
      have htail := ih fun row hr => h row (List.mem_cons_of_mem _ hr)
      simp [weightedSum, hhead, htail, Rat.zero_add]

/-- Positive mass gives a supporting outcome in the event. -/
theorem exists_of_mass_pos (P : FiniteProbability Ω) (event : Ω → Bool) (h : 0 < P.mass event) :
    ∃ row ∈ P.support, event row.1 = true := by
  classical
  by_cases hfound : ∃ row ∈ P.support, event row.1 = true
  · exact hfound
  exfalso
  have hz : P.mass event = 0 := weightedSum_eq_zero _ P.support fun row hr => by
    have he : event row.1 = false := Bool.eq_false_iff.mpr fun he => hfound ⟨row, hr, he⟩
    simp [he]
  exact Rat.lt_irrefl (hz ▸ h)

/-- Every probability distribution has at least one supporting outcome. -/
theorem nonempty (P : FiniteProbability Ω) : Nonempty Ω := by
  obtain ⟨row, _⟩ := P.exists_of_mass_pos (fun _ => true) (by rw [mass_univ]; decide)
  exact ⟨row.1⟩

/-- The deterministic distribution concentrated on `ω`. -/
def point (ω : Ω) : FiniteProbability Ω where
  support := [(ω, 1)]
  nonneg := by
    intro row hr
    obtain rfl : row = (ω, 1) := List.mem_singleton.mp hr
    change (0 : Rat) ≤ 1
    decide
  normalized := by simp [weightedSum, Rat.add_zero]

@[simp] theorem expectation_point (ω : Ω) (f : Ω → Rat) : (point ω).expectation f = f ω := by
  simp [point, expectation, weightedSum, Rat.add_zero]

@[simp] theorem mass_point (ω : Ω) (event : Ω → Bool) :
    (point ω).mass event = if event ω then 1 else 0 := by
  rw [← expectation_indicator, expectation_point]

private theorem weightedSum_map (f : Ω → A) (g : A → Rat) (rows : List (Ω × Rat)) :
    weightedSum g (rows.map fun row => (f row.1, row.2)) = weightedSum (fun ω => g (f ω)) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih]

/-- Push a distribution forward along a deterministic map. -/
def map (P : FiniteProbability Ω) (f : Ω → A) : FiniteProbability A where
  support := P.support.map fun row => (f row.1, row.2)
  nonneg := by
    intro row hr
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
    exact P.nonneg source hs
  normalized := by
    exact (weightedSum_map f (fun _ => 1) P.support).trans P.expectation_one

@[simp] theorem expectation_map (P : FiniteProbability Ω) (f : Ω → A) (g : A → Rat) :
    (P.map f).expectation g = P.expectation (fun ω => g (f ω)) :=
  weightedSum_map f g P.support

@[simp] theorem mass_map (P : FiniteProbability Ω) (f : Ω → A) (event : A → Bool) :
    (P.map f).mass event = P.mass (fun ω => event (f ω)) := by
  rw [← expectation_indicator, expectation_map, expectation_indicator]

theorem almostSure_map (P : FiniteProbability Ω) (f : Ω → A) (p : A → Prop)
    (h : P.AlmostSure (fun ω => p (f ω))) : (P.map f).AlmostSure p := by
  intro row hrow hw
  obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hrow
  exact h source hsource hw

private theorem weightedSum_append (f : Ω → Rat) (s t : List (Ω × Rat)) :
    weightedSum f (s ++ t) = weightedSum f s + weightedSum f t := by
  induction s with
  | nil => simp [weightedSum, Rat.zero_add]
  | cons row s ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih, Rat.add_assoc]

private theorem weightedSum_nonneg (f : Ω → Rat) (rows : List (Ω × Rat))
    (hrows : ∀ row ∈ rows, 0 ≤ row.2) (h : ∀ row ∈ rows, 0 < row.2 → 0 ≤ f row.1) :
    0 ≤ weightedSum f rows := by
  have hmono := weightedSum_mono (f := fun _ => 0) (g := f) hrows h
  rw [weightedSum_eq_zero _ _ (fun _ _ => rfl)] at hmono
  exact hmono

/-- The zero-mean branch of Lemma 3.5 for a nonnegative random variable. -/
theorem almostSure_zero_of_nonnegative_expectation_zero (P : FiniteProbability Ω) (f : Ω → Rat)
    (h : P.AlmostSure (fun ω => 0 ≤ f ω)) (hzero : P.expectation f = 0) :
    P.AlmostSure (fun ω => f ω = 0) := by
  intro row hrow hweight
  have hnonneg := h row hrow hweight
  apply Rat.le_antisymm _ hnonneg
  apply Rat.not_lt.mp
  intro hpos
  obtain ⟨before, after, hs⟩ := List.append_of_mem hrow
  have before_in : before ⊆ P.support := fun _ hmem => hs.symm ▸ List.mem_append_left _ hmem
  have after_in : after ⊆ P.support := fun _ hmem => hs.symm ▸
    List.mem_append_right _ (List.mem_cons_of_mem _ hmem)
  have hbefore := weightedSum_nonneg f before (fun item hmem => P.nonneg item (before_in hmem))
    (fun item hmem => h item (before_in hmem))
  have hafter := weightedSum_nonneg f after (fun item hmem => P.nonneg item (after_in hmem))
    (fun item hmem => h item (after_in hmem))
  have hterm := Rat.mul_pos hweight hpos
  cases row with
  | mk ω w =>
    unfold expectation at hzero
    rw [hs, weightedSum_append, weightedSum] at hzero
    grind

private theorem weightedSum_scale (c : Rat) (f : Ω → Rat) (rows : List (Ω × Rat)) :
    weightedSum f (rows.map fun row => (row.1, c * row.2)) = c * weightedSum f rows := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih, Rat.mul_assoc, Rat.mul_add]

private def bindRows (K : Ω → FiniteProbability A) (rows : List (Ω × Rat)) : List (A × Rat) :=
  rows.flatMap fun row => (K row.1).support.map fun result => (result.1, row.2 * result.2)

private theorem weightedSum_bind (K : Ω → FiniteProbability A) (f : A → Rat)
    (rows : List (Ω × Rat)) :
    weightedSum f (bindRows K rows) = weightedSum (fun ω => (K ω).expectation f) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    change weightedSum f (((K ω).support.map fun result => (result.1, w * result.2)) ++
      bindRows K rows) = w * (K ω).expectation f + weightedSum (fun a => (K a).expectation f) rows
    rw [weightedSum_append, weightedSum_scale, ih]
    rfl

/-- Draw from `P`, then from the distribution selected by the first outcome. -/
def bind (P : FiniteProbability Ω) (K : Ω → FiniteProbability A) : FiniteProbability A where
  support := bindRows K P.support
  nonneg := by
    intro row hr
    obtain ⟨source, hs, hout⟩ := List.mem_flatMap.mp hr
    obtain ⟨result, hresult, rfl⟩ := List.mem_map.mp hout
    exact Rat.mul_nonneg (P.nonneg source hs) ((K source.1).nonneg result hresult)
  normalized := by
    change weightedSum (fun _ => 1) (bindRows K P.support) = 1
    rw [weightedSum_bind]
    exact (show P.expectation (fun ω => (K ω).expectation (fun _ => 1)) = 1 by simp)

@[simp] theorem expectation_bind (P : FiniteProbability Ω) (K : Ω → FiniteProbability A)
    (f : A → Rat) : (P.bind K).expectation f = P.expectation (fun ω => (K ω).expectation f) :=
  weightedSum_bind K f P.support

theorem almostSure_bind (P : FiniteProbability Ω) (K : Ω → FiniteProbability A) (p : A → Prop)
    (h : P.AlmostSure (fun ω => (K ω).AlmostSure p)) : (P.bind K).AlmostSure p := by
  intro row hrow hpositive
  obtain ⟨source, hsource, hout⟩ := List.mem_flatMap.mp hrow
  obtain ⟨result, hresult, rfl⟩ := List.mem_map.mp hout
  have hwp : 0 < source.2 := by
    rcases Rat.le_iff_lt_or_eq.mp (P.nonneg source hsource) with hpos | hz
    · exact hpos
    · simp [← hz] at hpositive
  have hwq : 0 < result.2 := by
    rcases Rat.le_iff_lt_or_eq.mp ((K source.1).nonneg result hresult) with hpos | hz
    · exact hpos
    · simp [← hz] at hpositive
  exact h source hsource hwp result hresult hwq

/-- Independent product of two distributions. -/
def product (P : FiniteProbability Ω) (Q : FiniteProbability A) : FiniteProbability (Ω × A) :=
  P.bind fun ω => Q.map fun a => (ω, a)

theorem expectation_product (P : FiniteProbability Ω) (Q : FiniteProbability A)
    (f : Ω × A → Rat) :
    (P.product Q).expectation f = P.expectation (fun ω => Q.expectation (fun a => f (ω, a))) := by
  simp [product]

theorem mass_product (P : FiniteProbability Ω) (Q : FiniteProbability A)
    (event : Ω × A → Bool) :
    (P.product Q).mass event = P.expectation (fun ω => Q.mass (fun a => event (ω, a))) := by
  rw [← expectation_indicator, expectation_product]
  simp only [expectation_indicator]

end FiniteProbability
end WeakTotalColoring

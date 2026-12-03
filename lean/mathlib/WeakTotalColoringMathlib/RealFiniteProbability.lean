import Mathlib.Data.Real.Basic

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical

namespace RealFiniteProbability

/-- The real-valued sum on a finite list of weighted outcomes. -/
def weightedSum {Ω : Type u} (f : Ω → ℝ) : List (Ω × ℝ) → ℝ
  | [] => 0
  | (ω, w) :: rest => w * f ω + weightedSum f rest

end RealFiniteProbability

/-- A probability law supported on a finite list of outcomes, with real weights. -/
structure RealFiniteProbability (Ω : Type u) where
  support : List (Ω × ℝ)
  nonneg : ∀ row ∈ support, 0 ≤ row.2
  normalized : RealFiniteProbability.weightedSum (fun _ => 1) support = 1

namespace RealFiniteProbability

variable {Ω : Type u} {A : Type v}

def expectation (P : RealFiniteProbability Ω) (f : Ω → ℝ) : ℝ := weightedSum f P.support

def mass (P : RealFiniteProbability Ω) (event : Ω → Prop) : ℝ :=
  P.expectation fun ω => if event ω then 1 else 0

/-- The property holds on all positive-weight outcomes. -/
def AlmostSure (P : RealFiniteProbability Ω) (p : Ω → Prop) : Prop :=
  ∀ row ∈ P.support, 0 < row.2 → p row.1

theorem AlmostSure.mono {P : RealFiniteProbability Ω} {p q : Ω → Prop}
    (h : P.AlmostSure p) (hpq : ∀ ω, p ω → q ω) : P.AlmostSure q :=
  fun row hw hp => hpq row.1 (h row hw hp)

private theorem weightedSum_add (f g : Ω → ℝ) (rows : List (Ω × ℝ)) :
    weightedSum (fun ω => f ω + g ω) rows = weightedSum f rows + weightedSum g rows := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp only [weightedSum, mul_add, ih]
    ac_rfl

theorem expectation_add (P : RealFiniteProbability Ω) (f g : Ω → ℝ) :
    P.expectation (fun ω => f ω + g ω) = P.expectation f + P.expectation g :=
  weightedSum_add f g P.support

private theorem weightedSum_mul (c : ℝ) (f : Ω → ℝ) (rows : List (Ω × ℝ)) :
    weightedSum (fun ω => c * f ω) rows = c * weightedSum f rows := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp only [weightedSum, ih, mul_add]
    ac_rfl

theorem expectation_mul (P : RealFiniteProbability Ω) (c : ℝ) (f : Ω → ℝ) :
    P.expectation (fun ω => c * f ω) = c * P.expectation f :=
  weightedSum_mul c f P.support

@[simp] theorem expectation_const (P : RealFiniteProbability Ω) (c : ℝ) :
    P.expectation (fun _ => c) = c := by
  simpa [show P.expectation (fun _ => 1) = 1 from P.normalized] using P.expectation_mul c (fun _ => 1)

private theorem weightedSum_mono {rows : List (Ω × ℝ)} {f g : Ω → ℝ}
    (hn : ∀ row ∈ rows, 0 ≤ row.2)
    (hfg : ∀ row ∈ rows, 0 < row.2 → f row.1 ≤ g row.1) : weightedSum f rows ≤ weightedSum g rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    have hw := hn (ω, w) List.mem_cons_self
    refine add_le_add ?_ (ih (fun row h => hn row (List.mem_cons_of_mem _ h))
      (fun row h => hfg row (List.mem_cons_of_mem _ h)))
    rcases hw.eq_or_lt with hw₀ | hw₀
    · change 0 = w at hw₀
      simp [← hw₀]
    · exact mul_le_mul_of_nonneg_left (hfg (ω, w) List.mem_cons_self hw₀) hw

theorem expectation_mono_of_almostSure (P : RealFiniteProbability Ω) {f g : Ω → ℝ}
    (h : P.AlmostSure (fun ω => f ω ≤ g ω)) : P.expectation f ≤ P.expectation g :=
  weightedSum_mono P.nonneg h

theorem expectation_congr_of_almostSure (P : RealFiniteProbability Ω) {f g : Ω → ℝ}
    (h : P.AlmostSure (fun ω => f ω = g ω)) : P.expectation f = P.expectation g :=
  le_antisymm (P.expectation_mono_of_almostSure (h.mono fun _ he => he.le))
    (P.expectation_mono_of_almostSure (h.mono fun _ he => he.ge))

theorem expectation_nonneg (P : RealFiniteProbability Ω) (f : Ω → ℝ)
    (h : P.AlmostSure (fun ω => 0 ≤ f ω)) : 0 ≤ P.expectation f := by
  simpa using P.expectation_mono_of_almostSure (f := fun _ => 0) h

theorem mass_mono_of_almostSure (P : RealFiniteProbability Ω) {a b : Ω → Prop}
    (h : P.AlmostSure (fun ω => a ω → b ω)) : P.mass a ≤ P.mass b := by
  unfold mass
  apply P.expectation_mono_of_almostSure
  intro row hrow hp
  by_cases ha : a row.1
  · simp [ha, h row hrow hp ha]
  · by_cases hb : b row.1 <;> simp [ha, hb]

theorem mass_or_le (P : RealFiniteProbability Ω) (s t : Ω → Prop) :
    P.mass (fun ω => s ω ∨ t ω) ≤ P.mass s + P.mass t := by
  unfold mass
  rw [← expectation_add]
  apply P.expectation_mono_of_almostSure
  intro row _ _
  by_cases hs : s row.1 <;> by_cases ht : t row.1 <;> simp [hs, ht]

theorem mass_le_expectation_div (P : RealFiniteProbability Ω) (event : Ω → Prop) (f : Ω → ℝ)
    (threshold : ℝ) (ht : 0 < threshold) (hn : P.AlmostSure (fun ω => 0 ≤ f ω))
    (hl : P.AlmostSure (fun ω => event ω → threshold ≤ f ω)) : P.mass event ≤ P.expectation f / threshold := by
  have h := P.expectation_mono_of_almostSure (f := fun ω => threshold * (if event ω then 1 else 0))
    (g := f) (fun row hrow hw => by
      by_cases he : event row.1
      · simpa [he] using hl row hrow hw he
      · simpa [he] using hn row hrow hw)
  rw [expectation_mul] at h
  exact (le_div_iff₀ ht).mpr (by simpa only [mass, mul_comm] using h)

/-- Deterministic distribution concentrated on a single outcome. -/
def point (x : Ω) : RealFiniteProbability Ω where
  support := [(x, 1)]
  nonneg := by
    intro row hrow
    obtain rfl : row = (x, 1) := List.mem_singleton.mp hrow
    exact zero_le_one
  normalized := by simp [weightedSum]

@[simp] theorem expectation_point (x : Ω) (f : Ω → ℝ) : (point x).expectation f = f x := by
  simp [point, expectation, weightedSum]

theorem almostSure_point {x : Ω} {p : Ω → Prop} (h : p x) : (point x).AlmostSure p := by
  intro row hrow _
  obtain rfl : row = (x, 1) := List.mem_singleton.mp hrow
  exact h

private theorem weightedSum_map (g : Ω → A) (f : A → ℝ) (rows : List (Ω × ℝ)) :
    weightedSum f (rows.map fun row => (g row.1, row.2)) = weightedSum (fun x => f (g x)) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih]

/-- Push a finite real distribution forward along a deterministic map. -/
def map (P : RealFiniteProbability Ω) (g : Ω → A) : RealFiniteProbability A where
  support := P.support.map fun row => (g row.1, row.2)
  nonneg := by
    intro row hrow
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hrow
    exact P.nonneg source hs
  normalized := (weightedSum_map g (fun _ => 1) P.support).trans P.normalized

@[simp] theorem expectation_map (P : RealFiniteProbability Ω) (g : Ω → A) (f : A → ℝ) :
    (P.map g).expectation f = P.expectation (fun x => f (g x)) :=
  weightedSum_map g f P.support

theorem almostSure_map (P : RealFiniteProbability Ω) (g : Ω → A) {p : A → Prop}
    (h : P.AlmostSure (fun x => p (g x))) : (P.map g).AlmostSure p := by
  intro row hrow hw
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hrow
  exact h source hs hw

private def bindRows (g : Ω → RealFiniteProbability A) (rows : List (Ω × ℝ)) : List (A × ℝ) :=
  rows.flatMap fun row => (g row.1).support.map fun next => (next.1, row.2 * next.2)

private theorem weightedSum_append (f : Ω → ℝ) (s t : List (Ω × ℝ)) :
    weightedSum f (s ++ t) = weightedSum f s + weightedSum f t := by
  induction s with
  | nil => simp [weightedSum]
  | cons row s ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih, add_assoc]

private theorem weightedSum_zero (rows : List (Ω × ℝ)) : weightedSum (fun _ => 0) rows = 0 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih]

theorem almostSure_zero_of_nonnegative_expectation_zero (P : RealFiniteProbability Ω) (f : Ω → ℝ)
    (hn : P.AlmostSure (fun ω => 0 ≤ f ω)) (hz : P.expectation f = 0) :
    P.AlmostSure (fun ω => f ω = 0) := by
  intro row hrow hw
  apply le_antisymm _ (hn row hrow hw)
  apply le_of_not_gt
  intro hpos
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hrow
  have hbefore : before ⊆ P.support := fun _ h => hsplit.symm ▸ List.mem_append_left _ h
  have hafter : after ⊆ P.support := fun _ h => hsplit.symm ▸
    List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hsum₁ := weightedSum_mono (f := fun _ => 0) (g := f)
    (fun x hx => P.nonneg x (hbefore hx)) (fun x hx => hn x (hbefore hx))
  have hsum₂ := weightedSum_mono (f := fun _ => 0) (g := f)
    (fun x hx => P.nonneg x (hafter hx)) (fun x hx => hn x (hafter hx))
  rw [weightedSum_zero] at hsum₁ hsum₂
  have hterm : 0 < row.2 * f row.1 := mul_pos hw hpos
  rcases row with ⟨x, w⟩
  unfold expectation at hz
  rw [hsplit, weightedSum_append, weightedSum] at hz
  exact (ne_of_gt (add_pos_of_nonneg_of_pos hsum₁ (add_pos_of_pos_of_nonneg hterm hsum₂))) hz

private theorem weightedSum_scale (c : ℝ) (f : Ω → ℝ) (rows : List (Ω × ℝ)) :
    weightedSum f (rows.map fun row => (row.1, c * row.2)) = c * weightedSum f rows := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp [weightedSum, ih, mul_assoc, mul_add]

private theorem weightedSum_bind (k : Ω → RealFiniteProbability A) (f : A → ℝ)
    (rows : List (Ω × ℝ)) :
    weightedSum f (bindRows k rows) = weightedSum (fun ω => (k ω).expectation f) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    change weightedSum f (((k ω).support.map fun next => (next.1, w * next.2)) ++ bindRows k rows) = _
    rw [weightedSum_append, weightedSum_scale, ih]
    rfl

/-- Draw from a first law and then from the transition law at its outcome. -/
def bind (P : RealFiniteProbability Ω) (k : Ω → RealFiniteProbability A) : RealFiniteProbability A where
  support := bindRows k P.support
  nonneg := by
    intro row hr
    obtain ⟨source, hs, hout⟩ := List.mem_flatMap.mp hr
    obtain ⟨next, hn, rfl⟩ := List.mem_map.mp hout
    exact mul_nonneg (P.nonneg source hs) ((k source.1).nonneg next hn)
  normalized := by
    change weightedSum (fun _ => 1) (bindRows k P.support) = 1
    rw [weightedSum_bind]
    exact (show P.expectation (fun ω => (k ω).expectation (fun _ => 1)) = 1 by simp)

theorem expectation_bind (P : RealFiniteProbability Ω) (k : Ω → RealFiniteProbability A) (f : A → ℝ) :
    (P.bind k).expectation f = P.expectation (fun ω => (k ω).expectation f) :=
  weightedSum_bind k f P.support

theorem almostSure_bind (P : RealFiniteProbability Ω) (k : Ω → RealFiniteProbability A) {p : A → Prop}
    (h : P.AlmostSure (fun x => (k x).AlmostSure p)) : (P.bind k).AlmostSure p := by
  intro row hrow hw
  obtain ⟨source, hs, hout⟩ := List.mem_flatMap.mp hrow
  obtain ⟨next, hn, rfl⟩ := List.mem_map.mp hout
  exact h source hs (pos_of_mul_pos_left hw ((k source.1).nonneg next hn))
    next hn (pos_of_mul_pos_right hw (P.nonneg source hs))

/-- Successive real finite draws; the state can include the process history. -/
def evolve (initial : RealFiniteProbability Ω) (step : ℕ → Ω → RealFiniteProbability Ω) :
    ℕ → RealFiniteProbability Ω
  | 0 => initial
  | n + 1 => (evolve initial step n).bind (step n)

theorem expectation_evolve_succ (initial : RealFiniteProbability Ω) (step : ℕ → Ω → RealFiniteProbability Ω)
    (n : ℕ) (f : Ω → ℝ) : (initial.evolve step (n + 1)).expectation f =
      (initial.evolve step n).expectation (fun ω => (step n ω).expectation f) :=
  (initial.evolve step n).expectation_bind (step n) f

theorem expectation_final_le_initial (initial : RealFiniteProbability Ω)
    (step : ℕ → Ω → RealFiniteProbability Ω) (potential : ℕ → Ω → ℝ) (t : ℕ)
    (h : ∀ n < t, (initial.evolve step n).AlmostSure
      (fun ω => (step n ω).expectation (potential (n + 1)) ≤ potential n ω)) :
    (initial.evolve step t).expectation (potential t) ≤ initial.expectation (potential 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [expectation_evolve_succ]
    exact ((initial.evolve step t).expectation_mono_of_almostSure (h t (Nat.lt_succ_self t))).trans
      (ih fun n hn => h n (hn.trans (Nat.lt_succ_self t)))

end RealFiniteProbability
end
end WeakTotalColoring

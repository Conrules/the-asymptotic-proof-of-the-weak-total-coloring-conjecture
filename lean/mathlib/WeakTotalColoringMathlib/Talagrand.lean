import WeakTotalColoringMathlib.TalagrandDistance

namespace WeakTotalColoring.Talagrand

noncomputable section
open scoped Classical

universe u

open RealFiniteProbability

theorem list_maximum {A : Type u} (values : List A) (nonempty : values ≠ []) (f : A → ℝ) :
    ∃ a ∈ values, ∀ b ∈ values, f b ≤ f a := by
  induction values with
  | nil => exact (nonempty rfl).elim
  | cons a values ih =>
    by_cases empty : values = []
    · subst values
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact le_rfl
    · obtain ⟨b, hb, top⟩ := ih empty
      rcases le_total (f a) (f b) with ha | ha
      · exact ⟨b, List.mem_cons_of_mem _ hb, fun c hc =>
          (List.mem_cons.mp hc).elim (fun h => by simpa [h] using ha) (fun h => top c h)⟩
      · exact ⟨a, List.mem_cons_self, fun c hc =>
          (List.mem_cons.mp hc).elim (fun h => by simp [h]) (fun h => (top c h).trans ha)⟩

theorem support_ne_nil {A : Type u} (P : RealFiniteProbability A) : P.support ≠ [] := by
  intro empty
  have normalized := P.normalized
  rw [empty, weightedSum] at normalized
  norm_num at normalized

theorem expectation_sub {A : Type u} (P : RealFiniteProbability A) (f g : A → ℝ) :
    P.expectation (fun x => f x - g x) = P.expectation f - P.expectation g := by
  simp only [sub_eq_add_neg, P.expectation_add]
  have negative := P.expectation_mul (-1) g
  simpa using congrArg (P.expectation f + ·) negative

private theorem expectation_div {A : Type u} (P : RealFiniteProbability A) (f : A → ℝ) (d : ℝ) :
    P.expectation (fun x => f x / d) = P.expectation f / d := by
  simpa only [div_eq_mul_inv, mul_comm] using P.expectation_mul d⁻¹ f

private theorem almostSure_mixture {A : Type u} (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (first second : RealFiniteProbability A) (event : A → Prop)
    (h₁ : first.AlmostSure event) (h₂ : second.AlmostSure event) :
    (mixture p nonneg leOne first second).AlmostSure event := by
  unfold mixture
  apply almostSure_bind
  intro row _ _
  cases row.1 <;> simp [h₁, h₂]

/-- Finite-product Talagrand exponential bound, in witness form. For every
outcome the kernel supplies a law supported on the event. Its squared mean
mismatch cost satisfies the usual exponential-moment constant 4. -/
theorem exists_low_cost_kernel {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i)) (event : ((i : Fin n) → domain i) → Prop)
    (positive : 0 < (independentTrials trials).mass event) :
    ∃ near : ((i : Fin n) → domain i) → RealFiniteProbability ((i : Fin n) → domain i),
      (∀ x, (near x).AlmostSure event) ∧
      (independentTrials trials).expectation (fun x => Real.exp (squaredMismatch x (near x) / 4)) ≤
        1 / (independentTrials trials).mass event := by
  induction n with
  | zero =>
    let empty : (i : Fin 0) → domain i := fun i => Fin.elim0 i
    have belongs : event empty := by
      by_contra h
      have hMass : (independentTrials trials).mass event = 0 := by
        change (point empty).expectation (fun x => if event x then 1 else 0) = _
        simp [h]
      simp [hMass] at positive
    have massOne : (independentTrials trials).mass event = 1 := by
      change (point empty).expectation (fun x => if event x then 1 else 0) = _
      simp [belongs]
    refine ⟨fun _ => point empty, fun _ => almostSure_point belongs, ?_⟩
    rw [massOne]
    simp [squaredMismatch]
  | succ n ih =>
    let tails := independentTrials (fun i : Fin n => trials i.succ)
    let headLaw := trials 0
    let fiber := fun (a : domain 0) (x : (i : Fin n) → domain i.succ) => event (Fin.cases a x)
    let p := fun a => tails.mass (fiber a)
    have outer : (independentTrials trials).mass event = headLaw.expectation p :=
      mass_independentTrials_succ trials event
    obtain ⟨row, _, maximum⟩ := list_maximum headLaw.support (support_ne_nil headLaw) (fun row => p row.1)
    let base := row.1
    let top := p base
    have topPos : 0 < top := by
      rw [outer] at positive
      apply lt_of_lt_of_le positive
      simpa using headLaw.expectation_mono_of_almostSure
        (f := p) (g := fun _ => top) (fun a ha _ => maximum a ha)
    let kernel := fun (a : domain 0) (ha : 0 < p a) =>
      Classical.choose (ih (fun i : Fin n => trials i.succ) (fiber a) ha)
    have supports (a : domain 0) (ha : 0 < p a) (x : (i : Fin n) → domain i.succ) :
        (liftFiber a (kernel a ha x)).AlmostSure event :=
      almostSure_map _ _ ((Classical.choose_spec (ih (fun i : Fin n => trials i.succ) (fiber a) ha)).1 x)
    have cost (a : domain 0) (ha : 0 < p a) :
        tails.expectation (fun x => Real.exp (squaredMismatch x (kernel a ha x) / 4)) ≤ 1 / p a :=
      (Classical.choose_spec (ih (fun i : Fin n => trials i.succ) (fiber a) ha)).2
    let ratio := fun a => p a / top
    let central := fun a => 1 / 2 < ratio a ∧ ratio a ≤ 1
    have fiberPos (a : domain 0) (h : central a) : 0 < p a := by
      exact (div_pos_iff_of_pos_right topPos).mp (lt_trans (by norm_num) h.1)
    let mixWeight := fun a => 2 * (1 - ratio a)
    have low (a : domain 0) (h : central a) : 0 ≤ mixWeight a := by dsimp [mixWeight]; linarith [h.2]
    have high (a : domain 0) (h : central a) : mixWeight a ≤ 1 := by dsimp [mixWeight]; linarith [h.1]
    let selected := fun (a : domain 0) (x : (i : Fin n) → domain i.succ) =>
      if h : central a then
        mixture (mixWeight a) (low a h) (high a h)
          (liftFiber a (kernel a (fiberPos a h) x)) (liftFiber base (kernel base topPos x))
      else liftFiber base (kernel base topPos x)
    let near := fun (x : (i : Fin (n + 1)) → domain i) => selected (x 0) (fun i => x i.succ)
    have selectedSupport (a : domain 0) (x : (i : Fin n) → domain i.succ) :
        (selected a x).AlmostSure event := by
      by_cases h : central a
      · simp only [selected, dif_pos h]
        exact almostSure_mixture _ _ _ _ _ _ (supports a (fiberPos a h) x) (supports base topPos x)
      · simpa only [selected, dif_neg h] using supports base topPos x
    refine ⟨near, fun x => selectedSupport (x 0) _, ?_⟩
    have perHead (a : domain 0) (leTop : p a ≤ top) :
        tails.expectation (fun x => Real.exp (squaredMismatch (Fin.cases a x) (selected a x) / 4)) ≤
          (2 - ratio a) / top := by
      have ratioLe : ratio a ≤ 1 := (div_le_iff₀ topPos).mpr (by simpa using leTop)
      by_cases h : central a
      · simp only [selected, dif_pos h]
        have estimate := expectation_exp_mixedFiber_le a base tails (kernel a (fiberPos a h))
          (kernel base topPos) (mixWeight a) (low a h) (high a h) (1 / p a) (1 / top)
          (cost a (fiberPos a h)) (cost base topPos)
        apply estimate.trans
        apply (le_div_iff₀ topPos).mpr
        have rearrange : ((1 - mixWeight a) * (1 / p a) + mixWeight a * (1 / top)) * top =
            (1 - mixWeight a) / ratio a + mixWeight a := by
          have pPos := fiberPos a h
          dsimp [ratio]
          field_simp [topPos.ne', pPos.ne']
        rw [mul_assoc, rearrange]
        exact fiber_ratio_bound h.1 h.2
      · simp only [selected, dif_neg h]
        have small : ratio a ≤ 1 / 2 := le_of_not_gt fun more => h ⟨more, ratioLe⟩
        apply (expectation_exp_liftFiber_le a base tails (kernel base topPos) (1 / top)
          (cost base topPos)).trans
        have scalar : Real.exp (1 / 4 : ℝ) ≤ 2 - ratio a := by linarith [exp_quarter_le_four_thirds]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right scalar (inv_nonneg.mpr topPos.le)
    rw [expectation_independentTrials_succ]
    simp only [near, Fin.cases_zero, Fin.cases_succ]
    calc
      _ ≤ headLaw.expectation (fun a => (2 - ratio a) / top) :=
        headLaw.expectation_mono_of_almostSure fun row hrow _ => perHead row.1 (maximum row hrow)
      _ = (2 - (independentTrials trials).mass event / top) / top := by
        rw [expectation_div, expectation_sub, expectation_const]
        simp only [ratio, expectation_div, outer]
      _ ≤ _ := by
        apply (le_div_iff₀ positive).mpr
        have factor : ((2 - (independentTrials trials).mass event / top) / top) *
            (independentTrials trials).mass event =
            (2 - (independentTrials trials).mass event / top) * ((independentTrials trials).mass event / top) := by
          ring
        rw [factor]
        nlinarith [sq_nonneg (1 - (independentTrials trials).mass event / top)]

end
end WeakTotalColoring.Talagrand

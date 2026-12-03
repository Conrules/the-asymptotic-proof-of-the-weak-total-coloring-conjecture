import WeakTotalColoringMathlib.FiniteConditionalFibers
import WeakTotalColoringMathlib.FiniteProductConcentration

namespace WeakTotalColoring
namespace DyadicLayers

universe u

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

variable {A : Type u} {n : ℕ}

/-- Use a fixed value on revealed coordinates and the fresh value on all others. -/
def splice (revealed : Finset (Fin n)) (fixed fresh : Fin n → A) : Fin n → A :=
  fun i => if i ∈ revealed then fixed i else fresh i

private theorem splice_succ (revealed : Finset (Fin (n + 1))) (a b : A) (x y : Fin n → A) :
    splice revealed (Fin.cases a x) (Fin.cases b y) =
      Fin.cases (if 0 ∈ revealed then a else b)
        (splice (Finset.univ.filter (fun i : Fin n => i.succ ∈ revealed)) x y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [splice]
  · simp [splice]

/-- Two independent samples of the same product law can supply complementary coordinate sets. -/
theorem expectation_splice (draws : Fin n → FiniteProbability A) (revealed : Finset (Fin n))
    (f : (Fin n → A) → ℝ) :
    let P := (independentTrials draws).toReal
    P.expectation (fun x => P.expectation (fun y => f (splice revealed x y))) = P.expectation f := by
  induction n with
  | zero =>
    have same (x y : Fin 0 → A) : splice revealed x y = x := funext (fun i => Fin.elim0 i)
    simp [same]
  | succ n ih =>
    let last := Finset.univ.filter (fun i : Fin n => i.succ ∈ revealed)
    let Q := (independentTrials (fun i : Fin n => draws i.succ)).toReal
    let head := (draws 0).toReal
    let F (a b : A) (x : Fin n → A) := f (Fin.cases (if 0 ∈ revealed then a else b) x)
    have hTail (a b : A) :
        Q.expectation (fun x => Q.expectation (fun y => F a b (splice last x y))) = Q.expectation (F a b) :=
      ih (fun i => draws i.succ) last (F a b)
    dsimp only
    simp_rw [expectation_toReal_independentTrials_succ, splice_succ]
    change head.expectation (fun a => Q.expectation (fun x =>
      head.expectation (fun b => Q.expectation (fun y => F a b (splice last x y))))) =
      head.expectation (fun a => Q.expectation (fun x => f (Fin.cases a x)))
    have hStep (a : A) : Q.expectation (fun x =>
        head.expectation (fun b => Q.expectation (fun y => F a b (splice last x y)))) =
        head.expectation (fun b => Q.expectation (F a b)) := by
      rw [RealFiniteProbability.expectation_comm]
      simp only [hTail]
    simp only [hStep]
    by_cases h : (0 : Fin (n + 1)) ∈ revealed <;> simp [F, h]

def revealedMean (draws : Fin n → FiniteProbability A) (revealed : Finset (Fin n))
    (f : (Fin n → A) → ℝ) (x : Fin n → A) : ℝ :=
  (independentTrials draws).toReal.expectation (fun y => f (splice revealed x y))

theorem revealedMean_depends (draws : Fin n → FiniteProbability A) (revealed : Finset (Fin n))
    (f : (Fin n → A) → ℝ) {x y : Fin n → A} (h : ∀ i ∈ revealed, x i = y i) :
    revealedMean draws revealed f x = revealedMean draws revealed f y := by
  unfold revealedMean
  apply congrArg (independentTrials draws).toReal.expectation
  funext z
  apply congrArg f
  funext i
  by_cases hi : i ∈ revealed <;> simp [splice, hi, h]

private theorem splice_union (prior layer : Finset (Fin n)) (x y z : Fin n → A) :
    splice (prior ∪ layer) (splice prior x y) z = splice prior x (splice layer y z) := by
  funext i
  by_cases hp : i ∈ prior <;> by_cases hl : i ∈ layer <;> simp [splice, hp, hl]

/-- After fixing the prior variables, revealing the next layer preserves the prior mean in expectation. -/
theorem expectation_revealedMean (draws : Fin n → FiniteProbability A) (prior layer : Finset (Fin n))
    (f : (Fin n → A) → ℝ) (x : Fin n → A) :
    (independentTrials draws).toReal.expectation
      (fun y => revealedMean draws (prior ∪ layer) f (splice prior x y)) = revealedMean draws prior f x := by
  unfold revealedMean
  simp only [splice_union]
  exact expectation_splice draws layer (fun z => f (splice prior x z))

def increment (draws : Fin n → FiniteProbability A) (prior layer : Finset (Fin n))
    (f : (Fin n → A) → ℝ) (x : Fin n → A) : ℝ :=
  revealedMean draws (prior ∪ layer) f x - revealedMean draws prior f x

theorem increment_depends (draws : Fin n → FiniteProbability A) (prior layer : Finset (Fin n))
    (f : (Fin n → A) → ℝ) {x y : Fin n → A} (h : ∀ i ∈ prior ∪ layer, x i = y i) :
    increment draws prior layer f x = increment draws prior layer f y := by
  unfold increment
  rw [revealedMean_depends draws (prior ∪ layer) f h,
    revealedMean_depends draws prior f (fun i hi => h i (Finset.mem_union_left _ hi))]

private theorem layer_width_sum (layer : Finset (Fin n)) (width : ℝ) :
    (∑ j ∈ Finset.range n, (if h : j < n then if (⟨j, h⟩ : Fin n) ∈ layer then width else 0 else 0) ^ 2) =
      (layer.card : ℝ) * width ^ 2 := by
  let val : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hRange : (Finset.univ : Finset (Fin n)).map val = Finset.range n := by
    ext j
    rw [Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact i.isLt
    · intro hj
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  rw [← hRange, Finset.sum_map]
  have hTerms : (∑ i : Fin n,
      (if h : val i < n then if (⟨val i, h⟩ : Fin n) ∈ layer then width else 0 else 0) ^ 2) =
      ∑ i : Fin n, if i ∈ layer then width ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ layer <;> simp [val, i.isLt, hi]
  rw [hTerms, ← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The layer increment has its McDiarmid tail after fixing all prior values. -/
theorem conditional_increment_abs_tail (draws : ℕ → FiniteProbability A) (n : ℕ)
    (default : A) (prior layer : Finset (Fin n)) (nonempty : layer.Nonempty)
    (f : (Fin n → A) → ℝ) (width z : ℝ) (hWidth : 0 < width) (hz : 0 < z)
    (oscillation : ∀ i ∈ layer, ∀ x y : Fin n → A, (∀ j ≠ i, x j = y j) → f x ≤ f y + width)
    (fixed : Fin n → A) :
    let trials := fun i : Fin n => draws i.val
    (independentTrials trials).toReal.mass (fun y =>
        z ≤ |increment trials prior layer f (splice prior fixed y)|) ≤
      2 * Real.exp (-(2 * z ^ 2) / ((layer.card : ℝ) * width ^ 2)) := by
  let trials := fun i : Fin n => draws i.val
  let P := (independentTrials trials).toReal
  let g (y : Fin n → A) := revealedMean trials (prior ∪ layer) f (splice prior fixed y)
  let c (j : ℕ) := if h : j < n then if (⟨j, h⟩ : Fin n) ∈ layer then width else 0 else 0
  have hSum : (∑ j ∈ Finset.range n, c j ^ 2) = (layer.card : ℝ) * width ^ 2 :=
    layer_width_sum layer width
  have hV : 0 < ∑ j ∈ Finset.range n, c j ^ 2 := by
    rw [hSum]
    exact mul_pos (by exact_mod_cast nonempty.card_pos) (pow_pos hWidth _)
  have hC (j : ℕ) (hj : j < n) : 0 ≤ c j := by
    by_cases hi : (⟨j, hj⟩ : Fin n) ∈ layer <;> simp [c, hj, hi, hWidth.le]
  have hOsc (i : Fin n) (x y : Fin n → A) (agree : ∀ j ≠ i, x j = y j) : g x ≤ g y + c i.val := by
    have hG (a : Fin n → A) : g a = P.expectation (fun b => f (splice prior fixed (splice layer a b))) := by
      simp only [g, revealedMean, splice_union, P]
    by_cases hi : i ∈ layer
    · have hPoint (b : Fin n → A) : f (splice prior fixed (splice layer x b)) ≤
          f (splice prior fixed (splice layer y b)) + width := by
        apply oscillation i hi
        intro j hj
        simp [splice, agree j hj]
      have hE := P.expectation_mono_of_almostSure (f := fun b => f (splice prior fixed (splice layer x b)))
        (g := fun b => f (splice prior fixed (splice layer y b)) + width) (fun row _ _ => hPoint row.1)
      rw [RealFiniteProbability.expectation_add, RealFiniteProbability.expectation_const, ← hG, ← hG] at hE
      simpa [c, i.isLt, hi] using hE
    · have hAgree : ∀ j ∈ layer, x j = y j := fun j hj => agree j (fun hEq => hi (hEq ▸ hj))
      have hEq (b : Fin n → A) : splice layer x b = splice layer y b := by
        funext j
        by_cases hj : j ∈ layer <;> simp [splice, hj, hAgree]
      rw [hG, hG]
      simp [c, i.isLt, hi, hEq]
  have hMean : P.expectation g = revealedMean trials prior f fixed := expectation_revealedMean trials prior layer f fixed
  have hInc (y : Fin n → A) : increment trials prior layer f (splice prior fixed y) = g y - P.expectation g := by
    unfold increment
    rw [hMean, revealedMean_depends trials prior f (y := fixed)]
    intro j hj
    simp [splice, hj]
  have hTail := finite_mcdiarmid_independentTrials draws n default g c hOsc hC hV hz
  dsimp only at hTail ⊢
  change P.mass (fun y => z ≤ |increment trials prior layer f (splice prior fixed y)|) ≤ _
  have hEvent : (fun y => z ≤ |increment trials prior layer f (splice prior fixed y)|) =
      fun y => z ≤ |g y - P.expectation g| := by
    funext y
    rw [hInc y]
  rw [hEvent]
  simpa only [hSum] using hTail

/-- Averaging over the prior observations retains the same bound for the layer event.
Only the variables in the prior and the new layer are read by the increment. -/
theorem increment_abs_tail (draws : ℕ → FiniteProbability A) (n : ℕ)
    (default : A) (prior layer : Finset (Fin n)) (nonempty : layer.Nonempty)
    (f : (Fin n → A) → ℝ) (width z : ℝ) (hWidth : 0 < width) (hz : 0 < z)
    (oscillation : ∀ i ∈ layer, ∀ x y : Fin n → A, (∀ j ≠ i, x j = y j) → f x ≤ f y + width) :
    let trials := fun i : Fin n => draws i.val
    (independentTrials trials).toReal.mass (fun x => z ≤ |increment trials prior layer f x|) ≤
      2 * Real.exp (-(2 * z ^ 2) / ((layer.card : ℝ) * width ^ 2)) := by
  let trials := fun i : Fin n => draws i.val
  let P := (independentTrials trials).toReal
  let event (x : Fin n → A) := z ≤ |increment trials prior layer f x|
  let bound := 2 * Real.exp (-(2 * z ^ 2) / ((layer.card : ℝ) * width ^ 2))
  change P.mass event ≤ bound
  have hSplit : P.mass event = P.expectation (fun x => P.mass (fun y => event (splice prior x y))) := by
    unfold RealFiniteProbability.mass
    exact (expectation_splice trials prior (fun x => if event x then 1 else 0)).symm
  rw [hSplit, ← P.expectation_const bound]
  apply P.expectation_mono_of_almostSure
  intro row _ _
  exact conditional_increment_abs_tail draws n default prior layer nonempty f width z hWidth hz
    oscillation row.1

end
end DyadicLayers
end WeakTotalColoring

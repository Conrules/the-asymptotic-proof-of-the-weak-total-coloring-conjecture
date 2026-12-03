import WeakTotalColoring.MixingPotentials
import WeakTotalColoringMathlib.FiniteCoordinateMoments
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

universe u

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))

abbrev Coin := MixingPotentials.Coin G D

def coinAt (x : V) : Coin (G := G) (D := D) := KempeRound.coinIndex old partner x (old.missingColor regular x)

def moves (x : V) : Prop := partner (old.missingColor regular x) ≠ old.missingColor regular x

def bitValue (after : Fin (D + 1) → ℝ) (x : V) (b : Bool) : ℝ :=
  after (if b then partner (old.missingColor regular x) else old.missingColor regular x)

def priorValue (after : Fin (D + 1) → ℝ) (x : V) : ℝ :=
  (bitValue old regular partner after x true + bitValue old regular partner after x false) / 2

def nextValue (after : Fin (D + 1) → ℝ) (x : V) (bits : Coin (G := G) (D := D) → Bool) : ℝ :=
  bitValue old regular partner after x (bits (coinAt old regular partner x))

abbrev realLaw (G : Graph V) (D : ℕ) := (KempeRound.law G (D + 1)).toReal

theorem nextValue_eq_recolor (hInv : Function.Involutive partner) (after : Fin (D + 1) → ℝ) (x : V)
    (bits : Coin (G := G) (D := D) → Bool) :
    nextValue old regular partner after x bits = after ((KempeRound.recolor old partner hInv bits).missingColor regular x) := by
  rw [KempeRound.recolor_missingColor old partner hInv]
  rfl

private theorem fairBit_expectation (f : Bool → ℝ) :
    RandomCut.fairBit.toReal.expectation f = (f true + f false) / 2 := by
  unfold RandomCut.fairBit
  rw [expectation_toReal_bernoulli]
  push_cast
  ring

theorem nextValue_expectation (after : Fin (D + 1) → ℝ) (x : V) :
    (realLaw G D).expectation (nextValue old regular partner after x) = priorValue old regular partner after x := by
  change (independentTrials (fun _ : Coin (G := G) (D := D) => RandomCut.fairBit)).toReal.expectation
    (fun bits => bitValue old regular partner after x (bits (coinAt old regular partner x))) = _
  rw [expectation_toReal_coordinate, fairBit_expectation]
  rfl

theorem nextValue_expectation_mul_distinct (after : Fin (D + 1) → ℝ) (x y : V)
    (different : coinAt old regular partner x ≠ coinAt old regular partner y) :
    (realLaw G D).expectation (fun bits => nextValue old regular partner after x bits * nextValue old regular partner after y bits) =
      priorValue old regular partner after x * priorValue old regular partner after y := by
  change (independentTrials (fun _ : Coin (G := G) (D := D) => RandomCut.fairBit)).toReal.expectation
    (fun bits => bitValue old regular partner after x (bits (coinAt old regular partner x)) *
      bitValue old regular partner after y (bits (coinAt old regular partner y))) = _
  rw [expectation_toReal_product_two _ different, fairBit_expectation, fairBit_expectation]
  rfl

theorem nextValue_covariance_eq_of_same (after : Fin (D + 1) → ℝ) (x y : V)
    (same : coinAt old regular partner x = coinAt old regular partner y) :
    (realLaw G D).expectation (fun bits => nextValue old regular partner after x bits * nextValue old regular partner after y bits) -
      priorValue old regular partner after x * priorValue old regular partner after y =
      (bitValue old regular partner after x true - bitValue old regular partner after x false) *
        (bitValue old regular partner after y true - bitValue old regular partner after y false) / 4 := by
  let f := bitValue old regular partner after x
  let g := bitValue old regular partner after y
  change (independentTrials (fun _ : Coin (G := G) (D := D) => RandomCut.fairBit)).toReal.expectation
    (fun bits => f (bits (coinAt old regular partner x)) * g (bits (coinAt old regular partner y))) -
    (f true + f false) / 2 * ((g true + g false) / 2) = _
  rw [← same]
  have h := expectation_toReal_coordinate (A := fun _ => Bool) (fun _ => RandomCut.fairBit)
    (coinAt old regular partner x) (fun b => f b * g b)
  rw [h, fairBit_expectation]
  change (f true * g true + f false * g false) / 2 - (f true + f false) / 2 * ((g true + g false) / 2) =
    (f true - f false) * (g true - g false) / 4
  ring

def sharesActiveCoin (x y : V) : Prop :=
  coinAt old regular partner x = coinAt old regular partner y ∧
    moves old regular partner x ∧ moves old regular partner y

theorem nextValue_covariance_abs_le (after : Fin (D + 1) → ℝ) (unit : ∀ c, 0 ≤ after c ∧ after c ≤ 1)
    (x y : V) :
    |(realLaw G D).expectation (fun bits => nextValue old regular partner after x bits * nextValue old regular partner after y bits) -
      priorValue old regular partner after x * priorValue old regular partner after y| ≤
      if sharesActiveCoin old regular partner x y then 1 / 4 else 0 := by
  by_cases h : coinAt old regular partner x = coinAt old regular partner y
  · rw [nextValue_covariance_eq_of_same old regular partner after x y h]
    by_cases hx : moves old regular partner x <;> by_cases hy : moves old regular partner y
    · rw [if_pos ⟨h, hx, hy⟩]
      have diff (v : V) : |bitValue old regular partner after v true - bitValue old regular partner after v false| ≤ 1 := by
        apply abs_le.mpr
        have a := unit (old.missingColor regular v)
        have b := unit (partner (old.missingColor regular v))
        simp only [bitValue, if_true, Bool.false_eq_true, if_false]
        constructor <;> linarith only [a.1,a.2,b.1,b.2]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul (diff x) (diff y) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
    · have he := not_ne_iff.mp hy
      simp [sharesActiveCoin, bitValue, moves] at he ⊢
      simp [he]
    · have he := not_ne_iff.mp hx
      simp [sharesActiveCoin, bitValue, moves] at he ⊢
      simp [he]
    · have he := not_ne_iff.mp hx
      simp [sharesActiveCoin, bitValue, moves] at he ⊢
      simp [he]
  · rw [nextValue_expectation_mul_distinct old regular partner after x y h]
    simp [sharesActiveCoin, h]

open GraphFinsets

def sharedPairs (center : V) : Finset (V × V) :=
  ((neighbors G center).product (neighbors G center)).filter
    (fun p => p.1 ≠ p.2 ∧ sharesActiveCoin old regular partner p.1 p.2)

/-- Within one star, an active endpoint can form a shared-coin pair with
at most one other leaf. There are at most D affected ordered pairs. -/
theorem sharedPairs_card_le (hInv : Function.Involutive partner) (center : V) :
    (sharedPairs old regular partner center).card ≤ D := by
  have h : (sharedPairs old regular partner center).card ≤ (neighbors G center).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ hEq
      change a = c at hEq
      subst c
      obtain ⟨_, hne₁, same₁, ma, mb⟩ := Finset.mem_filter.mp h₁
      obtain ⟨_, hne₂, same₂, _, md⟩ := Finset.mem_filter.mp h₂
      let atCoin := MixingPotentials.endpoints old regular partner (coinAt old regular partner a)
      have ha : a ∈ atCoin.toFinset := List.mem_toFinset.mpr
        ((MixingPotentials.mem_endpoints old regular partner).mpr ⟨rfl,ma⟩)
      have hb : b ∈ atCoin.toFinset := List.mem_toFinset.mpr
        ((MixingPotentials.mem_endpoints old regular partner).mpr ⟨same₁.symm,mb⟩)
      have hd : d ∈ atCoin.toFinset := List.mem_toFinset.mpr
        ((MixingPotentials.mem_endpoints old regular partner).mpr ⟨same₂.symm,md⟩)
      have hTwo := (List.toFinset_card_le atCoin).trans
        (MixingPotentials.endpoints_length_le_two old regular partner hInv (coinAt old regular partner a))
      have hOne : (atCoin.toFinset.erase a).card ≤ 1 := by
        rw [Finset.card_erase_of_mem ha]
        omega
      have hBD : b = d := (Finset.card_le_one.mp hOne) b
        (Finset.mem_erase.mpr ⟨hne₁.symm,hb⟩) d (Finset.mem_erase.mpr ⟨hne₂.symm,hd⟩)
      simp [hBD]
  rwa [neighbors_card, regular] at h

end
end WeakTotalColoring.PaletteAveraging

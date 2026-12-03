import WeakTotalColoringMathlib.FiniteBoundedDifferences
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring
namespace FiniteProbability

universe u

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability.BoundedDifferences

variable {A : Type u}

/-- On list encodings, the finite indexed product and the chronological real product have the same law. -/
theorem expectation_toReal_independentTrials_ofFn (draws : ℕ → FiniteProbability A) (n : ℕ)
    (g : List A → ℝ) :
    (independentTrials (fun i : Fin n => draws i.1)).toReal.expectation (fun x => g (List.ofFn x)) =
      (independentLaw (fun j => (draws j).toReal) n).expectation g := by
  induction n generalizing draws g with
  | zero => simp [independentTrials]
  | succ n ih =>
    rw [expectation_toReal_independentTrials_succ, expectation_independentLaw_head_succ]
    change (draws 0).toReal.expectation (fun x =>
      (independentTrials (fun i : Fin n => draws (i.1 + 1))).toReal.expectation
        (fun tail => g (List.ofFn (Fin.cases x tail)))) = _
    apply congrArg (draws 0).toReal.expectation
    funext x
    simp only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ]
    exact ih (fun j => draws (j + 1)) (fun tail => g (x :: tail))

private def vectorOfList (default : A) (n : ℕ) (values : List A) : Fin n → A :=
  fun i => values[i.1]?.getD default

private theorem vectorOfList_ofFn (default : A) {n : ℕ} (x : Fin n → A) :
    vectorOfList default n (List.ofFn x) = x := by
  funext i
  simp [vectorOfList, i.isLt]

private theorem vectorOfList_agree (default : A) {n : ℕ} (earlier tail : List A) (a b : A)
    (i : Fin n) (hi : i.val = earlier.length) (j : Fin n) (hji : j ≠ i) :
    vectorOfList default n (earlier ++ a :: tail) j = vectorOfList default n (earlier ++ b :: tail) j := by
  by_cases hLeft : j.val < earlier.length
  · simp only [vectorOfList, List.getElem?_append_left hLeft]
  · have hne : j.val ≠ earlier.length := fun h => hji (Fin.ext (h.trans hi.symm))
    have hRight : earlier.length ≤ j.val := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val - earlier.length ≠ 0 by omega)
    simp [vectorOfList, List.getElem?_append_right hRight, hd]

private theorem expectation_independentLaw_vector (draws : ℕ → FiniteProbability A) (n : ℕ)
    (default : A) (f : (Fin n → A) → ℝ) :
    (independentLaw (fun j => (draws j).toReal) n).expectation (fun xs => f (vectorOfList default n xs)) =
      (independentTrials (fun i : Fin n => draws i.1)).toReal.expectation f := by
  rw [← expectation_toReal_independentTrials_ofFn]
  simp only [vectorOfList_ofFn]

/-- McDiarmid's exact bound for an indexed finite product with rational weights. -/
theorem finite_mcdiarmid_independentTrials (draws : ℕ → FiniteProbability A) (n : ℕ) (default : A)
    (f : (Fin n → A) → ℝ) (c : ℕ → ℝ)
    (hOsc : ∀ (i : Fin n) (x y : Fin n → A), (∀ j, j ≠ i → x j = y j) → f x ≤ f y + c i.1)
    (hc : ∀ j < n, 0 ≤ c j) (hVariance : 0 < ∑ j ∈ Finset.range n, c j ^ 2) {z : ℝ} (hz : 0 < z) :
    let P := (independentTrials (fun i : Fin n => draws i.1)).toReal
    P.mass (fun x => z ≤ |f x - P.expectation f|) ≤ 2 * Real.exp (-(2 * z ^ 2) / (∑ j ∈ Finset.range n, c j ^ 2)) := by
  let P := (independentTrials (fun i : Fin n => draws i.1)).toReal
  let fList := fun xs => f (vectorOfList default n xs)
  let law := independentLaw (fun j => (draws j).toReal) n
  have hList : HasBoundedDifferences fList c n := by
    intro earlier tail hlen x y
    let i : Fin n := ⟨earlier.length, by omega⟩
    exact hOsc i _ _ (fun j hji => vectorOfList_agree default earlier tail x y i rfl j hji)
  have hTail := finite_mcdiarmid (fun j => (draws j).toReal) fList c n hList hc hVariance hz
  have hmean : law.expectation fList = P.expectation f := expectation_independentLaw_vector draws n default f
  change law.mass (fun xs => z ≤ |fList xs - law.expectation fList|) ≤ _ at hTail
  rw [hmean] at hTail
  change P.mass (fun x => z ≤ |f x - P.expectation f|) ≤ _
  unfold RealFiniteProbability.mass at hTail ⊢
  have hevent := expectation_independentLaw_vector draws n default (fun x => if z ≤ |f x - P.expectation f| then 1 else 0)
  exact hevent ▸ hTail

end
end FiniteProbability
end WeakTotalColoring

import WeakTotalColoringMathlib.NeutralInfluence
import WeakTotalColoringMathlib.BernoulliBoundedDifferences

namespace WeakTotalColoring.NeutralSelection

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A neutral-selection statistic concentrates using its own read set
and the number of changed rows and columns per coin. -/
theorem local_statistic_tail (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (f : Bits V → ℝ) (reads : Finset V) (limit : Nat) (small : reads.card ≤ limit)
    (locality : ∀ a b, (∀ y ∈ reads, a (index V y) = b (index V y)) → f a = f b)
    (swing : ℝ) (swingPos : 0 < swing)
    (oscillation : ∀ i a b, (∀ j, j ≠ i → a j = b j) → |f a - f b| ≤ swing)
    (z : ℝ) (z0 : 0 < z) :
    let P := (law (V := V) p p0 p1).toReal
    P.mass (fun bits => z ≤ |f bits-P.expectation f|) ≤
      2*Real.exp (-(z^2)/(2*((limit:ℝ)*swing^2+1+swing*z))) := by
  let P := law (V := V) p p0 p1
  let c (i : Fin (Fintype.card V)) := if (index V).symm i ∈ reads then swing else 0
  let variance := (limit:ℝ)*swing^2+1
  have cNonneg (i : Fin (Fintype.card V)) : 0 ≤ c i := by
    dsimp [c]
    split <;> linarith
  have cMax (i : Fin (Fintype.card V)) : c i ≤ swing := by
    dsimp [c]
    split <;> linarith
  have sumVariance : (∑ i, (p : ℝ)*c i^2) ≤ variance := by
    have pOne : (p:ℝ) ≤ 1 := by exact_mod_cast p1
    have eq : (Finset.univ.filter fun i : Fin (Fintype.card V) => (index V).symm i ∈ reads) =
        reads.image (index V) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨(index V).symm i,h,(index V).apply_symm_apply i⟩
      · rintro ⟨y,hy,rfl⟩
        rwa [Equiv.symm_apply_apply]
    calc
      _ ≤ ∑ i, c i^2 := Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) pOne
      _ = (reads.card:ℝ)*swing^2 := by
        have square (i : Fin (Fintype.card V)) :
            c i^2 = if (index V).symm i ∈ reads then swing^2 else 0 := by
          unfold c
          split <;> simp_all
        simp_rw [square]
        rw [← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul,
          Finset.card_image_of_injective _ (index V).injective]
      _ ≤ _ := by
        have cast : (reads.card:ℝ) ≤ limit := by exact_mod_cast small
        dsimp only [variance]
        exact (mul_le_mul_of_nonneg_right cast (sq_nonneg _)).trans (by linarith)
  have difference (i : Fin (Fintype.card V)) (a b : Bits V) (same : ∀ j, j ≠ i → a j = b j) :
      |f a-f b| ≤ c i := by
    by_cases inside : (index V).symm i ∈ reads
    · simpa only [c, if_pos inside] using oscillation i a b same
    · have eq : f a = f b := by
        apply locality
        intro y hy
        apply same
        intro h
        have yIs : (index V).symm i = y := by rw [← h, Equiv.symm_apply_apply]
        exact inside (yIs.symm ▸ hy)
      simp [c, inside, eq]
  have upper := finite_bernoulli_bernstein (fun _ : Fin (Fintype.card V) => p) c
    (fun _ => p0) (fun _ => p1) f (fun i a b same => by linarith only [(abs_le.mp (difference i a b same)).2])
    swing variance z swingPos cMax (by dsimp [variance]; positivity) sumVariance z0
  have lower := finite_bernoulli_bernstein (fun _ : Fin (Fintype.card V) => p) c
    (fun _ => p0) (fun _ => p1) (fun a => -f a)
    (fun i a b same => by linarith only [(abs_le.mp (difference i a b same)).1])
    swing variance z swingPos cMax (by dsimp [variance]; positivity) sumVariance z0
  let mu := P.toReal.expectation f
  let hi (a : Bits V) : Bool := decide (z ≤ f a-mu)
  let lo (a : Bits V) : Bool := decide (z ≤ -(f a-mu))
  have upperBound : (P.mass hi:ℝ) ≤ Real.exp (-(z^2)/(2*(variance+swing*z))) := by
    rw [← FiniteProbability.mass_toReal]
    have eq : (fun a => hi a = true) = (fun a => z ≤ f a-P.toReal.expectation f) := by
      funext a
      simp only [hi,mu,decide_eq_true_eq]
    rw [eq]
    exact upper
  have lowerBound : (P.mass lo:ℝ) ≤ Real.exp (-(z^2)/(2*(variance+swing*z))) := by
    rw [← FiniteProbability.mass_toReal]
    have negMean : P.toReal.expectation (fun x => -f x) = -mu := by
      simpa only [neg_one_mul] using P.toReal.expectation_mul (-1) f
    have eq : (fun a => lo a = true) = (fun a => z ≤ -f a-P.toReal.expectation (fun x => -f x)) := by
      funext a
      rw [negMean]
      simp only [lo, decide_eq_true_eq, neg_sub, sub_neg_eq_add]
      congr 1
      ring
    rw [eq]
    exact (show P.toReal.mass _ ≤ _ from lower)
  have union : (fun a => z ≤ |f a-mu|) = (fun a => (hi a || lo a) = true) := by
    funext a
    simp [hi,lo,le_abs]
  change P.toReal.mass (fun a => z ≤ |f a-mu|) ≤ _
  rw [union, FiniteProbability.mass_toReal]
  have bound : (P.mass (fun a => hi a || lo a) : ℝ) ≤ (P.mass hi:ℝ)+(P.mass lo:ℝ) := by
    exact_mod_cast P.mass_or_le hi lo
  have combined := bound.trans (add_le_add upperBound lowerBound)
  simpa only [variance, ← two_mul] using combined

end
end WeakTotalColoring.NeutralSelection

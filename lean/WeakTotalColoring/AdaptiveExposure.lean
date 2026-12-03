import WeakTotalColoring.Conditioning
import WeakTotalColoring.Concentration

namespace WeakTotalColoring
namespace FiniteProbability

universe u

variable {n : Nat} {domain : Fin n → Type u}

/-- Replacing the distribution of one coordinate moves the expectation by at most its oscillation. -/
theorem expectation_le_of_coordinate_oscillation
    (P Q : (j : Fin n) → FiniteProbability (domain j)) (i : Fin n)
    (hSame : ∀ j ≠ i, ∀ g : domain j → Rat, (P j).expectation g = (Q j).expectation g)
    (f : ((j : Fin n) → domain j) → Rat) (K : Rat)
    (hOsc : ∀ a b, (∀ j ≠ i, a j = b j) → f a ≤ f b + K) :
    (independentTrials P).expectation f ≤ (independentTrials Q).expectation f + K := by
  let pairs (j : Fin n) : FiniteProbability (domain j × domain j) :=
    if j = i then (P j).product (Q j) else (P j).map (fun a => (a, a))
  let coupled := independentTrials pairs
  let first := fun (ω : (j : Fin n) → domain j × domain j) (j : Fin n) => (ω j).1
  let second := fun (ω : (j : Fin n) → domain j × domain j) (j : Fin n) => (ω j).2
  have hFirst : coupled.expectation (fun ω => f (first ω)) = (independentTrials P).expectation f := by
    change coupled.expectation (fun ω => f (fun j => Prod.fst (ω j))) = _
    dsimp only [coupled]
    rw [expectation_independentTrials_map]
    apply expectation_independentTrials_congr
    intro j g
    by_cases hji : j = i <;> simp [pairs, hji, expectation_product]
  have hSecond : coupled.expectation (fun ω => f (second ω)) = (independentTrials Q).expectation f := by
    change coupled.expectation (fun ω => f (fun j => Prod.snd (ω j))) = _
    dsimp only [coupled]
    rw [expectation_independentTrials_map]
    apply expectation_independentTrials_congr
    intro j g
    by_cases hji : j = i
    · simp [pairs, hji, expectation_product]
    · simpa [pairs, hji] using hSame j hji g
  have hAgree : coupled.AlmostSure (fun ω => ∀ j ≠ i, first ω j = second ω j) := by
    change (independentTrials pairs).AlmostSure (fun ω => ∀ j, j ≠ i → (ω j).1 = (ω j).2)
    apply almostSure_independentTrials pairs (fun j a => j ≠ i → a.1 = a.2)
    intro j
    by_cases hji : j = i
    · exact fun _ _ _ h => (h hji).elim
    · simp only [pairs, if_neg hji]
      exact almostSure_map _ _ _ (fun _ _ _ _ => rfl)
  have hmono := coupled.expectation_mono_of_almostSure (f := fun ω => f (first ω))
    (g := fun ω => f (second ω) + K) (hAgree.mono fun ω h => hOsc (first ω) (second ω) h)
  rw [expectation_add, expectation_const, hFirst, hSecond] at hmono
  exact hmono

/-- Two possible restrictions on one coordinate of a fixed transcript change its conditional
mean by at most the oscillation on that coordinate. -/
theorem conditional_means_of_restrictions
    (trials : (j : Fin n) → FiniteProbability (domain j)) (prior : List (CoordinateAnswer domain))
    (i : Fin n) (first second : domain i → Bool) (f : ((j : Fin n) → domain j) → Rat) (K : Rat)
    (hOsc : ∀ a b, (∀ j ≠ i, a j = b j) → f a ≤ f b + K)
    (hFirst : 0 < (independentTrials trials).mass (transcriptEvent (⟨i, first⟩ :: prior)))
    (hSecond : 0 < (independentTrials trials).mass (transcriptEvent (⟨i, second⟩ :: prior))) :
    let firstMean := ((independentTrials trials).condition (transcriptEvent (⟨i, first⟩ :: prior)) hFirst).expectation f
    let secondMean := ((independentTrials trials).condition (transcriptEvent (⟨i, second⟩ :: prior)) hSecond).expectation f
    firstMean ≤ secondMean + K ∧ secondMean ≤ firstMean + K := by
  dsimp only
  rw [expectation_condition_transcript, expectation_condition_transcript]
  let firstAnswers : List (CoordinateAnswer domain) := ⟨i, first⟩ :: prior
  let secondAnswers : List (CoordinateAnswer domain) := ⟨i, second⟩ :: prior
  let firstLaw (j : Fin n) := (trials j).condition (transcriptCoordinate firstAnswers j)
    (transcript_coordinate_pos trials firstAnswers hFirst j)
  let secondLaw (j : Fin n) := (trials j).condition (transcriptCoordinate secondAnswers j)
    (transcript_coordinate_pos trials secondAnswers hSecond j)
  have hSame (j : Fin n) (hji : j ≠ i) (g : domain j → Rat) :
      (firstLaw j).expectation g = (secondLaw j).expectation g := by
    have htest : transcriptCoordinate firstAnswers j = transcriptCoordinate secondAnswers j := by
      funext x
      simp [transcriptCoordinate, firstAnswers, secondAnswers, hji]
    dsimp only [firstLaw, secondLaw]
    rw [expectation_condition, expectation_condition, htest]
  exact ⟨expectation_le_of_coordinate_oscillation firstLaw secondLaw i hSame f K hOsc,
    expectation_le_of_coordinate_oscillation secondLaw firstLaw i (fun j h g => (hSame j h g).symm) f K hOsc⟩

/-- Given a fixed transcript, a binary query changes conditional means by at most the queried oscillation. -/
theorem conditional_means_of_query
    (trials : (j : Fin n) → FiniteProbability (domain j)) (prior : List (CoordinateAnswer domain))
    (i : Fin n) (test : domain i → Bool) (f : ((j : Fin n) → domain j) → Rat) (K : Rat)
    (hOsc : ∀ a b, (∀ j ≠ i, a j = b j) → f a ≤ f b + K)
    (hHit : 0 < (independentTrials trials).mass (transcriptEvent (⟨i, test⟩ :: prior)))
    (hMiss : 0 < (independentTrials trials).mass (transcriptEvent (⟨i, fun x => !test x⟩ :: prior))) :
    let hit := ((independentTrials trials).condition (transcriptEvent (⟨i, test⟩ :: prior)) hHit).expectation f
    let miss := ((independentTrials trials).condition (transcriptEvent (⟨i, fun x => !test x⟩ :: prior)) hMiss).expectation f
    hit ≤ miss + K ∧ miss ≤ hit + K :=
  conditional_means_of_restrictions trials prior i test (fun x => !test x) f K hOsc hHit hMiss

/-- The variance of the conditional mean after a binary query with hit probability `p`. -/
theorem bernoulli_centered_variance (p : Rat) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hit miss : Rat) :
    let P := bernoulli p hp₀ hp₁
    let f := fun b : Bool => if b then hit else miss
    P.expectation (fun b => (f b - P.expectation f) * (f b - P.expectation f)) =
      p * (1 - p) * ((hit - miss) * (hit - miss)) := by
  dsimp only
  rw [expectation_centered_square, expectation_bernoulli, expectation_bernoulli]
  simp only [Bool.false_eq_true, ↓reduceIte]
  grind

private theorem square_sub_le_of_span (a b K : Rat) (hspan : a ≤ b + K ∧ b ≤ a + K) :
    (a - b) * (a - b) ≤ K * K := by
  have hUpper : 0 ≤ K - (a - b) := by grind
  have hLower : 0 ≤ K + (a - b) := by grind
  have hprod := Rat.mul_nonneg hUpper hLower
  grind

/-- A binary reveal contributes conditional variance at most `p * K²`. -/
theorem bernoulli_centered_variance_le_hit_probability (p : Rat) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hit miss K : Rat) (hK : 0 ≤ K) (hspan : hit ≤ miss + K ∧ miss ≤ hit + K) :
    let P := bernoulli p hp₀ hp₁
    let f := fun b : Bool => if b then hit else miss
    P.expectation (fun b => (f b - P.expectation f) * (f b - P.expectation f)) ≤ p * (K * K) := by
  dsimp only
  rw [bernoulli_centered_variance]
  have hp : 0 ≤ p * (1 - p) := Rat.mul_nonneg hp₀ ((Rat.le_iff_sub_nonneg _ _).mp hp₁)
  have hsq := square_sub_le_of_span hit miss K hspan
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsq hp)
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.mul_nonneg hK hK)
  have hsquare := Rat.mul_nonneg hp₀ hp₀
  grind

/-- With two positive-probability answers, a query's conditional mean is centered at the prior mean
and contributes conditional variance at most its hit probability times `K²`. -/
theorem adaptive_binary_query_variance_le
    (trials : (j : Fin n) → FiniteProbability (domain j)) (prior : List (CoordinateAnswer domain))
    (i : Fin n) (test : domain i → Bool) (f : ((j : Fin n) → domain j) → Rat) (K : Rat)
    (hK : 0 ≤ K) (hOsc : ∀ a b, (∀ j ≠ i, a j = b j) → f a ≤ f b + K)
    (hPrior : 0 < (independentTrials trials).mass (transcriptEvent prior))
    (hHit : 0 < (independentTrials trials).mass (transcriptEvent (⟨i, test⟩ :: prior)))
    (hMiss : 0 < (independentTrials trials).mass (transcriptEvent (⟨i, fun x => !test x⟩ :: prior))) :
    let P := independentTrials trials
    let query := fun outcome : (j : Fin n) → domain j => test (outcome i)
    let base := P.condition (transcriptEvent prior) hPrior
    let p := base.mass query
    let B := bernoulli p (base.mass_nonneg query) (base.mass_le_one query)
    let hit := (P.condition (transcriptEvent (⟨i, test⟩ :: prior)) hHit).expectation f
    let miss := (P.condition (transcriptEvent (⟨i, fun x => !test x⟩ :: prior)) hMiss).expectation f
    let after := fun answer : Bool => if answer then hit else miss
    B.expectation after = base.expectation f ∧
      B.expectation (fun answer => (after answer - base.expectation f) * (after answer - base.expectation f)) ≤
        p * (K * K) := by
  let P := independentTrials trials
  let query := fun outcome : (j : Fin n) → domain j => test (outcome i)
  let base := P.condition (transcriptEvent prior) hPrior
  let p := base.mass query
  let B := bernoulli p (base.mass_nonneg query) (base.mass_le_one query)
  let hit := (P.condition (transcriptEvent (⟨i, test⟩ :: prior)) hHit).expectation f
  let miss := (P.condition (transcriptEvent (⟨i, fun x => !test x⟩ :: prior)) hMiss).expectation f
  let after := fun answer : Bool => if answer then hit else miss
  change B.expectation after = base.expectation f ∧
    B.expectation (fun answer => (after answer - base.expectation f) * (after answer - base.expectation f)) ≤
      p * (K * K)
  have hMean : B.expectation after = base.expectation f := by
    dsimp only [B, after]
    rw [expectation_bernoulli]
    exact (expectation_condition_split P (transcriptEvent prior) query hPrior hHit hMiss f).symm
  refine ⟨hMean, ?_⟩
  rw [← hMean]
  exact bernoulli_centered_variance_le_hit_probability p (base.mass_nonneg query) (base.mass_le_one query)
    hit miss K hK (conditional_means_of_query trials prior i test f K hOsc hHit hMiss)

/-- A fully revealed quantity whose conditional means have span `K` contributes at most `K²`. -/
theorem variance_le_of_almostSure_oscillation {A : Type u} (P : FiniteProbability A) (X : A → Rat)
    (K : Rat) (hSpan : P.AlmostSure (fun a => P.AlmostSure (fun b => X a ≤ X b + K))) :
    P.expectation (fun a => (X a - P.expectation X) * (X a - P.expectation X)) ≤ K * K := by
  have hpoint : P.AlmostSure (fun a => (X a - P.expectation X) * (X a - P.expectation X) ≤ K * K) := by
    intro row hm hp
    have hAbove := P.expectation_mono_of_almostSure (f := fun _ => X row.1) (g := fun b => X b + K)
      (hSpan row hm hp)
    have hBelow := P.expectation_mono_of_almostSure (f := X) (g := fun _ => X row.1 + K)
      (fun other hother hpother => hSpan other hother hpother row hm hp)
    rw [expectation_const, expectation_add, expectation_const] at hAbove
    rw [expectation_const] at hBelow
    exact square_sub_le_of_span _ _ _ ⟨hAbove, hBelow⟩
  simpa only [expectation_const] using P.expectation_mono_of_almostSure (g := fun _ => K * K) hpoint

end FiniteProbability
end WeakTotalColoring

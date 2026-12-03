import WeakTotalColoringMathlib.OptionRoundCoordinates
import WeakTotalColoringMathlib.OptionStatisticSensitivity
import WeakTotalColoringMathlib.OptionExposureCaps
import WeakTotalColoringMathlib.FiniteLipschitzExtension

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

private def coordinateDifferences (a b : A.RoundCoordinates) : Finset (Fin ((A.coinCount+n)+(A.coinCount+n))) :=
  Finset.univ.filter (fun i => a i ≠ b i)

private theorem distance_eq_cast_card (a b : A.RoundCoordinates) :
    hammingDistance a b = (A.coordinateDifferences a b).card := by
  unfold hammingDistance coordinateDifferences
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = b i <;> simp [h]

theorem distance_comm (a b : A.RoundCoordinates) : hammingDistance a b = hammingDistance b a := by
  have eq : A.coordinateDifferences a b = A.coordinateDifferences b a := by
    ext i
    simp [coordinateDifferences, ne_comm]
  rw [A.distance_eq_cast_card, A.distance_eq_cast_card, eq]

theorem changes_le_distance {I : Type*} {X : I → Type*}
    (a b : A.RoundCoordinates)
    (S : Finset I)
    (read : (ω : A.RoundCoordinates) → (i : I) → X i)
    (changed : ∀ i ∈ S, read a i ≠ read b i)
    (iota : I → Fin ((A.coinCount+n)+(A.coinCount+n))) (injective : Function.Injective iota)
    (determines : ∀ i, a (iota i) = b (iota i) → read a i = read b i) :
    (S.card : ℚ) ≤ hammingDistance a b := by
  let embed : I ↪ Fin ((A.coinCount+n)+(A.coinCount+n)) := ⟨iota,injective⟩
  have sub : S.map embed ⊆ A.coordinateDifferences a b := by
    intro j h
    obtain ⟨i,mem,rfl⟩ := Finset.mem_map.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro eq
    exact changed i mem (determines i eq)
  have card := Finset.card_le_card sub
  rw [Finset.card_map] at card
  rw [A.distance_eq_cast_card]
  exact_mod_cast card

variable (J : Graph (Fin n)) (test : NarrowingTest n q)

theorem statistic_range (ω : A.NarrowingDraw) {β : ℚ}
    (β0 : 0 ≤ β) (weights : ∀ e ∈ A.testedOptions J test, 0 ≤ A.testWeight test e ∧ A.testWeight test e ≤ β) :
    0 ≤ A.statistic J ω test ∧ A.statistic J ω test ≤ β*((A.testedOptions J test).card : ℚ) := by
  unfold statistic
  constructor
  · exact Finset.sum_nonneg fun e mem => by split; exact (weights e mem).1; exact le_rfl
  · calc
      _ ≤ ∑ _e ∈ A.testedOptions J test, β := by
        apply Finset.sum_le_sum
        intro e h
        split; exact (weights e h).2; exact β0
      _ = _ := by simp [mul_comm]

private theorem statistic_directional_lipschitz (a b : A.RoundCoordinates) {cap : Nat} {β : ℚ} (β0 : 0 ≤ β)
    (weights : ∀ e ∈ A.testedOptions J test, 0 ≤ A.testWeight test e ∧ A.testWeight test e ≤ β)
    (good : A.NarrowingGood J test cap (A.decodedOffers a)) :
    A.statistic J (A.readNarrowingDraw a) test - A.statistic J (A.readNarrowingDraw b) test ≤
      β * (4*(cap : ℚ)+8) * hammingDistance a b := by
  let x := A.readNarrowingDraw a
  let y := A.readNarrowingDraw b
  let D := hammingDistance a b
  let R := (A.changedSources x.proposals.1 y.proposals.1).card
  let C := (A.changedCoins x.proposals.2 y.proposals.2).card
  let H := (A.changedHeadCoins x y).card
  let P := (A.changedCoins x.colorCoins y.colorCoins).card
  let F := (A.changedTermFlags J test x y).card
  let T := (A.changedAcceptances J (A.testedAcceptances J test) x.proposals y.proposals).card
  have rLe : (R : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedSources x.proposals.1 y.proposals.1)
      (fun ω i => (A.readNarrowingDraw ω).proposals.1 i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.proposalSite A.proposalSite_inj (fun i e => by rw [A.read_proposal, A.read_proposal, e])
  have cLe : (C : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedCoins x.proposals.2 y.proposals.2)
      (fun ω i => (A.readNarrowingDraw ω).proposals.2 i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.acceptSite A.acceptSite_inj (fun i e => by rw [A.read_acceptance, A.read_acceptance, e])
  have hLe : (H : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedHeadCoins x y)
      (fun ω i => (A.readNarrowingDraw ω).headCoins i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.headSite A.headSite_inj (fun i e => by rw [A.read_head, A.read_head, e])
  have pLe : (P : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedCoins x.colorCoins y.colorCoins)
      (fun ω i => (A.readNarrowingDraw ω).colorCoins i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.colorSite A.colorSite_inj (fun i e => by rw [A.read_color, A.read_color, e])
  have acceptNat : T ≤ 2*(cap+1)*R + C :=
    A.changedAcceptances_card_le J (A.testedAcceptances J test) x.proposals y.proposals cap
      (A.all_reverse_competitors_capped J test good)
  have flagNat : F ≤ 2*T+H+P := A.changedTermFlags_card_le J test x y
  have acc : (T : ℚ) ≤ 2*((cap : ℚ)+1)*R + C := by exact_mod_cast acceptNat
  have fl : (F : ℚ) ≤ 2*(T : ℚ)+H+P := by exact_mod_cast flagNat
  have accUpper : (T : ℚ) ≤ 2*((cap : ℚ)+1)*D + D := by
    exact acc.trans (add_le_add (mul_le_mul_of_nonneg_left rLe (by positivity)) cLe)
  have flags : (F : ℚ) ≤ (4*(cap : ℚ)+8)*D := by
    calc
      _ ≤ 2*(T : ℚ)+H+P := fl
      _ ≤ 2*(2*((cap : ℚ)+1)*D + D)+D+D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left accUpper (by norm_num)) hLe) pLe
      _ = _ := by ring
  calc
    _ ≤ β * F := A.statistic_difference_le J test x y β0 weights
    _ ≤ β * ((4*(cap : ℚ)+8)*D) := mul_le_mul_of_nonneg_left flags β0
    _ = _ := by ring

/-- The capped narrowing statistic has a two-outcome Hamming bound
in all four independent blocks of coordinates. -/
theorem narrowingStatistic_lipschitz_on_good (a b : A.RoundCoordinates) {cap : Nat} {β : ℚ} (β0 : 0 ≤ β)
    (weights : ∀ e ∈ A.testedOptions J test, 0 ≤ A.testWeight test e ∧ A.testWeight test e ≤ β)
    (goodA : A.NarrowingGood J test cap (A.decodedOffers a))
    (goodB : A.NarrowingGood J test cap (A.decodedOffers b)) :
    |A.statistic J (A.readNarrowingDraw a) test - A.statistic J (A.readNarrowingDraw b) test| ≤
      β * (4*(cap : ℚ)+8) * hammingDistance a b := by
  have forward := A.statistic_directional_lipschitz J test a b β0 weights goodA
  have backward := A.statistic_directional_lipschitz J test b a β0 weights goodB
  rw [A.distance_comm b a] at backward
  exact abs_le.mpr ⟨by linarith only [backward], forward⟩

end

end WeakTotalColoring.OptionTable


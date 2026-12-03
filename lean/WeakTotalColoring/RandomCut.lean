import WeakTotalColoring.Options

namespace WeakTotalColoring
namespace RandomCut

open FiniteProbability

private theorem half_nonneg : (0 : Rat) ≤ 1 / 2 := by
  apply Rat.not_lt.mp
  intro negative
  have impossible := (Rat.div_lt_iff (show (0 : Rat) < 2 by decide)).mp negative
  rw [Rat.zero_mul] at impossible
  exact (by decide : ¬ (1 : Rat) < 0) impossible

private theorem half_le_one : (1 : Rat) / 2 ≤ 1 := by
  apply Rat.not_lt.mp
  intro tooLarge
  have impossible := (Rat.lt_div_iff (show (0 : Rat) < 2 by decide)).mp tooLarge
  rw [Rat.one_mul] at impossible
  exact (by decide : ¬ (2 : Rat) < 1) impossible

def fairBit : FiniteProbability Bool := bernoulli (1 / 2) half_nonneg half_le_one

private theorem fair_true : fairBit.mass id = 1 / 2 := mass_bernoulli_true _ _ _

private theorem fair_false : fairBit.mass (fun b => !b) = 1 / 2 := by
  have complement := fairBit.mass_not id
  change fairBit.mass (fun b => !b) = 1 - fairBit.mass id at complement
  rw [fair_true] at complement
  exact complement.trans (by grind [Rat.div_def])

def law (n : Nat) : FiniteProbability (Fin n → Bool) :=
  independentTrials (fun _ : Fin n => fairBit)

/-- The old edge between any two distinct vertices crosses a random cut with probability 1/2. -/
theorem opposite_mass {n : Nat} {i j : Fin n} (different : i ≠ j) :
    (law n).mass (fun ω => ω i != ω j) = 1 / 2 := by
  have partition := (law n).mass_partition (fun ω => ω i != ω j) (fun ω => ω i)
  have left : (fun ω : Fin n → Bool => !ω i && (ω i != ω j)) = (fun ω => !ω i && ω j) := by
    funext ω
    cases ω i <;> cases ω j <;> rfl
  have right : (fun ω : Fin n → Bool => ω i && (ω i != ω j)) = (fun ω => ω i && !ω j) := by
    funext ω
    cases ω i <;> cases ω j <;> rfl
  rw [left, right] at partition
  have unmarked : (law n).mass (fun ω => !ω i && ω j) = (1 / 2) * (1 / 2) := by
    change (independentTrials (fun _ : Fin n => fairBit)).mass (fun ω => (!ω i) && id (ω j)) = _
    rw [mass_two_coordinates (domain := fun _ => Bool) (fun _ => fairBit) different (fun b => !b) id,
      fair_false, fair_true]
  have marked : (law n).mass (fun ω => ω i && !ω j) = (1 / 2) * (1 / 2) := by
    change (independentTrials (fun _ : Fin n => fairBit)).mass (fun ω => id (ω i) && (!ω j)) = _
    rw [mass_two_coordinates (domain := fun _ => Bool) (fun _ => fairBit) different id (fun b => !b),
      fair_true, fair_false]
  rw [unmarked, marked] at partition
  exact partition.symm.trans (by grind [Rat.div_def])

/-- The first moment of the number of opposite bits in any tested neighbor set. -/
theorem expected_crossing_count {n : Nat} (i : Fin n) (sites : List (Fin n))
    (away : ∀ j ∈ sites, i ≠ j) :
    (law n).expectation (fun ω => ((sites.filter fun j => ω i != ω j).length : Rat)) =
      (sites.length : Rat) / 2 := by
  induction sites with
  | nil => simp [FiniteProbability.expectation_const, Rat.div_def]
  | cons j sites ih =>
    have different := away j List.mem_cons_self
    have rest := ih (fun k hk => away k (List.mem_cons_of_mem _ hk))
    have expand :
        (fun ω : Fin n → Bool => (((j :: sites).filter fun k => ω i != ω k).length : Rat)) =
          (fun ω => (if ω i != ω j then 1 else 0) + ((sites.filter fun k => ω i != ω k).length : Rat)) := by
      funext ω
      cases h : (ω i != ω j) <;> simp [h, Rat.natCast_add, Rat.add_comm, Rat.zero_add]
    rw [expand, FiniteProbability.expectation_add, FiniteProbability.expectation_indicator,
      opposite_mass different, rest]
    simp only [List.length_cons, Rat.natCast_add]
    grind [Rat.div_def]

end RandomCut
end WeakTotalColoring

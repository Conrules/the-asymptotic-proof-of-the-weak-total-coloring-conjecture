import WeakTotalColoring.Mixing
import WeakTotalColoring.ModularPairing
import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring
namespace ModularPairing

open FiniteProbability

universe u v

private def total {A : Type u} (items : List A) (f : A → Rat) : Rat := (items.map f).sum

@[simp] private theorem total_nil {A : Type u} (f : A → Rat) : total [] f = 0 := rfl

@[simp] private theorem total_cons {A : Type u} (a : A) (items : List A) (f : A → Rat) :
    total (a :: items) f = f a + total items f := rfl

private theorem total_add {A : Type u} (items : List A) (f g : A → Rat) :
    total items (fun a => f a + g a) = total items f + total items g := by
  induction items with
  | nil => simp [Rat.add_zero]
  | cons a items ih => simp only [total_cons, ih]; grind

private theorem total_scale {A : Type u} (items : List A) (f : A → Rat) (c : Rat) :
    total items (fun a => f a * c) = total items f * c := by
  induction items with
  | nil => simp
  | cons a items ih => simp [ih, Rat.add_mul]

private theorem total_div {A : Type u} (items : List A) (f : A → Rat) (c : Rat) :
    total items (fun a => f a / c) = total items f / c := by
  simp only [Rat.div_def, total_scale]

private theorem total_zero {A : Type u} (items : List A) : total items (fun _ => 0) = 0 := by
  induction items with
  | nil => rfl
  | cons a items ih => simp [ih, Rat.add_zero]

private theorem total_swap {A : Type u} {B : Type v} (as : List A) (bs : List B) (f : A → B → Rat) :
    total as (fun a => total bs (f a)) = total bs (fun b => total as (fun a => f a b)) := by
  induction as with
  | nil => simp [total_zero]
  | cons a tail ih =>
    simp only [total_cons]
    rw [total_add, ih]

private theorem total_map {A : Type u} {B : Type v} (items : List A) (g : A → B) (f : B → Rat) :
    total (items.map g) f = total items (fun a => f (g a)) := by
  simp [total, List.map_map, Function.comp_def]

private theorem uniform_expectation (q : Nat) (positive : 0 < q) (f : Fin q → Rat) :
    (uniformFin q positive).expectation f = total (List.finRange q) f * (q : Rat)⁻¹ := by
  change weightedSum f ((List.finRange q).map (fun a => (a, (q : Rat)⁻¹))) = _
  induction (List.finRange q) with
  | nil => simp [weightedSum]
  | cons a tail ih => simp [weightedSum, ih, Rat.mul_comm]; grind

private def diff (a b : Rat) : Rat := (a - b) * (a - b)

@[simp] private theorem diff_self (a : Rat) : diff a a = 0 := by unfold diff; grind

private theorem diff_symm (a b : Rat) : diff a b = diff b a := by unfold diff; grind

private theorem ordered_pairEnergy (xs : List Rat) :
    total xs (fun a => total xs (diff a)) = 2 * Mixing.pairEnergy xs := by
  induction xs with
  | nil => simp [Mixing.pairEnergy]
  | cons a xs ih =>
    simp only [total_cons, diff_self, Rat.zero_add, Mixing.pairEnergy]
    rw [total_add, ih]
    have symmetry : total xs (fun b => diff b a) = total xs (diff a) := by
      apply congrArg (total xs)
      funext b
      exact diff_symm b a
    rw [symmetry]
    change total xs (diff a) + (total xs (diff a) + 2 * Mixing.pairEnergy xs) =
      2 * (total xs (diff a) + Mixing.pairEnergy xs)
    grind

def vectorSum {q : Nat} (z : Fin q → Rat) : Rat := total (List.finRange q) z

def vectorEnergy {q : Nat} (z : Fin q → Rat) : Rat := vectorSum (fun a => z a * z a)

def average {q : Nat} (shift : Fin q) (z : Fin q → Rat) (color : Fin q) : Rat :=
  (z color + z (partner shift color)) / 2

private theorem relabel_total {q : Nat} (perm : Fin q → Fin q) (f : Fin q → Rat)
    (same : ((List.finRange q).map perm).Perm (List.finRange q)) :
    vectorSum (fun a => f (perm a)) = vectorSum f := by
  unfold vectorSum
  rw [← total_map]
  exact Mixing.sum_eq_of_perm (same.map f)

private theorem total_partner {q : Nat} (shift : Fin q) (f : Fin q → Rat) :
    vectorSum (fun a => f (partner shift a)) = vectorSum f :=
  relabel_total _ _ (map_partner_fixed_shift_perm shift)

theorem average_preserves_sum {q : Nat} (shift : Fin q) (z : Fin q → Rat) :
    vectorSum (average shift z) = vectorSum z := by
  change total _ (fun color => (z color + z (partner shift color)) / 2) = vectorSum z
  rw [total_div, total_add]
  change (vectorSum z + vectorSum (fun color => z (partner shift color))) / 2 = vectorSum z
  rw [total_partner]
  grind [Rat.div_def]

private def differences {q : Nat} (shift : Fin q) (z : Fin q → Rat) : Rat :=
  vectorSum (fun color => diff (z color) (z (partner shift color)))

theorem average_energy_identity {q : Nat} (shift : Fin q) (z : Fin q → Rat) :
    vectorEnergy (average shift z) + differences shift z / 4 = vectorEnergy z := by
  have position : ∀ color : Fin q, (average shift z color) * (average shift z color) +
      diff (z color) (z (partner shift color)) / 4 =
      (z color * z color + z (partner shift color) * z (partner shift color)) / 2 := by
    intro color
    unfold average diff
    grind [Rat.div_def]
  have summed := congrArg (total (List.finRange q)) (funext position)
  rw [total_add, total_div, total_div, total_add] at summed
  change vectorEnergy (average shift z) + differences shift z / 4 =
    (vectorEnergy z + vectorSum (fun color => z (partner shift color) * z (partner shift color))) / 2 at summed
  rw [total_partner (f := fun a => z a * z a)] at summed
  change vectorEnergy (average shift z) + differences shift z / 4 =
    (vectorEnergy z + vectorEnergy z) / 2 at summed
  exact summed.trans (by grind [Rat.div_def])

private theorem expected_differences {q : Nat} (positive : 0 < q) (z : Fin q → Rat)
    (zeroSum : vectorSum z = 0) :
    (uniformFin q positive).expectation (fun shift => differences shift z) = 2 * vectorEnergy z := by
  let colors := List.finRange q
  let entries := colors.map z
  have across : total colors (fun shift => differences shift z) =
      total colors (fun color => vectorSum (fun second => diff (z color) (z second))) := by
    unfold differences vectorSum
    rw [total_swap colors colors (fun shift color => diff (z color) (z (partner shift color)))]
    apply congrArg (total colors)
    funext color
    exact relabel_total (fun shift => partner shift color) (fun second => diff (z color) (z second))
      (map_partner_fixed_color_perm color)
  have toEntries : total colors (fun color => vectorSum (fun second => diff (z color) (z second))) =
      total entries (fun a => total entries (diff a)) := by
    unfold entries vectorSum
    rw [total_map]
    apply congrArg (total colors)
    funext color
    rw [total_map]
  have zeros : entries.sum = 0 := zeroSum
  have correctEnergy : Mixing.energy entries = vectorEnergy z := by
    simp [entries, Mixing.energy, vectorEnergy, vectorSum, colors, total, List.map_map, Function.comp_def]
  have entryCount : (entries.length : Rat) = (q : Rat) := by simp [entries, colors]
  change (uniformFin q positive).expectation (fun shift => differences shift z) = _
  rw [uniform_expectation, across, toEntries, ordered_pairEnergy, Mixing.pairEnergy_of_zero_sum _ zeros,
    correctEnergy, entryCount]
  have cancel := Rat.mul_inv_cancel (q : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr positive))
  grind

/-- A uniform modular pairing contracts the squared norm of a mean-zero
vector by exactly one half in expectation. -/
theorem expected_average_energy {q : Nat} (positive : 0 < q) (z : Fin q → Rat)
    (zeroSum : vectorSum z = 0) :
    (uniformFin q positive).expectation (fun shift => vectorEnergy (average shift z)) = vectorEnergy z / 2 := by
  let P := uniformFin q positive
  have sum : P.expectation (fun shift => vectorEnergy (average shift z)) +
      P.expectation (fun shift => differences shift z) / 4 = vectorEnergy z := by
    calc
      _ = P.expectation (fun shift => vectorEnergy (average shift z) + differences shift z / 4) := by
        rw [P.expectation_add]
        simp only [Rat.div_def, P.expectation_mul_right]
      _ = _ := by
        rw [show (fun shift => vectorEnergy (average shift z) + differences shift z / 4) =
            (fun _ => vectorEnergy z) from funext fun shift => average_energy_identity shift z,
          P.expectation_const]
  have correction : P.expectation (fun shift => differences shift z) = 2 * vectorEnergy z :=
    expected_differences positive z zeroSum
  rw [correction] at sum
  change P.expectation (fun shift => vectorEnergy (average shift z)) = _
  grind [Rat.div_def]

end ModularPairing
end WeakTotalColoring

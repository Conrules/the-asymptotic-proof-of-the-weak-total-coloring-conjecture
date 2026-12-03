import WeakTotalColoring.FiniteProbability

namespace WeakTotalColoring
namespace Mixing

def energy (entries : List Rat) : Rat := (entries.map fun x => x * x).sum

/-- Sum of squared differences over unordered pairs of positions. -/
def pairEnergy : List Rat → Rat
  | [] => 0
  | x :: rest => (rest.map fun y => (x - y) * (x - y)).sum + pairEnergy rest

private theorem rowEnergy (x : Rat) (ys : List Rat) :
    (ys.map fun y => (x - y) * (x - y)).sum = (ys.length : Rat) * x * x - 2 * x * ys.sum + energy ys := by
  induction ys with
  | nil => simp [energy, Rat.sub_eq_add_neg, Rat.add_zero]
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, energy] at ih ⊢
    rw [ih]
    grind

/-- The mean-zero energy identity used in the proof of Lemma 4.2. -/
theorem pairEnergy_eq (entries : List Rat) :
    pairEnergy entries = (entries.length : Rat) * energy entries - entries.sum * entries.sum := by
  induction entries with
  | nil => simp [pairEnergy, energy, Rat.sub_eq_add_neg, Rat.add_zero]
  | cons x entries ih =>
    simp only [pairEnergy, List.sum_cons, List.length_cons, Rat.natCast_add]
    rw [rowEnergy, ih]
    simp only [energy, List.map_cons, List.sum_cons]
    grind

theorem pairEnergy_of_zero_sum (entries : List Rat) (zeroSum : entries.sum = 0) :
    pairEnergy entries = (entries.length : Rat) * energy entries := by
  rw [pairEnergy_eq, zeroSum]
  simp [Rat.sub_eq_add_neg, Rat.add_zero]

universe u

inductive Part (Color : Type u)
  | singleton (c : Color)
  | pair (a b : Color)

namespace Part

variable {Color : Type u}

def colors : Part Color → List Color
  | .singleton c => [c]
  | .pair a b => [a, b]

def outputEnergy (z : Color → Rat) : Part Color → Rat
  | .singleton c => z c * z c
  | .pair a b => 2 * ((z a + z b) / 2) * ((z a + z b) / 2)

def difference (z : Color → Rat) : Part Color → Rat
  | .singleton _ => 0
  | .pair a b => (z a - z b) * (z a - z b)

theorem energy_loss (z : Color → Rat) (p : Part Color) :
    energy (p.colors.map z) = p.outputEnergy z + p.difference z / 2 := by
  cases p with
  | singleton c => simp [colors, energy, outputEnergy, difference, Rat.div_def]
  | pair a b =>
    simp only [colors, energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, outputEnergy, difference]
    grind [Rat.div_def]

end Part

/-- A matching of the colors together with its unmatched singleton colors. -/
structure Pairing {Color : Type u} (palette : List Color) where
  parts : List (Part Color)
  covers : (parts.flatMap Part.colors).Perm palette

variable {Color : Type u} {palette : List Color}

def outputEnergy (m : Pairing palette) (z : Color → Rat) : Rat :=
  (m.parts.map (Part.outputEnergy z)).sum

def matchedEnergy (m : Pairing palette) (z : Color → Rat) : Rat :=
  (m.parts.map (Part.difference z)).sum

private theorem parts_energy (parts : List (Part Color)) (z : Color → Rat) :
    energy ((parts.flatMap Part.colors).map z) =
      (parts.map (Part.outputEnergy z)).sum + (parts.map (Part.difference z)).sum / 2 := by
  induction parts with
  | nil => simp [energy, Rat.div_def, Rat.add_zero]
  | cons part parts ih =>
    have split : energy (((part :: parts).flatMap Part.colors).map z) =
        energy (part.colors.map z) + energy ((parts.flatMap Part.colors).map z) := by
      simp [List.flatMap_cons, energy]
    rw [split, Part.energy_loss, ih]
    simp only [List.map_cons, List.sum_cons]
    grind [Rat.div_def]

theorem sum_eq_of_perm {xs ys : List Rat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y rest => simp [Rat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem round_energy (m : Pairing palette) (z : Color → Rat) :
    outputEnergy m z + matchedEnergy m z / 2 = energy (palette.map z) := by
  rw [outputEnergy, matchedEnergy, ← parts_energy]
  apply sum_eq_of_perm
  exact (m.covers.map z).map (fun x => x * x)

theorem expected_round_energy (P : FiniteProbability (Pairing palette)) (z : Color → Rat) :
    P.expectation (fun m => outputEnergy m z) + P.expectation (fun m => matchedEnergy m z) / 2 =
      energy (palette.map z) := by
  calc
    _ = P.expectation (fun m => outputEnergy m z + matchedEnergy m z / 2) := by
      rw [P.expectation_add]
      simp only [Rat.div_def, P.expectation_mul_right]
    _ = _ := by
      have pointwise : (fun m : Pairing palette => outputEnergy m z + matchedEnergy m z / 2) =
          (fun _ => energy (palette.map z)) := funext fun m => round_energy m z
      rw [pointwise, P.expectation_const]

/-- The factor-one-half contraction follows if the random pairing samples at
least the original energy in squared pair differences. -/
theorem expected_energy_le_half (P : FiniteProbability (Pairing palette)) (z : Color → Rat)
    (pairSampling : energy (palette.map z) ≤ P.expectation (fun m => matchedEnergy m z)) :
    P.expectation (fun m => outputEnergy m z) ≤ energy (palette.map z) / 2 := by
  let before := energy (palette.map z)
  have halfLe : before / 2 ≤ P.expectation (fun m => matchedEnergy m z) / 2 := by
    exact Rat.mul_le_mul_of_nonneg_right pairSampling (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  apply (Rat.add_le_add_right (c := before / 2)).mp
  calc
    _ ≤ P.expectation (fun m => outputEnergy m z) + P.expectation (fun m => matchedEnergy m z) / 2 :=
      Rat.add_le_add_left.mpr halfLe
    _ = before := expected_round_energy P z
    _ = _ := by grind [Rat.div_def]

end Mixing
end WeakTotalColoring

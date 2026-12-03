import WeakTotalColoringMathlib.FiniteUniformMass

namespace WeakTotalColoring.VirtualColoring

open FiniteProbability
open scoped Classical
noncomputable section

variable {m : Nat}

private def allowedColor (excluded : Finset (Fin m)) (x : Fin m) : Bool := decide (x ∉ excluded)

private theorem uniformFin_mass_allowed (positive : 0 < m) (excluded : Finset (Fin m)) :
    ((uniformFin m positive).mass (allowedColor excluded) : ℝ) =
      ((m : ℝ) - (excluded.card : ℝ)) / (m : ℝ) := by
  rw [← mass_toReal]
  have pred : (fun x => allowedColor excluded x = true) = fun x => x ∉ excluded := by
    funext x; simp [allowedColor]
  rw [pred, uniformFin_mass_card]
  have difference : (@Finset.filter (Fin m) (fun x => x ∉ excluded) (fun _ => Classical.propDecidable _) Finset.univ) =
      (Finset.univ : Finset (Fin m)) \ excluded := by
    ext x
    rw [@Finset.mem_filter (Fin m) (fun x => x ∉ excluded) (fun _ => Classical.propDecidable _),
      Finset.mem_sdiff]
  rw [difference, Finset.card_sdiff_of_subset (Finset.subset_univ excluded), Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_sub]
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ excluded)

private theorem allowed_positive (positive : 0 < m) (excluded : Finset (Fin m))
    (few : 2 * excluded.card ≤ m) : 0 < (uniformFin m positive).mass (allowedColor excluded) := by
  have p : (0 : ℝ) < m := by exact_mod_cast positive
  have e : (excluded.card : ℝ) < m := by exact_mod_cast (show excluded.card < m by omega)
  have h : 0 < ((uniformFin m positive).mass (allowedColor excluded) : ℝ) := by
    rw [uniformFin_mass_allowed]
    exact div_pos (sub_pos.mpr e) p
  exact_mod_cast h

/-- A new request after distinct misses at a site has its exact uniform
conditional probability on the colors still available. -/
theorem conditional_request_mass (positive : 0 < m) (excluded : Finset (Fin m))
    (few : 2 * excluded.card ≤ m) (target : Fin m) (new : target ∉ excluded) :
    let P := uniformFin m positive
    let conditioned := P.condition (allowedColor excluded) (allowed_positive positive excluded few)
    (conditioned.mass (fun x => decide (x = target)) : ℝ) = 1 / ((m : ℝ) - (excluded.card : ℝ)) := by
  dsimp only
  rw [mass_condition, Rat.cast_div, uniformFin_mass_allowed]
  have same : (fun x => allowedColor excluded x && decide (x = target)) = fun x => decide (x = target) := by
    funext x
    by_cases e : x = target
    · subst x
      simp [allowedColor, new]
    · simp [e]
  rw [same, uniformFin_mass_eq, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have p : (0 : ℝ) < m := by exact_mod_cast positive
  have e : (excluded.card : ℝ) < m := by exact_mod_cast (show excluded.card < m by omega)
  field_simp [p.ne', sub_ne_zero.mpr (ne_of_gt e)]

/-- The change in the probability of one unqueried color is quadratic
in the size of the original palette and linear in the exclusions. -/
theorem conditional_request_change_le (positive : 0 < m) (excluded : Finset (Fin m))
    (few : 2 * excluded.card ≤ m) (target : Fin m) (new : target ∉ excluded) :
    let P := uniformFin m positive
    let conditioned := P.condition (allowedColor excluded) (allowed_positive positive excluded few)
    |(conditioned.mass (fun x => decide (x = target)) : ℝ) -
      (P.mass (fun x => decide (x = target)) : ℝ)| ≤ 2 * (excluded.card : ℝ) / (m : ℝ) ^ 2 := by
  dsimp only
  rw [conditional_request_mass positive excluded few target new, uniformFin_mass_eq,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  let s : ℝ := excluded.card
  have m0 : (0 : ℝ) < m := by exact_mod_cast positive
  have s0 : 0 ≤ s := by positivity
  have h : 2 * s ≤ (m : ℝ) := by
    change 2 * (excluded.card : ℝ) ≤ (m : ℝ)
    exact_mod_cast few
  have hs : 0 < (m : ℝ) - s := by linarith
  change |1 / ((m : ℝ) - s) - 1 / (m : ℝ)| ≤ 2 * s / (m : ℝ) ^ 2
  have eq : 1 / ((m : ℝ) - s) - 1 / (m : ℝ) = s / ((m : ℝ) * ((m : ℝ) - s)) := by
    field_simp [m0.ne', hs.ne'] <;> ring
  rw [eq, abs_of_nonneg (by positivity)]
  calc
    _ ≤ s / ((m : ℝ) * ((m : ℝ) / 2)) :=
      div_le_div_of_nonneg_left s0 (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) m0.le)
    _ = _ := by ring

end

end WeakTotalColoring.VirtualColoring


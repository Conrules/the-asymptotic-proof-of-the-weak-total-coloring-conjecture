import WeakTotalColoringMathlib.WithinGroupOscillation

namespace WeakTotalColoring.OldColoringBasic

open KempeDeactivation KempeOccupancy
open scoped Classical BigOperators

noncomputable section

universe u
variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

abbrev Vector (D : Nat) := Fin (D + 1) → ℝ

/-- The set of distinct `W` or `F` tests. Representing tests by their
probability functions automatically removes duplicate final colors. -/
def reachableRows (future : Fin (D + 1) → Vector D) : Finset (V × Vector D) :=
  ((G.vertices.toFinset ×ˢ Finset.univ).filter
      (fun (r : V × Fin (D + 1)) => 0 < preceding old regular partner (future r.2) r.1)).image
        (fun r => (r.1, future r.2))

theorem mem_reachableRows (future : Fin (D + 1) → Vector D) (x : V) (f : Vector D) :
    (x, f) ∈ reachableRows old regular partner future ↔
      ∃ c, future c = f ∧ 0 < preceding old regular partner f x := by
  simp only [reachableRows, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    List.mem_toFinset, G.mem_vertices, and_true, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨y, c, positive, rfl, eq⟩
    exact ⟨c, eq, eq ▸ positive⟩
  · rintro ⟨c, eq, positive⟩
    exact ⟨x, c, eq.symm ▸ positive, rfl, eq⟩

omit [DecidableEq V] in
theorem overlapWeight_symm (x y : V) : overlapWeight G x y = overlapWeight G y x := by
  by_cases eq : x = y
  · subst y
    rfl
  · have comm : G.codegree x y = G.codegree y x := by
      simp only [Graph.codegree, Bool.and_comm]
    simp [overlapWeight, eq, Ne.symm eq, comm]

private theorem sum_weight_fiber_le (rows : Finset (V × Vector D)) (f : Vector D) (y : V)
    (roots : Finset V) (cover : ∀ x, (x, f) ∈ rows → x ∈ roots) :
    (∑ r ∈ rows.filter (fun r => r.2 = f), overlapWeight G r.1 y) ≤ ∑ x ∈ roots, overlapWeight G x y := by
  let row := rows.filter (fun r => r.2 = f)
  have injective : ∀ a ∈ row, ∀ b ∈ row, a.1 = b.1 → a = b := by
    intro a ha b hb same
    exact Prod.ext same ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have subset : row.image Prod.fst ⊆ roots := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨present, eq⟩ := Finset.mem_filter.mp hr
    exact cover r.1 (by simpa only [← eq] using present)
  calc
    _ = ∑ x ∈ row.image Prod.fst, overlapWeight G x y := (Finset.sum_image injective).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset fun x _ _ => overlapWeight_nonneg x y

/-- For a binary half-vector, the prior normalized (W) bound controls
the total weight of the test roots in the common parent cell. -/
theorem narrow_weight_bound (future : Fin (D + 1) → Vector D)
    (y : V) (f : Vector D) (parent : Finset V) (width : ℝ) (widthPos : 0 < width)
    (someColor : ∃ c, future c = f) (hy : y ∈ parent)
    (prior : ∀ x, preceding old regular partner f x = if x ∈ parent then 1 / width else 0)
    (wBound : ∀ r ∈ reachableRows old regular partner future,
      codegreePotential G (preceding old regular partner r.2) r.1 ≤ 1.001 * D) :
    (∑ r ∈ (reachableRows old regular partner future).filter (fun r => r.2 = f), overlapWeight G r.1 y) ≤
      width * (1.001 * D) := by
  have root (x : V) (hx : (x, f) ∈ reachableRows old regular partner future) : x ∈ parent := by
    have pos := ((mem_reachableRows old regular partner future x f).mp hx).choose_spec.2
    by_contra away
    simp [prior x, away] at pos
  refine (sum_weight_fiber_le _ f y parent root).trans ?_
  have inRows : (y, f) ∈ reachableRows old regular partner future := by
    obtain ⟨c, hc⟩ := someColor
    apply (mem_reachableRows old regular partner future y f).mpr
    refine ⟨c, hc, ?_⟩
    rw [prior y, if_pos hy]
    positivity
  have eq : codegreePotential G (preceding old regular partner f) y =
      (∑ x ∈ parent, overlapWeight G x y) / width := by
    unfold codegreePotential
    simp_rw [prior, overlapWeight_symm (G := G) y]
    have split (x : V) : overlapWeight G x y * (if x ∈ parent then 1 / width else 0) =
        if x ∈ parent then overlapWeight G x y * (1 / width) else 0 := by split <;> simp_all
    simp_rw [split]
    have same : (G.vertices.toFinset.filter fun x => x ∈ parent) = parent := by
      ext x
      simp [List.mem_toFinset, G.mem_vertices]
    rw [← Finset.sum_filter, same, ← Finset.sum_mul, ← div_eq_mul_one_div]
  have cap := wBound (y, f) inRows
  change codegreePotential G (preceding old regular partner f) y ≤ _ at cap
  rw [eq] at cap
  simpa only [mul_comm width] using (div_le_iff₀ widthPos).mp cap

omit [DecidableEq V] in
/-- A test vector's change at a site is shared by all its root vertices.
The per-vector sums give the column bound before the endpoint count. -/
theorem site_column_le (rows : Finset (V × Vector D)) (y : V) (vectors : Finset (Vector D))
    (cover : ∀ r ∈ rows, siteChange old regular partner r.2 y ≠ 0 → r.2 ∈ vectors)
    (bound : ℝ)
    (perVector : ∀ f ∈ vectors,
      (∑ r ∈ rows.filter (fun r => r.2 = f), overlapWeight G r.1 y) * siteChange old regular partner f y ≤ bound) :
    ∑ r ∈ rows, overlapWeight G r.1 y * siteChange old regular partner r.2 y ≤ vectors.card * bound := by
  let chosen := rows.filter (fun r => r.2 ∈ vectors)
  have noOutside : (∑ r ∈ chosen, overlapWeight G r.1 y * siteChange old regular partner r.2 y) =
      ∑ r ∈ rows, overlapWeight G r.1 y * siteChange old regular partner r.2 y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr away
    have zero : siteChange old regular partner r.2 y = 0 := by
      by_contra nonzero
      exact away (Finset.mem_filter.mpr ⟨hr, cover r hr nonzero⟩)
    simp [zero]
  rw [← noOutside]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
    (t := vectors) (fun r hr => (Finset.mem_filter.mp hr).2)]
  calc
    _ ≤ ∑ _ ∈ vectors, bound := by
      apply Finset.sum_le_sum
      intro f hf
      have eq : chosen.filter (fun r => r.2 = f) = rows.filter (fun r => r.2 = f) := by
        ext r
        simp only [chosen, Finset.mem_filter]
        exact ⟨fun ⟨⟨hr, _⟩, he⟩ => ⟨hr, he⟩,
          fun ⟨hr, he⟩ => ⟨⟨hr, he.symm ▸ hf⟩, he⟩⟩
      rw [eq]
      calc
        _ = (∑ r ∈ rows.filter (fun r => r.2 = f), overlapWeight G r.1 y) * siteChange old regular partner f y := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          rw [(Finset.mem_filter.mp hr).2]
        _ ≤ _ := perVector f hf
    _ = _ := by simp

/-- Each column is the sum of at most two per-endpoint weights. This
applies to a row array containing one copy for each of the two tests. -/
theorem coin_column_le {R : Type u} (rows : Finset R) (root : R → V) (f : R → Vector D)
    (involutive : ∀ c, partner (partner c) = c) (coin : MixingPotentials.Coin G D)
    (endpointBound : ℝ) (boundNonneg : 0 ≤ endpointBound)
    (siteBound : ∀ y, ∑ r ∈ rows, overlapWeight G (root r) y * siteChange old regular partner (f r) y ≤ endpointBound) :
    ∑ r ∈ rows, coinWeight old regular partner (f r) (root r) coin ≤ 2 * endpointBound := by
  let ends := (MixingPotentials.endpoints old regular partner coin).toFinset
  have members : (G.vertices.toFinset.filter fun y => moves old regular partner y ∧ key old regular partner y = coin) = ends := by
    ext y
    simp only [Finset.mem_filter, G.mem_vertices, List.mem_toFinset, true_and, ends,
      MixingPotentials.mem_endpoints, and_comm]
  have expand (r : R) : coinWeight old regular partner (f r) (root r) coin =
      ∑ y ∈ ends, overlapWeight G (root r) y * siteChange old regular partner (f r) y := by
    unfold coinWeight
    rw [← Finset.sum_filter, members]
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ ends, endpointBound := Finset.sum_le_sum fun y _ => siteBound y
    _ ≤ _ := by
      have small : ends.card ≤ 2 := (List.toFinset_card_le _).trans
        (MixingPotentials.endpoints_length_le_two old regular partner involutive coin)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) boundNonneg

/-- A varying vector either uses one binary parent cell, or is the
shared ordinary-color vector in the first pass of a group with an
extra color. Three such vectors give a per-endpoint bound of `15D`. -/
theorem site_column_le_of_group_shapes (future : Fin (D + 1) → Vector D)
    (y : V) (vectors : Finset (Vector D)) (few : vectors.card ≤ 3)
    (width block : ℝ) (widthOne : 1 ≤ width) (blockPos : 0 < block)
    (cover : ∀ r ∈ reachableRows old regular partner future,
      siteChange old regular partner r.2 y ≠ 0 → r.2 ∈ vectors)
    (wBound : ∀ r ∈ reachableRows old regular partner future,
      codegreePotential G (preceding old regular partner r.2) r.1 ≤ 1.001 * D)
    (shapes : ∀ f ∈ vectors,
      (∃ parent : Finset V, y ∈ parent ∧ (∃ c, future c = f) ∧
        (∀ x, preceding old regular partner f x = if x ∈ parent then 1 / width else 0) ∧
        siteChange old regular partner f y ≤ 2 / width) ∨
      (∃ group : Finset V, (∀ x, (x, f) ∈ reachableRows old regular partner future → x ∈ group) ∧
        (∑ x ∈ group, overlapWeight G x y) ≤ 2 * block * (1.001 * D) ∧
        siteChange old regular partner f y ≤ 2 / (width * block))) :
    (∑ r ∈ reachableRows old regular partner future,
      overlapWeight G r.1 y * siteChange old regular partner r.2 y) ≤ 15 * D := by
  have pos : 0 < width := lt_of_lt_of_le zero_lt_one widthOne
  have D0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have bound := site_column_le old regular partner _ y vectors cover (5 * D) ?_
  · calc
      _ ≤ (vectors.card : ℝ) * (5 * D) := bound
      _ ≤ (3 : ℝ) * (5 * D) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by positivity)
      _ = _ := by ring
  · intro f hf
    rcases shapes f hf with ⟨parent, hp, color, prior, swing⟩ | ⟨group, roots, groupCap, swing⟩
    · have rootCap := narrow_weight_bound old regular partner future y f parent width pos color hp prior wBound
      calc
        _ ≤ (width * (1.001 * D)) * (2 / width) :=
          mul_le_mul rootCap swing (abs_nonneg _) (by positivity)
        _ = 2.002 * D := by field_simp [pos.ne']; ring
        _ ≤ _ := by linarith
    · have rootCap := (sum_weight_fiber_le _ f y group roots).trans groupCap
      calc
        _ ≤ (2 * block * (1.001 * D)) * (2 / (width * block)) :=
          mul_le_mul rootCap swing (abs_nonneg _) (by positivity)
        _ = (4.004 * D) / width := by field_simp [pos.ne', blockPos.ne']; ring
        _ ≤ (4.004 * D) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one widthOne
        _ ≤ _ := by linarith

end

end WeakTotalColoring.OldColoringBasic

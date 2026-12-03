import WeakTotalColoringMathlib.KempeAbsence

namespace WeakTotalColoring.KempeAbsence

open GraphFinsets KempeDeactivation KempeOccupancy
open scoped Classical BigOperators

noncomputable section

universe u
variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]

theorem abs_row_sub_le (v : V) (p q : Fin (D + 1) → V → ℝ) (changed : Finset V)
    (nonneg : ∀ c y, 0 ≤ p c y ∧ 0 ≤ q c y) (leOne : ∀ c y, p c y ≤ 1 ∧ q c y ≤ 1)
    (prob : ∀ y, (∑ c, p c y) ≤ 1 ∧ (∑ c, q c y) ≤ 1)
    (agree : ∀ c y, y ∈ neighbors G v → y ∉ changed → p c y = q c y) :
    |potential (G := G) p v - potential (G := G) q v| ≤ 2 * changed.card := by
  let : Fintype V := ⟨G.vertices.toFinset, fun y => List.mem_toFinset.mpr (G.mem_vertices y)⟩
  let row := neighbors G v
  let mask (a : Fin (D + 1) → V → ℝ) (c : Fin (D + 1)) (y : V) := if y ∈ row then a c y else 0
  have eq (a : Fin (D + 1) → V → ℝ) : potential (G := G) a v = AbsentColorPotential.potential (mask a) := by
    unfold potential AbsentColorPotential.potential
    apply Finset.sum_congr rfl
    intro c _
    calc
      _ = ∏ y ∈ row, Real.sqrt (1 - mask a c y) := by
        apply Finset.prod_congr rfl
        intro y hy
        simp [mask, show y ∈ row from hy]
      _ = _ := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro y _ away
        simp [mask, away]
  rw [eq p, eq q]
  apply AbsentColorPotential.abs_potential_sub_le _ _ changed
  · intro c y; by_cases h : y ∈ row <;> simp [mask, h, (nonneg c y).1]
  · intro c y; by_cases h : y ∈ row <;> simp [mask, h, (nonneg c y).2]
  · intro c y; by_cases h : y ∈ row <;> simp [mask, h, (leOne c y).1]
  · intro c y; by_cases h : y ∈ row <;> simp [mask, h, (leOne c y).2]
  · intro y; by_cases h : y ∈ row <;> simp [mask, h, (prob y).1]
  · intro y; by_cases h : y ∈ row <;> simp [mask, h, (prob y).2]
  · intro c y away
    by_cases h : y ∈ row
    · simp [mask, h, agree c y h away]
    · simp [mask, h]

variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

/-- Coin coordinates read by a fixed star's absence test. -/
def reads (v : V) : Finset (MixingPotentials.Coin G D) :=
  ((neighbors G v).filter (moves old regular partner)).image (key old regular partner)

theorem reads_card_le (v : V) : (reads old regular partner v).card ≤ D := by
  unfold reads
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [neighbors_card, regular v]))

/-- Each variable is read by at most `2D` absence tests across the stars. -/
theorem readingCenters_card_le (involutive : ∀ c, partner (partner c) = c)
    (coin : MixingPotentials.Coin G D) :
    (G.vertices.toFinset.filter (fun v => coin ∈ reads old regular partner v)).card ≤ 2 * D := by
  let ends := (MixingPotentials.endpoints old regular partner coin).toFinset
  have sub : (G.vertices.toFinset.filter (fun v => coin ∈ reads old regular partner v)) ⊆ ends.biUnion (neighbors G) := by
    intro v hv
    obtain ⟨y, hAt, keyEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).2
    obtain ⟨adj, move⟩ := Finset.mem_filter.mp hAt
    have hEnds : y ∈ ends := List.mem_toFinset.mpr
      ((MixingPotentials.mem_endpoints old regular partner).mpr ⟨keyEq, move⟩)
    exact Finset.mem_biUnion.mpr ⟨y, hEnds, (mem_neighbors G y v).mpr (G.adj_symm ((mem_neighbors G v y).mp adj))⟩
  have hSmall : ends.card ≤ 2 := (List.toFinset_card_le _).trans
    (MixingPotentials.endpoints_length_le_two old regular partner involutive coin)
  calc
    _ ≤ (ends.biUnion (neighbors G)).card := Finset.card_le_card sub
    _ ≤ ∑ y ∈ ends, (neighbors G y).card := Finset.card_biUnion_le
    _ = ends.card * D := by
      have count (y : V) : (neighbors G y).card = D := (neighbors_card G y).trans (regular y)
      simp only [count, Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hSmall

def statistic (future : Fin (D + 1) → Fin (D + 1) → ℝ) (v : V)
    (bits : MixingPotentials.Coin G D → Bool) : ℝ :=
  potential (G := G) (fun c y => trialValue old regular partner (future c) y (bits (key old regular partner y))) v

theorem statistic_depends (future : Fin (D + 1) → Fin (D + 1) → ℝ) (v : V)
    (a b : MixingPotentials.Coin G D → Bool) (agree : ∀ i ∈ reads old regular partner v, a i = b i) :
    statistic old regular partner future v a = statistic old regular partner future v b := by
  unfold statistic potential
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro y hy
  dsimp only
  by_cases move : moves old regular partner y
  · have present : key old regular partner y ∈ reads old regular partner v :=
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, move⟩, rfl⟩
    rw [agree _ present]
  · have eq := not_ne_iff.mp move
    simp [trialValue, eq]

/-- Changing one bit changes the absence statistic by at most four. -/
theorem statistic_oscillation (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → Fin (D + 1) → ℝ) (range : ∀ c b, 0 ≤ future c b ∧ future c b ≤ 1)
    (simplex : ∀ b, (∑ c, future c b) ≤ 1) (v : V) (coin : MixingPotentials.Coin G D)
    (a b : MixingPotentials.Coin G D → Bool) (agree : ∀ i ≠ coin, a i = b i) :
    |statistic old regular partner future v a - statistic old regular partner future v b| ≤ 4 := by
  let ends := (MixingPotentials.endpoints old regular partner coin).toFinset
  let finish (x : MixingPotentials.Coin G D → Bool) (y : V) :=
    if x (key old regular partner y) then partner (missing old regular y) else missing old regular y
  let p (c : Fin (D + 1)) (y : V) := future c (finish a y)
  let q (c : Fin (D + 1)) (y : V) := future c (finish b y)
  have small : ends.card ≤ 2 := (List.toFinset_card_le _).trans
    (MixingPotentials.endpoints_length_le_two old regular partner involutive coin)
  change |potential (G := G) p v - potential (G := G) q v| ≤ 4
  refine (abs_row_sub_le v p q ends (fun c y => ⟨(range c (finish a y)).1, (range c (finish b y)).1⟩)
    (fun c y => ⟨(range c (finish a y)).2, (range c (finish b y)).2⟩)
    (fun y => ⟨simplex (finish a y), simplex (finish b y)⟩) ?_).trans ?_
  · intro c y _ away
    by_cases move : moves old regular partner y
    · have different : key old regular partner y ≠ coin := fun eq => away (List.mem_toFinset.mpr
        ((MixingPotentials.mem_endpoints old regular partner).mpr ⟨eq, move⟩))
      simp [p, q, finish, agree _ different]
    · simp [p, q, finish, not_ne_iff.mp move]
  · have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small : (ends.card : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h ⊢
    exact h

end

end WeakTotalColoring.KempeAbsence

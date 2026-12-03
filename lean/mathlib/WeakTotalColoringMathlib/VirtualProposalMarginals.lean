import WeakTotalColoringMathlib.VirtualCutRates

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators Classical
open FiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D + 1)))
variable (bits : Fin n → Bool)

def retainedAt (outcome : ∀ x : Fin n, RawDraw G bits M x) (x : Fin n) : Prop :=
  (proposalsOf old bits outcome).Retained (fun a b => earlierDraw bits (outcome a) (outcome b)) x

def headUsed (outcome : ∀ x : Fin n, RawDraw G bits M x) (y : Fin n) : Prop :=
  ∃ x, drawnHead bits x (outcome x) = y ∧ retainedAt old bits outcome x

def meanKernel {x : Fin n} (i : Fin (crossingHeads G bits x).length) : ℝ :=
  (∑ t : Fin M, survivalKernel old bits (x := x) (i, t)) / (M : ℝ)

private theorem retention_limit_bounds : 0 ≤ retentionLimit ∧ retentionLimit ≤ 1 / 2 := by
  unfold retentionLimit
  exact ⟨by linarith [Real.exp_le_one_iff.mpr (show (-2 : ℝ) ≤ 0 by norm_num)],
    by linarith [Real.exp_pos (-2)]⟩

theorem meanKernel_error (regular : G.Regular D) {E : ℝ} (good : CutBalance old bits E)
    (largeD : 8 ≤ D) (largeM : 4 ≤ M) (e0 : 0 ≤ E) (slack : E ≤ (D : ℝ) / 4)
    {x : Fin n} (i : Fin (crossingHeads G bits x).length) :
    |(meanKernel (M := M) old bits i) - retentionLimit| ≤ 20 * E / D + 66 / D + 10 / M := by
  let δ : ℝ := 20 * E / D + 66 / D + 8 / M
  let ideal : Fin M → ℝ := fun t => Real.exp (-2 * (t.val : ℝ) / M)
  have m : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have uniform (t : Fin M) : |survivalKernel old bits (x := x) (i,t) - ideal t| ≤ δ := by
    have eq : -(2 * (t.val : ℝ) / M) = -2 * (t.val : ℝ) / M := by ring
    simpa only [ideal, δ, eq] using survivalKernel_error old bits regular good largeD e0 slack (i,t)
  have grid : |(∑ t : Fin M, ideal t) / (M : ℝ) - retentionLimit| ≤ 2 / M := by
    unfold ideal
    rw [Fin.sum_univ_eq_sum_range (fun j : Nat => Real.exp (-2 * (j : ℝ) / M))]
    exact priority_average_error largeM
  have h : |meanKernel (M := M) old bits i - (∑ t : Fin M, ideal t) / (M : ℝ)| ≤ δ := by
    unfold meanKernel
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos m]
    apply (div_le_iff₀ m).mpr
    calc
      _ ≤ ∑ t : Fin M, |survivalKernel old bits (x := x) (i,t) - ideal t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, δ := Finset.sum_le_sum (fun t _ => uniform t)
      _ = _ := by simp [mul_comm]
  have hsum := (abs_sub_le (meanKernel (M := M) old bits i) ((∑ t : Fin M, ideal t) / M) retentionLimit).trans
    (add_le_add h grid)
  linarith only [hsum, show δ + 2 / (M : ℝ) = 20 * E / D + 66 / D + 10 / M by dsimp [δ]; ring]

variable (nonempty : ∀ x : Fin n, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

theorem retainedAndIndex_mass {x : Fin n} (i : Fin (crossingHeads G bits x).length) :
    (proposalLaw bits nonempty timePositive).mass (fun outcome =>
      (outcome x).1 = i ∧ retainedAt old bits outcome x) =
      (1 / ((crossingHeads G bits x).length : ℝ)) * meanKernel (M := M) old bits i := by
  let law := proposalLaw bits nonempty timePositive
  let event := fun (t : Fin M) (outcome : ∀ x : Fin n, RawDraw G bits M x) =>
    outcome x = (i,t) ∧ retainedAt old bits outcome x
  have layout : (fun outcome : ∀ x : Fin n, RawDraw G bits M x =>
      (outcome x).1 = i ∧ retainedAt old bits outcome x) =
      fun outcome => ∃ t ∈ Finset.univ, event t outcome := by
    funext outcome
    apply propext
    constructor
    · rintro ⟨head, success⟩
      exact ⟨(outcome x).2, Finset.mem_univ _, Prod.ext head rfl, success⟩
    · rintro ⟨t, _, row, success⟩
      exact ⟨congrArg Prod.fst row, success⟩
  have unique (outcome : ∀ x : Fin n, RawDraw G bits M x) (a b : Fin M)
      (_ : a ∈ Finset.univ) (_ : b ∈ Finset.univ) (ha : event a outcome) (hb : event b outcome) :
      a = b := congrArg Prod.snd (ha.1.symm.trans hb.1)
  rw [layout, real_mass_union_unique law Finset.univ event unique]
  have exactRow (t : Fin M) :
      law.mass (event t) =
        (1 / ((crossingHeads G bits x).length : ℝ) * (1 / (M : ℝ))) *
          survivalKernel old bits (x := x) (i,t) :=
    nominated_retention_mass_eq_kernel old bits nonempty timePositive (i,t)
  simp_rw [exactRow]
  rw [← Finset.mul_sum, meanKernel]
  ring

/-- The finite raw experiment retains a vertex with probability close to
the manuscript's constant, uniformly in the vertex. -/
theorem retainedAt_marginal_error (regular : G.Regular D) {E : ℝ} (good : CutBalance old bits E)
    (largeD : 8 ≤ D) (largeM : 4 ≤ M) (e0 : 0 ≤ E) (slack : E ≤ (D : ℝ) / 4) (x : Fin n) :
    |(proposalLaw bits nonempty timePositive).mass (fun outcome => retainedAt old bits outcome x) -
      retentionLimit| ≤ 20 * E / D + 66 / D + 10 / M := by
  let q := (crossingHeads G bits x).length
  let law := proposalLaw bits nonempty timePositive
  let event := fun (i : Fin q) (outcome : ∀ x : Fin n, RawDraw G bits M x) =>
    (outcome x).1 = i ∧ retainedAt old bits outcome x
  have layout : (fun outcome : ∀ x : Fin n, RawDraw G bits M x => retainedAt old bits outcome x) =
      fun outcome => ∃ i ∈ Finset.univ, event i outcome := by
    funext outcome
    apply propext
    exact ⟨fun success => ⟨(outcome x).1, Finset.mem_univ _, rfl, success⟩,
      fun ⟨_, _, _, success⟩ => success⟩
  have unique (outcome : ∀ x : Fin n, RawDraw G bits M x) (a b : Fin q)
      (_ : a ∈ Finset.univ) (_ : b ∈ Finset.univ) (ha : event a outcome) (hb : event b outcome) :
      a = b := ha.1.symm.trans hb.1
  rw [layout, real_mass_union_unique law Finset.univ event unique]
  have exactRow (i : Fin q) : law.mass (event i) =
      (1 / (q : ℝ)) * meanKernel (M := M) old bits i :=
    retainedAndIndex_mass old bits nonempty timePositive i
  simp_rw [exactRow]
  have q0 : 0 < (q : ℝ) := by
    change 0 < ((crossingHeads G bits x).length : ℝ)
    exact_mod_cast nonempty x
  have hconst : (∑ _ : Fin q, (1 / (q : ℝ)) * retentionLimit) = retentionLimit := by
    simp [show (q : ℝ) ≠ 0 from q0.ne']
  rw [← hconst, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin q, |(1 / (q : ℝ)) * meanKernel (M := M) old bits i -
        (1 / (q : ℝ)) * retentionLimit| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin q, (1 / (q : ℝ)) * (20 * E / D + 66 / D + 10 / M) :=
      Finset.sum_le_sum (fun i _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (q : ℝ))]
        exact mul_le_mul_of_nonneg_left (meanKernel_error old bits regular good largeD largeM e0 slack i) (by positivity))
    _ = _ := by simp [show (q : ℝ) ≠ 0 from q0.ne']

theorem source_head_index {x y : Fin n} (source : x ∈ crossingHeads G bits y) :
    ∃ i : Fin (crossingHeads G bits x).length,
      ∀ draw : RawDraw G bits M x, drawnHead bits x draw = y ↔ draw.1 = i := by
  obtain ⟨i, eq⟩ := List.mem_iff_get.mp (mem_crossingHeads_swap bits source)
  refine ⟨i, fun draw => ?_⟩
  constructor
  · intro same
    let row := crossingHeads G bits x
    have nd : row.Nodup := crossingHeads_nodup bits x
    have h : row[draw.1.val] = row[i.val] := same.trans eq.symm
    have h := congrArg (fun v => row.idxOf v) h
    simp only [nd.idxOf_getElem] at h
    exact Fin.ext h
  · intro h
    change (crossingHeads G bits x).get draw.1 = y
    rw [h, eq]

/-- The finite virtual proposal law uses a prescribed head with
probability close to the same limiting constant. -/
theorem headUsed_marginal_error (regular : G.Regular D) {E : ℝ} (good : CutBalance old bits E)
    (largeD : 8 ≤ D) (largeM : 4 ≤ M) (e0 : 0 ≤ E) (slack : E ≤ (D : ℝ) / 4) (y : Fin n) :
    |(proposalLaw bits nonempty timePositive).mass (fun outcome => headUsed old bits outcome y) -
      retentionLimit| ≤ 85 * E / D + 264 / D + 40 / M := by
  let sources := (crossingHeads G bits y).toFinset
  let law := proposalLaw bits nonempty timePositive
  let event := fun x (outcome : ∀ x : Fin n, RawDraw G bits M x) =>
    drawnHead bits x (outcome x) = y ∧ retainedAt old bits outcome x
  have layout : (fun outcome : ∀ x : Fin n, RawDraw G bits M x => headUsed old bits outcome y) =
      fun outcome => ∃ x ∈ sources, event x outcome := by
    funext outcome
    apply propext
    constructor
    · rintro ⟨x, h⟩
      refine ⟨x, List.mem_toFinset.mpr (mem_crossingHeads_swap bits ?_), h⟩
      rw [← h.1]
      exact drawnHead_mem bits x (outcome x)
    · rintro ⟨x, _, h⟩
      exact ⟨x, h⟩
  have unique (outcome : ∀ x : Fin n, RawDraw G bits M x) (x z : Fin n)
      (_ : x ∈ sources) (_ : z ∈ sources) (hx : event x outcome) (hz : event z outcome) :
      x = z :=
    (proposalsOf old bits outcome).retains_distinct_heads _ (proposalsOf_noTie old bits outcome)
      hx.2 hz.2 (hx.1.trans hz.1.symm)
  rw [layout, real_mass_union_unique law sources event unique]
  let weight := fun x => 1 / ((crossingHeads G bits x).length : ℝ)
  let δ : ℝ := 20 * E / D + 66 / D + 10 / M
  have error0 : 0 ≤ δ := by positivity
  have d : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have termBound (x : Fin n) (hx : x ∈ sources) :
      |law.mass (event x) - weight x * retentionLimit| ≤ weight x * δ := by
    obtain ⟨i, eq⟩ := source_head_index (M := M) bits (List.mem_toFinset.mp hx)
    have matched : event x = (fun outcome => (outcome x).1 = i ∧ retainedAt old bits outcome x) := by
      funext outcome
      exact propext (and_congr (eq (outcome x)) Iff.rfl)
    rw [matched, retainedAndIndex_mass, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (meanKernel_error old bits regular good largeD largeM e0 slack i) (by positivity)
  have card : sources.card = (crossingHeads G bits y).length := List.toFinset_card_of_nodup (crossingHeads_nodup bits y)
  have cap : (sources.card : ℝ) ≤ D := by
    rw [card]
    have h := (List.filter_sublist : (crossingHeads G bits y).Sublist (ColorCut.cutNeighbors G y)).length_le
    rw [show (ColorCut.cutNeighbors G y).length = D from regular y] at h
    exact_mod_cast h
  have weightBound : (∑ x ∈ sources, weight x) ≤ 4 := by
    calc
      _ ≤ ∑ _ ∈ sources, 4 / (D : ℝ) :=
        Finset.sum_le_sum (fun x _ => (reciprocal_palette_bounds d slack (good.crossing x)).2.1)
      _ = (sources.card : ℝ) * (4 / (D : ℝ)) := by simp
      _ ≤ (D : ℝ) * (4 / (D : ℝ)) := mul_le_mul_of_nonneg_right cap (by positivity)
      _ = _ := by field_simp
  have avgDb : |(sources.card : ℝ) * (2 / (D : ℝ)) - 1| ≤ 2 * E / D := by
    have eqn : (sources.card : ℝ) * (2 / (D : ℝ)) - 1 =
        ((sources.card : ℝ) - (D : ℝ) / 2) * (2 / (D : ℝ)) := by field_simp [d.ne']
    rw [eqn, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (D : ℝ))]
    have cmp := mul_le_mul_of_nonneg_right (good.crossing y) (show 0 ≤ 2 / (D : ℝ) by positivity)
    rw [← card] at cmp
    exact cmp.trans_eq (by ring)
  have avgError : |(∑ x ∈ sources, weight x) - (sources.card : ℝ) * (2 / (D : ℝ))| ≤ 8 * E / D := by
    rw [← show (∑ _ ∈ sources, (2 : ℝ) / D) = (sources.card : ℝ) * (2 / (D : ℝ)) by simp,
      ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x ∈ sources, |weight x - 2 / (D : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ sources, 8 * E / (D : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun x _ => (reciprocal_palette_bounds d slack (good.crossing x)).2.2)
      _ = (sources.card : ℝ) * (8 * E / (D : ℝ) ^ 2) := by simp
      _ ≤ (D : ℝ) * (8 * E / (D : ℝ) ^ 2) := mul_le_mul_of_nonneg_right cap (by positivity)
      _ = _ := by field_simp [d.ne']
  have weightMean : |(∑ x ∈ sources, weight x) - 1| ≤ 10 * E / D := by
    have tri := (abs_sub_le (∑ x ∈ sources, weight x) _ (1 : ℝ)).trans (add_le_add avgError avgDb)
    linarith only [tri, show 8 * E / (D : ℝ) + 2 * E / D = 10 * E / D by ring]
  have massMean : |(∑ x ∈ sources, law.mass (event x)) -
      (∑ x ∈ sources, weight x * retentionLimit)| ≤ 4 * δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x ∈ sources, |law.mass (event x) - weight x * retentionLimit| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ sources, weight x * δ := Finset.sum_le_sum termBound
      _ = (∑ x ∈ sources, weight x) * δ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right weightBound error0
  have normalize : |(∑ x ∈ sources, weight x * retentionLimit) - retentionLimit| ≤ 5 * E / D := by
    have eq : (∑ x ∈ sources, weight x * retentionLimit) - retentionLimit =
        ((∑ x ∈ sources, weight x) - 1) * retentionLimit := by
      rw [← Finset.sum_mul]
      ring
    rw [eq, abs_mul, abs_of_nonneg retention_limit_bounds.1]
    have h := mul_le_mul weightMean retention_limit_bounds.2 retention_limit_bounds.1
      (show 0 ≤ 10 * E / (D : ℝ) by positivity)
    exact h.trans_eq (by ring)
  have overall := (abs_sub_le (∑ x ∈ sources, law.mass (event x)) _ retentionLimit).trans
    (add_le_add massMean normalize)
  linarith only [overall, show 4 * δ + 5 * E / (D : ℝ) =
    85 * E / D + 264 / D + 40 / M by dsimp [δ]; ring]

end

end WeakTotalColoring.VirtualColoring


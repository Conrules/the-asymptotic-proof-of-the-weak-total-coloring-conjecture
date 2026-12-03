import WeakTotalColoringMathlib.VirtualAuxiliaryInfluence
import WeakTotalColoringMathlib.FiniteProductConcentration
import WeakTotalColoring.ColorCut

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
noncomputable section

universe u

variable {n D : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D + 1))) (c : Fin (D + 1))

/-- The other endpoint of the old-color edge, with absent colors fixing their vertex. -/
def colorPartner (x : Fin n) : Fin n :=
  if h : ColorCut.HasColor old c x then Classical.choose h else x

private theorem partner_cell {x : Fin n} (present : ColorCut.HasColor old c x) :
    old.HeadCell x c (colorPartner old c x) := by
  rw [colorPartner, dif_pos present]
  exact Classical.choose_spec present

theorem colorPartner_eq_of_cell {x y : Fin n} (cell : old.HeadCell x c y) :
    colorPartner old c x = y :=
  old.headCell_unique_head (partner_cell old c ⟨y, cell⟩) cell

theorem colorPartner_involutive : Function.Involutive (colorPartner old c) := by
  intro x
  by_cases present : ColorCut.HasColor old c x
  · exact colorPartner_eq_of_cell old c (old.headCell_symm (partner_cell old c present))
  · have same : colorPartner old c x = x := by simp [colorPartner, present]
    rw [same, same]

theorem colorPartner_ne_self_iff (x : Fin n) :
    colorPartner old c x ≠ x ↔ ColorCut.HasColor old c x := by
  constructor
  · intro hn
    by_contra no
    exact hn (by simp [colorPartner, no])
  · intro h
    exact (G.adj_ne (partner_cell old c h).1).symm

theorem eligible_iff_colorPartner_bits (bits : Fin n → Bool) (x : Fin n) :
    ColorCut.Eligible old bits x c ↔ bits x ≠ bits (colorPartner old c x) := by
  constructor
  · rintro ⟨y, cell, separated⟩
    rwa [colorPartner_eq_of_cell old c cell]
  · intro h
    have nonfixed : colorPartner old c x ≠ x := by
      intro fix
      exact h (congrArg bits fix).symm
    exact ⟨colorPartner old c x, partner_cell old c ((colorPartner_ne_self_iff old c x).mp nonfixed), h⟩

theorem eligible_congr_away_partner {a b : Fin n → Bool} {j x : Fin n}
    (same : ∀ y, y ≠ j → a y = b y) (xAway : x ≠ j) (partnerAway : x ≠ colorPartner old c j) :
    ColorCut.Eligible old a x c ↔ ColorCut.Eligible old b x c := by
  have headAway {y : Fin n} (cell : old.HeadCell x c y) : y ≠ j := by
    intro eq
    subst y
    exact partnerAway (colorPartner_eq_of_cell old c (old.headCell_symm cell)).symm
  constructor
  · rintro ⟨y, edge, h⟩
    exact ⟨y, edge, by rw [← same x xAway, ← same y (headAway edge)]; exact h⟩
  · rintro ⟨y, edge, h⟩
    exact ⟨y, edge, by rw [same x xAway, same y (headAway edge)]; exact h⟩

section Law

variable {Ω : Type u} (P : RealFiniteProbability Ω) (marked approved : Ω → Fin n → Prop)
variable (earlier : Ω → Fin n → Fin n → Prop)

/-- Conditional on the cut, the no-retained-neighbor probability in the
auxiliary experiment with the specified carrier marks. -/
def auxCutMass (root : Fin n) (bits : Fin n → Bool) : ℝ :=
  P.mass (fun ω => noRetainedNeighbor G (fun x => ColorCut.Eligible old bits x c)
    (marked ω) (approved ω) (earlier ω) root)

theorem auxCutMass_change {p : ℝ} (single : ∀ z, P.mass (fun ω => marked ω z) = p)
    (pair : ∀ x z, x ≠ z → P.mass (fun ω => marked ω x ∧ marked ω z) = p ^ 2)
    (root j : Fin n) (a b : Fin n → Bool) (same : ∀ y, y ≠ j → a y = b y) :
    |auxCutMass old c P marked approved earlier root a - auxCutMass old c P marked approved earlier root b| ≤
      siteInfluence G p root j + siteInfluence G p root (colorPartner old c j) := by
  let pa := fun x => ColorCut.Eligible old a x c
  let pb := fun x => ColorCut.Eligible old b x c
  let between := fun x => if x = j then pb x else pa x
  let mass := fun allowed => P.mass (fun ω => noRetainedNeighbor G allowed (marked ω) (approved ω) (earlier ω) root)
  have first : |mass pa - mass between| ≤ siteInfluence G p root j :=
    probability_change_le_single_toggle G P marked approved earlier single pair root j pa between
      (fun y off => by simp [between, off])
  have second : |mass between - mass pb| ≤ siteInfluence G p root (colorPartner old c j) :=
    probability_change_le_single_toggle G P marked approved earlier single pair root (colorPartner old c j)
      between pb (fun y away => by
        by_cases self : y = j
        · simp [between, self]
        · simpa only [between, if_neg self] using eligible_congr_away_partner old c same self away)
  exact (abs_sub_le (mass pa) (mass between) (mass pb)).trans (add_le_add first second)

private def bitOscillation (p : ℝ) (root : Fin n) (j : Nat) : ℝ :=
  if small : j < n then
    siteInfluence G p root ⟨j, small⟩ + siteInfluence G p root (colorPartner old c ⟨j, small⟩)
  else 0

private theorem bitOscillation_nonneg {p : ℝ} (hp : 0 ≤ p) (root : Fin n) (j : Nat) :
    0 ≤ bitOscillation old c p root j := by
  unfold bitOscillation
  split
  · exact add_nonneg (siteInfluence_nonneg G hp _ _) (siteInfluence_nonneg G hp _ _)
  · exact le_rfl

private theorem bitOscillation_sq_bound {p : ℝ} (regular : G.Regular D) (root : Fin n) :
    (∑ j ∈ Finset.range n, bitOscillation old c p root j ^ 2) ≤
      4 * (p ^ 2 * D + p ^ 4 * (D : ℝ) ^ 3) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j : Nat => bitOscillation old c p root j ^ 2)]
  let site := siteInfluence G p root
  let partner : Fin n ≃ Fin n := ⟨colorPartner old c, colorPartner old c,
    colorPartner_involutive old c, colorPartner_involutive old c⟩
  have row (j : Fin n) : bitOscillation old c p root j.val ^ 2 ≤ 2 * site j ^ 2 + 2 * site (partner j) ^ 2 := by
    unfold bitOscillation
    rw [dif_pos j.isLt]
    have eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.ext rfl
    rw [eq]
    change (site j + site (partner j)) ^ 2 ≤ _
    nlinarith only [sq_nonneg (site j - site (partner j))]
  calc
    _ ≤ ∑ j : Fin n, (2 * site j ^ 2 + 2 * site (partner j) ^ 2) := Finset.sum_le_sum (fun j _ => row j)
    _ = 4 * (∑ j : Fin n, site j ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, partner.sum_comp (fun j => site j ^ 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (siteInfluence_sq_sum G regular root) (by norm_num)

private theorem bitOscillation_sq_pos (regular : G.Regular D) (degree : 0 < D)
    {p : ℝ} (hp : 0 < p) (root : Fin n) :
    0 < ∑ j ∈ Finset.range n, bitOscillation old c p root j ^ 2 := by
  have len : 0 < (G.vertices.filter (G.adj root)).length := by
    change 0 < G.degree root
    rwa [regular root]
  have neighbor : ∃ y, G.Adj root y := by
    cases eq : (G.vertices.filter (G.adj root)) with
    | nil => simp [eq] at len
    | cons y ys =>
      have h : y ∈ G.vertices.filter (G.adj root) := by rw [eq]; exact List.mem_cons_self
      exact ⟨y, (List.mem_filter.mp h).2⟩
  obtain ⟨y, adj⟩ := neighbor
  have yp : 0 < bitOscillation old c p root y.val := by
    unfold bitOscillation
    rw [dif_pos y.isLt]
    change 0 < siteInfluence G p root y + siteInfluence G p root (colorPartner old c y)
    rw [show siteInfluence G p root y = p by rw [siteInfluence, if_pos adj]]
    exact add_pos_of_pos_of_nonneg hp (siteInfluence_nonneg G hp.le _ _)
  have lower := Finset.single_le_sum (f := fun j => bitOscillation old c p root j ^ 2)
    (fun i _ => sq_nonneg (bitOscillation old c p root i)) (Finset.mem_range.mpr y.isLt)
  exact (sq_pos_of_pos yp).trans_le lower

/-- The conditional auxiliary probability concentrates under the random
cut. The degree-zero case is excluded because its neighborhood is empty. -/
theorem auxCutMass_tail (regular : G.Regular D) (degree : 0 < D)
    (single : ∀ z, P.mass (fun ω => marked ω z) = 2 / (D : ℝ))
    (pair : ∀ x z, x ≠ z → P.mass (fun ω => marked ω x ∧ marked ω z) = (2 / (D : ℝ)) ^ 2)
    (root : Fin n) {z : ℝ} (positiveZ : 0 < z) :
    let f := auxCutMass old c P marked approved earlier root
    (RandomCut.law n).toReal.mass (fun bits => z ≤ |f bits - (RandomCut.law n).toReal.expectation f|) ≤
      2 * Real.exp (-(z ^ 2 * (D : ℝ) / 40)) := by
  let f := auxCutMass old c P marked approved earlier root
  let p : ℝ := 2 / D
  let osc := bitOscillation old c p root
  have hd : (0 : ℝ) < D := by exact_mod_cast degree
  have hp : 0 < p := by positivity
  have variancePos := bitOscillation_sq_pos old c regular degree hp root
  have changeBound (j : Fin n) (a b : Fin n → Bool) (same : ∀ y, y ≠ j → a y = b y) :
      f a ≤ f b + osc j.val := by
    have h := auxCutMass_change old c P marked approved earlier single pair root j a b same
    unfold osc bitOscillation
    rw [dif_pos j.isLt]
    have eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.ext rfl
    rw [eq]
    linarith only [le_abs_self (f a - f b), h]
  have oscUpper : (∑ j ∈ Finset.range n, osc j ^ 2) ≤ 80 / (D : ℝ) := by
    have h := bitOscillation_sq_bound old c (p := p) regular root
    calc
      _ ≤ _ := h
      _ = _ := by dsimp [p]; field_simp [hd.ne']; ring
  have bound := FiniteProbability.finite_mcdiarmid_independentTrials (fun _ => RandomCut.fairBit) n false
    f osc changeBound (fun i _ => bitOscillation_nonneg old c hp.le root i) variancePos positiveZ
  change (RandomCut.law n).toReal.mass (fun bits => z ≤ |f bits - (RandomCut.law n).toReal.expectation f|) ≤ _ at bound
  refine bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have compare := div_le_div_of_nonneg_left (a := 2 * z ^ 2) (by positivity) variancePos oscUpper
  have eq : (2 * z ^ 2) / (80 / (D : ℝ)) = z ^ 2 * (D : ℝ) / 40 := by field_simp; ring
  rw [eq] at compare
  simpa only [neg_div] using neg_le_neg compare

end Law

end

end WeakTotalColoring.VirtualAuxiliary


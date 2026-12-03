import WeakTotalColoringMathlib.RainbowLayerSequential
import WeakTotalColoringMathlib.RainbowWorkingDegree
import WeakTotalColoringMathlib.RainbowWorkingSparsification

namespace WeakTotalColoring.Rainbow.Layered

open Talagrand.NibbleConcentration
open scoped Classical
noncomputable section

universe u v w
section
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color] [Fintype Head]
variable {M : Matrix Row Color Head} {Q D : Nat}

theorem active_layer_slots_le (row : Fintype.card Row ≤ D) (color : Fintype.card Color ≤ D)
    (layers : Q ≤ D) : ((host M Q).indexed.activeSlots).length ≤ 4*D^3 := by
  have cnt := (host M Q).indexed.activeSlots_length_le 4 ((host M Q).indexed_isUniform uniform)
  have length : (host M Q).items.length = Q*Fintype.card (CellSite M) := by
    simp [host, Fintype.card_prod]
  have cells : Fintype.card (CellSite M) ≤ Fintype.card Row * Fintype.card Color := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change ((host M Q).indexed.activeSlots).length ≤ 4*D^3
  have bound : Q*Fintype.card (CellSite M) ≤ D*(D*D) :=
    Nat.mul_le_mul layers (cells.trans (Nat.mul_le_mul row color))
  exact cnt.trans (by
    change 4*(List.finRange (host M Q).items.length).length ≤ 4*D^3
    rw [List.length_finRange, length, show D^3 = D*(D*D) by ring]
    exact Nat.mul_le_mul_left _ bound)
end

def workingGamma (r D : Nat) : ℝ := (binaryGamma r (workingDegree D) : ℝ)

/-- A proper partial matrix with uniformly bounded row, column, and
head degrees has a near-perfect rainbow matching in every layer, with
no reused cells across layers. -/
theorem eventually_exists_disjoint_near_perfect (r : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {Row : Type u} {Color : Type v} {Head : Type w} [Fintype Row] [Fintype Color] [Fintype Head],
      ∀ {M : Matrix Row Color Head} {Q : Nat} [DecidableEq Head]
      (center : Rat), M.Proper →
      Fintype.card Row ≤ D → Fintype.card Color ≤ D → Q ≤ D →
      (workingDegree D : Rat) ≤ center →
      (∀ x : Row, (1-workingGamma r D/4)*(center : ℝ) ≤ (PartialMatching.rowDegree M x : ℝ)) →
      (∀ x : Row, (PartialMatching.rowDegree M x : ℝ) ≤ (1+workingGamma r D/4)*(center : ℝ)) →
      (∀ y : Color, (PartialMatching.columnDegree M y : ℝ) ≤ (1+workingGamma r D/4)*(center : ℝ)) →
      (∀ h : Head, (headCount M h : ℝ) ≤ (1+workingGamma r D/4)*(center : ℝ)) →
      (Q : ℝ) ≤ (1+workingGamma r D/4)*(center : ℝ) →
      ∃ family : Fin Q → PartialMatching M,
        (∀ ⦃i j⦄, i ≠ j → Disjoint (family i).entries (family j).entries) ∧
        ∀ j, ((Fintype.card Row - (family j).entries.card : Nat) : ℝ) ≤
          (16 : ℝ)^r*((D : ℝ)/(binaryScale D : ℝ)^r) := by
  obtain ⟨dp, _, available⟩ := eventually_binary_sequential_plan r
  obtain ⟨ds, _, sparse⟩ := eventually_working_sparsification r
  obtain ⟨D₀, pos, working⟩ := workingDegree_eventually_ge (max dp ds)
  refine ⟨D₀, pos, ?_⟩
  intro D large Row Color Head _ _ _ M Q _ center proper rows cols layers adequate lo hi colHi headHi layerHi
  let d := workingDegree D
  let γ := workingGamma r D
  let V := 12*(d : ℝ)
  let z := γ*(d : ℝ)/4
  let p := (d : Rat)/center
  have d0 : 0 < d := workingDegree_pos D
  have dR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d0
  have center0 : 0 < center := (Nat.cast_pos.mpr d0).trans_le adequate
  have centerR : 0 < (center : ℝ) := Rat.cast_pos.mpr center0
  obtain ⟨g0, g1⟩ := binary_gamma_bounds r d
  have gpos : 0 < γ := g0
  have gle : γ ≤ 1 := g1
  have p0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg d) center0.le
  have p1 : p ≤ 1 := (div_le_iff₀ center0).mpr (by simpa only [one_mul] using adequate)
  have pR : 0 ≤ (p : ℝ) := Rat.cast_nonneg.mpr p0
  have nominal : (p : ℝ)*(center : ℝ) = (d : ℝ) := by
    rw [show (p : ℝ) = (d : ℝ)/(center : ℝ) by push_cast [p]; rfl]
    exact div_mul_cancel₀ _ centerR.ne'
  have scale (a : ℝ) : (p : ℝ)*(a*(center : ℝ)) = a*(d : ℝ) := by
    rw [mul_comm a, ← mul_assoc, nominal, mul_comm]
  have bounded (s : Slot M Q) : ((host M Q).degree s : ℝ) ≤ (1+γ/4)*(center : ℝ) := by
    cases s with
    | row i x => rw [row_degree]; exact hi x
    | column i y => rw [column_degree]; exact colHi y
    | head i h => rw [head_degree]; exact headHi h
    | site e => rw [site_degree]; exact layerHi
  have upper (s : Slot M Q) : (p : ℝ)*((host M Q).degree s : ℝ) ≤ (1+γ/4)*(d : ℝ) :=
    (mul_le_mul_of_nonneg_left (bounded s) pR).trans_eq (scale _)
  have lower (x : Row) : (1-γ/4)*(d : ℝ) ≤ (p : ℝ)*(PartialMatching.rowDegree M x : ℝ) :=
    (scale _).symm.trans_le (mul_le_mul_of_nonneg_left (lo x) pR)
  have variance (s : Slot M Q) : 9*(p : ℝ)*((host M Q).degree s : ℝ) ≤ V := by
    have gd := mul_le_mul_of_nonneg_right gle dR.le
    dsimp only [V]
    linarith only [upper s, gd]
  have left : dp ≤ d := (Nat.le_max_left _ _).trans (working D large)
  have right : ds ≤ d := (Nat.le_max_right _ _).trans (working D large)
  obtain ⟨ambientLo, ambientHi⟩ := workingDegree_band (pos.trans_le large)
  obtain ⟨plan, hInit, gInit, wInit, loss⟩ := available d left D (Fintype.card Row) ambientLo ambientHi rows
  have budget := sparse d right D ambientHi
  have count : (((host M Q).indexed.activeSlots).length : ℝ) ≤ 4*(D : ℝ)^3 := by
    exact_mod_cast active_layer_slots_le (M := M) rows cols layers
  have small : (((host M Q).indexed.activeSlots).length : ℝ) *
      (2*Real.exp (-(z^2)/(2*(V+3*z)))) < 1 :=
    (mul_le_mul_of_nonneg_right count (mul_nonneg (by norm_num) (Real.exp_nonneg _))).trans_lt budget
  obtain ⟨family, disjoint, cover⟩ := exists_disjoint_partial_of_sequential_plan proper d0
    gpos.le gle p p0 p1 V z (mul_pos (by norm_num) dR) (div_pos (mul_pos gpos dR) (by norm_num))
    le_rfl upper lower variance small plan hInit gInit wInit
  exact ⟨family, disjoint, fun j => (cover j).trans (loss.trans (workingDegree_deficit_le r D))⟩

end
end WeakTotalColoring.Rainbow.Layered

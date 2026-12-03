import WeakTotalColoringMathlib.RainbowLayerGeometry
import WeakTotalColoringMathlib.RainbowReserveBudgets

namespace WeakTotalColoring.Rainbow.PaletteSampling

open scoped Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color] [Fintype Head]
variable {M M' : Matrix Row Color Head}

omit [Fintype Head] in
theorem headCount_mono [DecidableEq Head] (restricts : M'.Restricts M) (h : Head) :
    Layered.headCount M' h ≤ Layered.headCount M h := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_, cell⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, restricts _ _ h cell⟩

omit [Fintype Row] [Fintype Color] [Fintype Head] in
def liftMatching (restricts : M'.Restricts M) (P : PartialMatching M') : PartialMatching M where
  entries := P.entries
  cell e he := restricts _ _ _ (P.cell e he)
  row_inj := P.row_inj
  column_inj := P.column_inj
  head_inj := P.head_inj

/-- Complete all partial matchings from the main palette using only
the complementary reserve palette. -/
theorem complete_split_family {Q N T : Nat} (headSide : Head → Bool)
    (main : Fin Q → PartialMatching (matrixSide M headSide false))
    (disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (main i).entries (main j).entries)
    (proper : M.Proper) (rows : Fintype.card Row = N) (cols : Fintype.card Color = N) (N0 : 0 < N)
    (deficit : ∀ i, N ≤ (main i).entries.card + T)
    {d e : ℝ} (window : Window (matrixSide M headSide true) N d e)
    (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ e)
    (enough : 4096 ≤ d^4*(N : ℝ)) (noise : e ≤ d^3*(N : ℝ)/1024)
    (layers : (Q : ℝ) ≤ d^3*(N : ℝ)/1024) (deficitSize : (T : ℝ) ≤ d^3*(N : ℝ)/1024) :
    M.HasDisjointRainbowMatchings Q := by
  let reserve := matrixSide M headSide true
  let lifted := fun i => liftMatching (matrixSide_restricts M headSide false) (main i)
  let palette := Finset.univ.filter (fun h : Head => headSide h = true)
  obtain ⟨K, Kpos, margin, scale, surplus⟩ :=
    PartialMatching.reserve_family_numeric d0 d1 N0 enough noise layers deficitSize
  apply PartialMatching.exists_disjoint_family_of_typical_reserve lifted (fun i j ne => disjoint ne)
    (matrixSide_restricts M headSide true) (Matrix.proper_restricts (matrixSide_restricts M headSide true) proper)
    palette ?_ ?_ rows cols deficit d e d0 d1 e0 ?_ ?_ ?_ Kpos margin scale surplus
  · intro r c h present
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((matrixSide_cell M headSide true r c h).mp present).2⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro h old new
    obtain ⟨entry, listed, rfl⟩ := Finset.mem_image.mp old
    have Hfalse := ((matrixSide_cell M headSide false entry.row entry.column entry.head).mp
      ((main i).cell entry listed)).2
    exact Bool.noConfusion (Hfalse.symm.trans (Finset.mem_filter.mp new).2)
  · intro r
    have lower := (abs_le.mp (window.row r)).1
    change -e ≤ (PartialMatching.rowDegree reserve r : ℝ) - d*(N : ℝ) at lower
    linarith only [lower]
  · intro c
    have lower := (abs_le.mp (window.column c)).1
    change -e ≤ (PartialMatching.columnDegree reserve c : ℝ) - d*(N : ℝ) at lower
    linarith only [lower]
  · intro r s different
    have upper := (abs_le.mp (window.rowPair r s different)).2
    change (PartialMatching.rowCodegree reserve r s : ℝ) - d^2*(N : ℝ) ≤ e at upper
    linarith only [upper]

end
end WeakTotalColoring.Rainbow.PaletteSampling

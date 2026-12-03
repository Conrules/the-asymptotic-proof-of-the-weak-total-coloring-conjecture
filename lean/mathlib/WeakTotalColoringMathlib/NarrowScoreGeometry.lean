import WeakTotalColoringMathlib.NarrowScoreSelection
import Mathlib.Data.Fintype.BigOperators

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

inductive ScoreTest (B : Type w) (V : Type u) (C : Type v) where
  | blockedColor (v : V)
  | occupiedHead (v : V)
  | lightFootprint (block : B) (color : C)
  | missingFootprint (block : B)
  deriving DecidableEq

def cellScore (missing : V → C) (test : ScoreTest B V C) (cell : Cell V C) : ℕ :=
  match test with
  | .blockedColor v => if G.Adj v cell.1 then 1 else 0
  | .occupiedHead v => if ∃ h, head old cell = some h ∧ G.Adj v h then 1 else 0
  | .lightFootprint b c =>
    if cell.1 ∉ L.block b ∧ cell.2 = c then (neighbors G cell.1 ∩ L.block b).card else 0
  | .missingFootprint b =>
    if cell.1 ∉ L.block b then ((neighbors G cell.1 ∩ L.block b).filter (fun y => missing y = cell.2)).card else 0

def selectedScore (missing : V → C) (test : ScoreTest B V C) (result : L.Result old early) : ℕ :=
  ∑ j : L.Slot, L.cellScore old missing test (result.choice j)

def degreeInto (b : B) (v : V) : ℕ := (neighbors G v ∩ L.block b).card

omit [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
private theorem countWithAnchor_le (b : B) (v : V) (anchor : Cell V C → Option V)
    (inside : ∀ e ∈ L.eligible old early b, ∀ y, anchor e = some y → y ∈ L.block b)
    (bound : ∀ y, ((L.eligible old early b).filter (fun e => anchor e = some y)).card ≤ (L.narrowColors b).card) :
    ((L.eligible old early b).filter (fun e => ∃ y, anchor e = some y ∧ G.Adj v y)).card ≤
      (L.narrowColors b).card * L.degreeInto (G := G) b v := by
  let cellSet := (L.eligible old early b).filter (fun e => ∃ y, anchor e = some y ∧ G.Adj v y)
  let targets := neighbors G v ∩ L.block b
  let site (e : Cell V C) := (anchor e).getD e.1
  have hSite (e : Cell V C) (he : e ∈ cellSet) : anchor e = some (site e) := by
    obtain ⟨y,hy,_⟩ := (Finset.mem_filter.mp he).2
    simp [site,hy]
  have map (e : Cell V C) (he : e ∈ cellSet) : site e ∈ targets := by
    obtain ⟨listed,y,hy,hAdj⟩ := Finset.mem_filter.mp he
    have hx : site e = y := Option.some.inj ((hSite e he).symm.trans hy)
    rw [hx]
    exact Finset.mem_inter.mpr ⟨(mem_neighbors G _ _).mpr hAdj,inside e listed y hy⟩
  have hCount (y : V) :
      (cellSet.filter (fun e => site e = y)).card ≤ (L.narrowColors b).card := by
    apply le_trans _ (bound y)
    apply Finset.card_le_card
    intro e he
    obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hy ▸ hSite e he⟩
  calc
    cellSet.card = ∑ e ∈ cellSet, (1 : ℕ) := by simp
    _ = ∑ y ∈ targets, ∑ e ∈ cellSet.filter (fun e => site e = y), 1 :=
      (Finset.sum_fiberwise_of_maps_to map (fun _ => 1)).symm
    _ ≤ ∑ _ ∈ targets, (L.narrowColors b).card := by
      apply Finset.sum_le_sum
      intro y _
      calc
        _ = (cellSet.filter (fun e => site e = y)).card := by simp
        _ ≤ _ := hCount y
    _ = _ := by simp [targets,degreeInto,Finset.sum_const,Nat.mul_comm]

theorem sum_blockedColor_score_le (missing : V → C) (b : B) (v : V) :
    (∑ e ∈ L.eligible old early b, L.cellScore old missing (.blockedColor v) e) ≤
      (L.narrowColors b).card * L.degreeInto (G := G) b v := by
  have h := L.countWithAnchor_le old early b v (fun e => some e.1)
    (fun e he y hy =>
      Option.some.inj hy ▸ L.eligible_endpoints old he (row_mem_endpoints old e))
    (fun y => by simpa only [Option.some.injEq] using L.row_filter_card_le old early b y)
  have eq : (L.eligible old early b).filter (fun e : Cell V C => ∃ y, some e.1 = some y ∧ G.Adj v y) =
      (L.eligible old early b).filter (fun e => G.Adj v e.1) := by
    ext e
    simp
  rw [eq] at h
  unfold cellScore
  simp only
  rw [← Finset.sum_filter]
  simpa using h

theorem sum_occupiedHead_score_le (missing : V → C) (b : B) (v : V) :
    (∑ e ∈ L.eligible old early b, L.cellScore old missing (.occupiedHead v) e) ≤
      (L.narrowColors b).card * L.degreeInto (G := G) b v := by
  have h := L.countWithAnchor_le old early b v (head old)
    (fun e he y hy => L.eligible_endpoints old he ((mem_endpoints old e y).mpr (.inr hy)))
    (L.head_filter_card_le old early b)
  unfold cellScore
  simp only
  rw [← Finset.sum_filter]
  simpa using h

omit [DecidableEq B] [Fintype V] [Fintype C] in
/-- A cell's contribution to a score has the same weight at every slot
of its block. Summing over slots charges it the block's slots-to-floor ratio. -/
theorem sum_weighted_cellScore_le (cap : L.Capacity old early)
    (R : ℚ) (nonneg : 0 ≤ R) (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (missing : V → C) (test : ScoreTest B V C) :
    (∑ e ∈ L.eligibleChoices old early, L.slotCellWeight old early cap e * (L.cellScore old missing test e.2:ℚ)) ≤
      R * ∑ b, ∑ c ∈ L.eligible old early b, (L.cellScore old missing test c:ℚ) := by
  unfold eligibleChoices
  rw [Finset.sum_sigma,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  change (∑ i : Fin (L.need b), ∑ c ∈ L.eligible old early b,
    (1/(cap.minimum b:ℚ))*(L.cellScore old missing test c:ℚ)) ≤ _
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have coefficient : (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R := by
    by_cases pos : 0 < L.need b
    · exact ratio b pos
    · have eq : L.need b = 0 := by omega
      simpa [eq] using nonneg
  have h : (0:ℚ) ≤ ∑ c ∈ L.eligible old early b, (L.cellScore old missing test c:ℚ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have bound := mul_le_mul_of_nonneg_right coefficient h
  simpa only [div_eq_mul_inv,one_mul,mul_assoc] using bound

end
end WeakTotalColoring.NarrowCells.Layout

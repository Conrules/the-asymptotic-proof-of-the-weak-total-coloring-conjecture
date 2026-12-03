import WeakTotalColoringMathlib.PaletteDepthRun

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open PaletteAveraging

universe u

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (regular : G.Regular D) {groups : PaletteGroups (D+1)} {d R : ℕ}

def parentSizeAt (groups : PaletteGroups (D+1)) (d : ℕ) (a : groups.Parent d) : ℝ :=
  (groups.parentPalette d a).card

def sideSizeAt (groups : PaletteGroups (D+1)) (d : ℕ) (a : groups.Parent d) (b : Bool) : ℝ :=
  (max 1 (groups.childPalette d a b).card : ℕ)

theorem sideSizeAt_pos (a : groups.Parent d) (b : Bool) :
    0 < sideSizeAt groups d a b := by
  have h : 0 < max 1 (groups.childPalette d a b).card := Nat.zero_lt_one.trans_le (le_max_left _ _)
  unfold sideSizeAt
  exact_mod_cast h

theorem parentSizeAt_pos (a : groups.Parent d) (S : ℕ) (hS : 0 < S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) :
    0 < parentSizeAt groups d a := by
  have hn : 0 < a.val.card := Finset.card_pos.mpr (Finset.mem_filter.mp a.property).2
  have hu : 0 < groups.blockSize a.val := (Nat.mul_pos hS hn).trans_le (groups.blockSize_bounds S sizeBounds a.val).1
  unfold parentSizeAt parentPalette
  rw [groups.blockColors_card]
  exact_mod_cast hu

theorem sideSizeAt_eq_card (a : groups.Parent d) (b : Bool) (S : ℕ) (hS : 3 ≤ S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (hAct : groups.parentActive d a) :
    sideSizeAt groups d a b = ((groups.childPalette d a b).card : ℝ) := by
  have hP := (groups.active_child_quarter d S hS sizeBounds a hAct b).1
  have hc : 0 < (groups.parentPalette d a).card := by
    have h := parentSizeAt_pos a S (by omega) sizeBounds
    unfold parentSizeAt at h
    exact_mod_cast h
  have hd : 1 ≤ (groups.childPalette d a b).card := by omega
  simp [sideSizeAt, max_eq_right hd]

theorem sideSizeAt_sum (a : groups.Parent d) (S : ℕ) (hS : 3 ≤ S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (hAct : groups.parentActive d a) :
    sideSizeAt groups d a false + sideSizeAt groups d a true = parentSizeAt groups d a := by
  rw [sideSizeAt_eq_card a false S hS sizeBounds hAct, sideSizeAt_eq_card a true S hS sizeBounds hAct]
  have h := congrArg Finset.card (groups.childPalettes_union d a)
  rw [Finset.card_union_of_disjoint (groups.childPalettes_disjoint d a)] at h
  unfold parentSizeAt
  exact_mod_cast h

theorem parentSizeAt_le_four_side (a : groups.Parent d) (b : Bool) (S : ℕ) (hS : 3 ≤ S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (hAct : groups.parentActive d a) :
    parentSizeAt groups d a ≤ 4 * sideSizeAt groups d a b := by
  rw [sideSizeAt_eq_card a b S hS sizeBounds hAct]
  unfold parentSizeAt
  exact_mod_cast (groups.active_child_quarter d S hS sizeBounds a hAct b).1

namespace DepthAverages

variable (plan : DepthAverages groups d R)

theorem probability_initial_real_near (S : ℕ) (hS : 3 ≤ S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1)
    (c : Fin (D+1)) (hAct : groups.parentActive d (groups.parentOf d c)) (b : Bool) :
    |(plan.probability R b c : ℝ) - sideSizeAt groups d (groups.parentOf d c) b /
      parentSizeAt groups d (groups.parentOf d c)| ≤ 1 / (2 : ℝ)^R := by
  rw [sideSizeAt_eq_card _ _ _ hS sizeBounds hAct]
  unfold parentSizeAt
  have h := plan.probability_initial_near b c
  have h' := Rat.cast_le (K := ℝ).mpr h
  push_cast at h'
  exact h'

def normalizedLinearBefore (G : Graph V)
    (parent : V → groups.Parent d) (which : Bool) (x : V) : ℝ :=
  (∑ y ∈ sameParent G parent x, splitWeights G D which x y) / parentSizeAt groups d (parent x)

/-- The initial forecast of a linear child count differs from the
parent-normalized count by at most eight times the averaging error. -/
theorem linearForecast_initial_le_error (current : EdgeColoring G (Fin (D+1)))
    (S : ℕ) (hS : 3 ≤ S) (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1)
    (hD : 0 < D) (delta : ℝ) (nonneg : 0 ≤ delta) (roundError : 1 / (2:ℝ)^R ≤ delta)
    (which : Bool) (r : V × Bool)
    (letParent : groups.parentActive d (groups.parentOf d (current.missingColor regular r.1)))
    (rowMass : (∑ y ∈ sameParent G (parentVertex current regular (groups.parentOf d)) r.1,
      splitWeights G D which r.1 y) ≤ 2 * parentSizeAt groups d (groups.parentOf d (current.missingColor regular r.1))) :
    let parent := parentVertex current regular (groups.parentOf d)
    |plan.linearForecast regular parent (sideSizeAt groups d) current R which r -
      normalizedLinearBefore G parent which r.1| ≤ 8 * delta := by
  let parent := parentVertex current regular (groups.parentOf d)
  let side := sideSizeAt groups d (parent r.1) r.2
  let big := parentSizeAt groups d (parent r.1)
  let coeff := linearCoeff parent (sideSizeAt groups d) (splitWeights G D which) r
  have sidePos : 0 < side := sideSizeAt_pos _ _
  have bigPos : 0 < big := parentSizeAt_pos _ S (by omega) sizeBounds
  have hK : ∀ x y, 0 ≤ splitWeights G D which x y := by
    intro x y
    cases which
    · exact (codegreeWeight_unit regular hD x y).1
    · exact (adjacencyWeight_unit x y).1
  have hC (y : V) : 0 ≤ coeff y := linearCoeff_nonneg _ _ _ r y sidePos hK
  have hSum :
      normalizedLinearBefore G parent which r.1 = ∑ y ∈ G.vertices.toFinset, coeff y * (side / big) := by
    rw [← Finset.sum_mul]
    change _ = (∑ y ∈ G.vertices.toFinset, linearCoeff parent (sideSizeAt groups d) (splitWeights G D which) r y) * (side / big)
    rw [linearCoeff_sum_eq]
    let total := ∑ y ∈ sameParent G parent r.1, splitWeights G D which r.1 y
    change total / big = total / side * (side / big)
    field_simp [sidePos.ne', bigPos.ne']
  have hSumCap : (∑ y ∈ G.vertices.toFinset, coeff y) ≤ 8 := by
    change (∑ y ∈ G.vertices.toFinset, linearCoeff parent (sideSizeAt groups d) (splitWeights G D which) r y) ≤ 8
    rw [linearCoeff_sum_eq]
    apply (div_le_iff₀ sidePos).mpr
    have hSide : big ≤ 4 * side := parentSizeAt_le_four_side (parent r.1) r.2 S hS sizeBounds letParent
    exact rowMass.trans (by change 2 * big ≤ 8 * side; linarith only [hSide])
  change |plan.linearForecast regular parent (sideSizeAt groups d) current R which r -
    normalizedLinearBefore G parent which r.1| ≤ _
  rw [hSum]
  unfold linearForecast
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ y ∈ G.vertices.toFinset,
        |coeff y * (plan.probability R r.2 (current.missingColor regular y) : ℝ) - coeff y * (side/big)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ G.vertices.toFinset, coeff y * delta := by
      apply Finset.sum_le_sum
      intro y _
      change |coeff y * _ - coeff y * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hC y)]
      by_cases h : parent y = parent r.1
      · have ha : groups.parentActive d (groups.parentOf d (current.missingColor regular y)) := by
          change groups.parentActive d (parent y)
          rw [h]
          exact letParent
        have hh := plan.probability_initial_real_near S hS sizeBounds (current.missingColor regular y) ha r.2
        change |(plan.probability R r.2 (current.missingColor regular y) : ℝ) -
          sideSizeAt groups d (parent y) r.2 / parentSizeAt groups d (parent y)| ≤ _ at hh
        rw [h] at hh
        exact mul_le_mul_of_nonneg_left (hh.trans roundError) (hC y)
      · have hZero : coeff y = 0 := if_neg h
        simp [hZero]
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hSumCap nonneg

private theorem product_forecast_bound {Dsize side m delta p q : ℝ} (dPos : 0 < Dsize) (mPos : 0 < m)
    (sidePos : 0 < side) (quarter : m ≤ 4*side) (dNonneg : 0 ≤ delta)
    (pBound : p ≤ side/m+delta) (qBound : q ≤ side/m+delta) (qNonneg : 0 ≤ q) :
    1 / (Dsize * side) * (p*q) ≤ (side/m + 2*delta + 4*delta^2) / (Dsize * m) := by
  let r := side/m
  have rPos : 0 < r := div_pos sidePos mPos
  have hProd : p*q ≤ (r+delta)^2 := by
    rw [pow_two]
    exact mul_le_mul pBound qBound qNonneg (add_nonneg rPos.le dNonneg)
  have hR : 1/4 ≤ r := (le_div_iff₀ mPos).mpr (by linarith only [quarter])
  have hDiv : delta^2 / r ≤ 4*delta^2 := by
    apply (div_le_iff₀ rPos).mpr
    have h := mul_le_mul_of_nonneg_left hR (show 0 ≤ 4*delta^2 by positivity)
    linarith only [h]
  have hRatio : (r+delta)^2 / r ≤ r+2*delta+4*delta^2 := by
    calc
      _ = r+2*delta+delta^2/r := by field_simp [rPos.ne']; ring
      _ ≤ _ := by linarith only [hDiv]
  calc
    _ ≤ 1 / (Dsize * side) * (r+delta)^2 := mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = ((r+delta)^2/r) / (Dsize*m) := by unfold r; field_simp [dPos.ne', sidePos.ne', mPos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hRatio (by positivity)

/-- The initial ordered-pair forecast exceeds the parent mass by at
most forty times the averaging error. -/
theorem pairForecast_initial_le (current : EdgeColoring G (Fin (D+1)))
    (S : ℕ) (hS : 3 ≤ S) (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1)
    (hD : 0 < D) (delta : ℝ) (nonneg : 0 ≤ delta) (small : delta ≤ 1) (roundError : 1/(2:ℝ)^R ≤ delta)
    (v : V) (oldMass : parentPairMass G D (parentVertex current regular (groups.parentOf d))
      (groups.parentActive d) (parentSizeAt groups d) v ≤ 2) :
    let parent := parentVertex current regular (groups.parentOf d)
    plan.pairForecast regular parent (sideSizeAt groups d) current R v ≤
      parentPairMass G D parent (groups.parentActive d) (parentSizeAt groups d) v + 40*delta := by
  let parent := parentVertex current regular (groups.parentOf d)
  let pairs := splitPairs G parent (groups.parentActive d) v
  let children := sideSizeAt groups d
  let parents := parentSizeAt groups d
  let prob (b : Bool) (x : V) := (plan.probability R b (current.missingColor regular x) : ℝ)
  let term (p : V × V) (b : Bool) := pairCoeff D parent children (p,b) * (prob b p.1 * prob b p.2)
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hSmall : delta^2 ≤ delta := by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr small)]
  have hEach (p : V × V) (hp : p ∈ pairs) :
      (∑ b : Bool, term p b) ≤ (1+12*delta) * (1 / ((D : ℝ)*parents (parent p.1))) := by
    obtain ⟨_,_,_,hEq,hA⟩ := (mem_splitPairs parent (groups.parentActive d) v p).mp hp
    have hB : groups.parentActive d (parent p.2) := hEq ▸ hA
    let a := parent p.1
    let big := parents a
    let fraction (b : Bool) := children a b / big
    have hP : 0 < big := parentSizeAt_pos a S (by omega) sizeBounds
    have hEnd (b : Bool) : term p b ≤
        (fraction b+2*delta+4*delta^2)/((D : ℝ)*big) := by
      have hLeft := plan.probability_initial_real_near S hS sizeBounds (current.missingColor regular p.1) hA b
      have hRight := plan.probability_initial_real_near S hS sizeBounds (current.missingColor regular p.2) hB b
      change |prob b p.2 - children (parent p.2) b / parents (parent p.2)| ≤ _ at hRight
      rw [← hEq] at hRight
      have pBound : prob b p.1 ≤ fraction b + delta := by
        have h := (abs_le.mp (hLeft.trans roundError)).2
        change prob b p.1 - fraction b ≤ delta at h
        linarith only [h]
      have qBound : prob b p.2 ≤ fraction b + delta := by
        have h := (abs_le.mp (hRight.trans roundError)).2
        change prob b p.2 - fraction b ≤ delta at h
        linarith only [h]
      have qNonneg : 0 ≤ prob b p.2 := by
        unfold prob
        exact_mod_cast (plan.probability_unit R b (current.missingColor regular p.2)).1
      exact product_forecast_bound hDR hP (sideSizeAt_pos a b)
        (parentSizeAt_le_four_side a b S hS sizeBounds hA) nonneg pBound qBound qNonneg
    have hSum : fraction true + fraction false = 1 := by
      unfold fraction
      rw [← add_div]
      have h : children a false + children a true = big := sideSizeAt_sum a S hS sizeBounds hA
      rw [add_comm (children a true), h, div_self hP.ne']
    calc
      _ ≤ ∑ b : Bool, (fraction b+2*delta+4*delta^2)/((D : ℝ)*big) := Finset.sum_le_sum (fun b _ => hEnd b)
      _ = (1+4*delta+8*delta^2)/((D : ℝ)*big) := by
        rw [Fintype.sum_bool, ← add_div]
        congr 1
        linarith only [hSum]
      _ ≤ (1+12*delta)/((D : ℝ)*big) :=
        div_le_div_of_nonneg_right (by linarith only [hSmall]) (by positivity)
      _ = _ := by ring
  change (∑ q ∈ pairs ×ˢ (Finset.univ : Finset Bool), term q.1 q.2) ≤ _
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ p ∈ pairs, (1+12*delta) * (1 / ((D : ℝ)*parents (parent p.1))) :=
      Finset.sum_le_sum hEach
    _ = (1+12*delta) * parentPairMass G D parent (groups.parentActive d) parents v := by
      rw [parentPairMass, Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left oldMass (show 0 ≤ 12*delta by positivity)
      linarith only [h,nonneg]

end DepthAverages
end
end WeakTotalColoring.PaletteGroups

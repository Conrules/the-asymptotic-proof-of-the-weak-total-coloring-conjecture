import WeakTotalColoringMathlib.RainbowPrunedSide
import WeakTotalColoringMathlib.RainbowMatchingScales
import WeakTotalColoringMathlib.RainbowCompleteFamily

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection CutSampling PaletteSampling Layered Talagrand.NibbleConcentration
open scoped Classical
noncomputable section

universe u v

private theorem shapePart_card {V : Type*} [Fintype V] (vertices : List V) (nodup : vertices.Nodup)
    (covers : ∀ x, x ∈ vertices) : Fintype.card V = vertices.length := by
  have verticesEq : vertices.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun x => List.mem_toFinset.mpr (covers x))
  rw [← Finset.card_univ,← verticesEq, List.toFinset_card_of_nodup nodup]

private theorem degreeError_of_tolerance (A J D N : Nat) (enough : degreeErrorExponent A ≤ A*J)
    (upper : N ≤ D) :
    ((2*matchingTolerance D A J : Rat):ℝ)*((1/2:Rat):ℝ)*(N:ℝ) ≤ degreeError A D := by
  let ell : ℝ := binaryScale D
  have one : 1 ≤ ell := by
    dsimp only [ell]
    exact_mod_cast (show 1 ≤ binaryScale D by unfold binaryScale; omega)
  have pos : 0 < ell := zero_lt_one.trans_le one
  have denom : ell^(degreeErrorExponent A) ≤ ell^(A*J) := pow_le_pow_right₀ one enough
  calc
    _ = (N:ℝ)/ell^(A*J) := by
      rw [Rat.cast_mul,Rat.cast_ofNat, matchingTolerance_real]
      change 2*(1/ell^(A*J))*((1/2:Rat):ℝ)*(N:ℝ) = _
      push_cast
      ring
    _ ≤ (D:ℝ)/ell^(A*J) := div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < ell^(degreeErrorExponent A)) denom

/-- The proved finite matching theorem applies to both actual cut
sides after every allowed exterior deletion. -/
theorem eventually_pruned_assignment_supply (A J : Nat) (errors : degreeErrorExponent A ≤ A*J) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C] [Fintype V]
      {G : Graph V} {old : EdgeColoring G C} {data : BlockData V C} {bit : V → Bool}
      {exponent Q W L : Nat} (cut : CutInput old data bit exponent Q W L),
      cut.gamma = matchingTolerance D A J →
      cut.widerGamma = 2*matchingTolerance D A J →
      cut.p = matchingSlack D A →
      (∀ b, (D:ℝ)/10 ≤ ((data.presentation old).sideSize data.shape bit b:ℝ) ∧
        (data.presentation old).sideSize data.shape bit b ≤ D) →
      Q ≤ familyCount A D → PrunedAssignmentSupply (old := old) data bit Q W L := by
  obtain ⟨D₀,pos,chooseFamily⟩ := eventually_exists_complete_family.{u,v,u} A
  refine ⟨D₀,pos,?_⟩
  intro D large V C _ _ _ G old data bit exponent Q W L cut gamma wider slack sizes requested
  intro exterior assigned rowCap columnCap
  let P := data.presentation old
  let after := (data.matrix old).eraseExteriorConflicts exterior assigned
  have g0 : 0 ≤ cut.gamma := by
    rw [gamma]
    exact pow_nonneg (activationProbability_range D A).1.le J
  have pHalf : cut.p ≤ 1/2 := by
    rw [slack]
    unfold matchingSlack
    linarith only [(activationProbability_range D A).2]
  have pLo : 1/(1000*(binaryScale D:ℝ)^A) ≤ (cut.p:ℝ) := by
    rw [slack,matchingSlack_real,activationProbability_real]
    change 1/(1000*(binaryScale D:ℝ)^A) ≤ (1/(binaryScale D:ℝ)^A)/1000
    rw [div_div,mul_comm ((binaryScale D:ℝ)^A) 1000]
  have family (b : Bool) :
      (after.onSide (P.cutRowBit bit) cut.colorBit bit b).HasDisjointRainbowMatchings Q := by
    let side := after.onSide (P.cutRowBit bit) cut.colorBit bit b
    let shape := P.cutShape data.shape bit cut.colorBit b
    let N := P.sideSize data.shape bit b
    obtain ⟨typical,proper,bounded⟩ := pruned_side_profile cut g0 exterior assigned rowCap columnCap b
    have visibleError : (cut.widerGamma:ℝ)*((1/2:Rat):ℝ)*(N:ℝ) ≤ degreeError A D := by
      rw [wider]
      exact degreeError_of_tolerance A J D N errors (sizes b).2
    have counts := window_of_typical _ typical cut.gammaPositive.1.le (by norm_num) (by norm_num)
    have window : Window side N (1/2) (degreeError A D) := by
      norm_num at counts visibleError ⊢
      exact ⟨fun r => (counts.row r).trans visibleError,fun c => (counts.column c).trans visibleError,
        fun r s h => (counts.rowPair r s h).trans visibleError,fun c d h => (counts.columnPair c d h).trans visibleError⟩
    have rows : Fintype.card {r // P.cutRowBit bit r=b} = N :=
      (shapePart_card shape.rows shape.rows_nodup shape.mem_rows).trans typical.1
    have colors : Fintype.card {c // cut.colorBit c=b} = N :=
      (shapePart_card shape.colors shape.colors_nodup shape.mem_colors).trans typical.2.1
    have head (h : {z // bit z ≠ b}) : (headCount side h:ℝ) ≤ (1-(cut.p:ℝ))*(N:ℝ)/2 := by
      rw [headCount_eq (M := side) shape h]
      have br : (Matrix.headMultiplicity shape side h:Rat) ≤ (1-cut.p)*(1/2)*(N:Rat) := bounded h
      have cast : (Matrix.headMultiplicity shape side h:ℝ) ≤
          (((1-cut.p)*(1/2)*(N:Rat):Rat):ℝ) := by exact_mod_cast br
      push_cast at cast
      exact cast.trans_eq (by ring)
    exact chooseFamily D large cut.p proper rows colors (sizes b).1 (sizes b).2 pLo pHalf window head requested
  have paired := assignments_of_disjoint_side_matchings after (P.cutRowBit bit) cut.colorBit bit (fun _ => Q) family
  change ∃ f : Fin (min Q Q) → Assignment after.Cell (fun r : data.Row => bit r.val) bit,
    ∀ i j, i ≠ j → ∀ r, (f i).color r ≠ (f j).color r at paired
  rw [show min Q Q = Q by omega] at paired
  exact paired

end
end WeakTotalColoring.Rainbow.BlockReplay

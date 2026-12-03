import WeakTotalColoring.CleanupHeavyCaps
import WeakTotalColoringMathlib.CleanupCalibratedMeans
import WeakTotalColoringMathlib.CleanupHeavyScales
import WeakTotalColoringMathlib.CleanupHostDegree
import WeakTotalColoringMathlib.CleanupIntegerCutoffs
import WeakTotalColoringMathlib.CleanupSelection

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open scoped Classical
open ConflictCleanup RealFiniteProbability

universe u v w z

def initialConflictFactor (baseRate : ℚ) (labelBound : Nat) : ℚ :=
  10 * ((labelBound : ℚ) / baseRate + 1)

/-- Sample and clean a host whose slot degrees already lie in the narrow
initial window. The universality of the cutoff is in the original degree
D, with no bound on the number of items, slots, or tests. -/
theorem exists_cleanup_of_normalized_degrees {baseRate : ℚ} {γ δ : ℝ}
    (base0 : 0 < baseRate) (base1 : baseRate ≤ 1) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (δ0 : 0 < δ)
    (k b A a codegreeFactor dMin : Nat) (k0 : 0 < k) (b0 : 0 < b) :
    ∃ (d : Nat) (w₀ μ : ℝ) (D₀ : Nat), dMin ≤ d ∧ 0 < d ∧ 0 < w₀ ∧
      w₀ = (initialConflictFactor baseRate b : ℝ) ∧ 0 < μ ∧ 0 < D₀ ∧
      ∀ (D : Nat), D₀ ≤ D →
      ∀ {V : Type w} {S : Type u} {n : Nat} {C : Type z}
      (G : Graph V) (H : MultiHypergraph S (Fin n)) (host : LabelledConflictHost G H C)
      {Test : Type v} [DecidableEq Test] (tests : List Test), tests.Nodup → ∀ row : Test → List S,
      H.IsUniform k →
      (∀ i, (host.labels i).length ≤ b) →
      (∀ vertex, G.degree vertex ≤ D) →
      (∀ {x y}, x ≠ y → (G.codegree x y : ℝ) ≤ μ * (D : ℝ)) →
      (∀ s, (1 - γ / 100) * (baseRate : ℝ) * (D : ℝ) ≤ (H.degree s : ℝ) ∧
        (H.degree s : ℝ) ≤ (1 + γ / 100) * (baseRate : ℝ) * (D : ℝ)) →
      (∀ s t, s ≠ t → (H.codegree s t : ℝ) ≤ (codegreeFactor : ℝ) * (μ * (D : ℝ) + 1)) →
      (∀ t ∈ tests, (row t).length ≤ A * D) →
      (∀ t ∈ tests, (row t).Nodup) →
      (∀ s, (testsAtSlot tests row s).length ≤ D ^ a) →
      ∃ sampled : ConflictCleanup H, sampled.conflict = host.conflict ∧
        sampled.degreeLimit = ⌊(1 + γ / 2) * (d : ℝ)⌋₊ ∧
        sampled.conflictLimit = ⌊w₀ * (d : ℝ)⌋₊ ∧ sampled.mixedLimit = 2 ∧
        ∀ t ∈ tests, lowSlotCount H (row t) ⌈(1 - γ / 2) * (d : ℝ)⌉₊ sampled.kept ≤
          ⌊2 * δ * (D : ℝ)⌋₊ + ⌊2 * δ * (D : ℝ)⌋₊ * k := by
  let base : ℝ := (baseRate : ℝ)
  have baseR0 : 0 < base := by
    change (0 : ℝ) < (baseRate : ℝ)
    exact_mod_cast base0
  have baseR1 : base ≤ 1 := by
    change (baseRate : ℝ) ≤ 1
    exact_mod_cast base1
  let F : ℝ := 2 * (A : ℝ)
  have F0 : 0 ≤ F := by dsimp [F]; positivity
  let minimum := max dMin ⌈(6 : ℝ) / γ⌉₊
  obtain ⟨d, d0, dLarge, θ, θ0, θ1, smallLow, smallHigh⟩ :=
    exists_cleanup_parameter_margins (A := (A : ℝ)) (F := F) (b := (b : ℝ))
      (by positivity) F0 (by positivity) baseR0 γ0 δ0 k minimum
  have dR : 0 < (d : ℝ) := by exact_mod_cast d0
  have gammaMargin : 6 ≤ γ * (d : ℝ) := by
    have atLeast : ⌈(6 : ℝ) / γ⌉₊ ≤ d := (Nat.le_max_right _ _).trans dLarge
    have value : (6 : ℝ) / γ ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast atLeast)
    exact ((div_le_iff₀ γ0).mp value).trans_eq (mul_comm _ _)
  let U : ℝ := (d : ℝ) / base
  have U0 : 0 < U := div_pos dR baseR0
  let w₀ : ℝ := 10 * ((b : ℝ) / base + 1)
  have w0 : 0 < w₀ := by dsimp [w₀]; positivity
  have wExact : w₀ = (initialConflictFactor baseRate b : ℝ) := by simp [w₀, base, initialConflictFactor]
  let rowFactor := max 2 b
  obtain ⟨μHeavy, μ0, heavyCap, heavySlotCap, heavyGate, _, heavyScales⟩ :=
    exists_heavy_cutoff_scales θ0 b k rowFactor b0
  let μ : ℝ := min μHeavy (θ / (2 * ((codegreeFactor : ℝ) + 1)))
  have μPositive : 0 < μ := lt_min μ0 (by positivity)
  let hi := ⌊(1 + γ / 2) * (d : ℝ)⌋₊
  let lo := ⌈(1 - γ / 2) * (d : ℝ)⌉₊
  let conflictLimit := ⌊w₀ * (d : ℝ)⌋₊
  let R : ℝ := ((max 4 (max (hi + 2) (max (conflictLimit + 2) (2 + 2))) : Nat) : ℝ)
  let C₀ : ℝ := 1 + 2 * (k : ℝ) + (b : ℝ) + (heavyCap : ℝ) + (k : ℝ) * (heavyCap : ℝ) +
    2 * (heavySlotCap : ℝ)
  obtain ⟨selectionGate, selection0, selection⟩ :=
    exists_retained_host_at_large_degree.{u,v} (C := C₀) (U := U) (R := R) F0
      (by dsimp [C₀]; positivity) U0.le (by dsimp [R]; positivity) δ0 k a k0
  let heavyCombined : ℝ := ((heavyCap + k * heavyCap : Nat) : ℝ)
  obtain ⟨extraGate, extra⟩ := exists_nat_gt
    (max U (max (2 * (codegreeFactor : ℝ) / θ) (2 * F * U * heavyCombined * U / δ)))
  let D₀ := max (max selectionGate heavyGate) extraGate
  have D₀0 : 0 < D₀ := Nat.lt_of_lt_of_le selection0 ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))
  refine ⟨d, w₀, μ, D₀, (Nat.le_max_left _ _).trans dLarge, d0, w0, wExact, μPositive, D₀0, ?_⟩
  intro D Dlarge V S n C G H host Test _ tests nodup row uniform labels degrees graphCodegree
    slotDegrees hostCodegree rowSizes rowsDistinct multiplicity
  have toSelection : selectionGate ≤ D := (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans Dlarge)
  have toHeavy : heavyGate ≤ D := (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans Dlarge)
  have DR0 : 0 < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le D₀0 Dlarge)
  have DR1 : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_lt_of_le D₀0 Dlarge)
  have extraR : max U (max (2 * (codegreeFactor : ℝ) / θ)
      (2 * F * U * heavyCombined * U / δ)) ≤ (D : ℝ) := by
    exact extra.le.trans (by exact_mod_cast (Nat.le_max_right _ _).trans Dlarge)
  have roomP : U ≤ (D : ℝ) := (le_max_left _ _).trans extraR
  have roomCodegree : 2 * (codegreeFactor : ℝ) / θ ≤ (D : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans extraR)
  have roomRisk : 2 * F * U * heavyCombined * U / δ ≤ (D : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans extraR)
  let p : ℚ := (d : ℚ) / baseRate / (D : ℚ)
  have pEq : (p : ℝ) = U / (D : ℝ) := by simp [p, U, base]
  have p0 : 0 < p := by
    have h : (0 : ℝ) < (p : ℝ) := by rw [pEq]; exact div_pos U0 DR0
    exact_mod_cast h
  have p1 : p ≤ 1 := by
    have h : (p : ℝ) ≤ 1 := by rw [pEq]; exact (div_le_one DR0).mpr roomP
    exact_mod_cast h
  let upper := ⌊θ * (D : ℝ)⌋₊
  let T := ⌊θ * (D : ℝ) / (2 * (b : ℝ))⌋₊
  let B := ⌊μHeavy * (D : ℝ)⌋₊
  obtain ⟨T0, heavyCut, smallCodegree, heavyCapacity, slotCapacity, upperLe⟩ := heavyScales D toHeavy
  let slotCap := ⌊(1 + γ / 100) * base * (D : ℝ)⌋₊
  have slotBound : ∀ s, H.degree s ≤ slotCap := fun s => Nat.le_floor (slotDegrees s).2
  have slotR : (slotCap : ℝ) ≤ (1 + γ / 100) * base * (D : ℝ) :=
    Nat.floor_le (by positivity)
  have slotDouble : slotCap ≤ 2 * D := by
    have baseLe : (1 + γ / 100) * base ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left baseR1 (show 0 ≤ 1 + γ / 100 by positivity)
      linarith only [h, γ1]
    exact_mod_cast slotR.trans (mul_le_mul_of_nonneg_right baseLe DR0.le)
  let c : ConflictCleanup H := ⟨host.conflict, fun _ => false, hi, conflictLimit, upper, 2⟩
  have conflicts : ∀ i, (H.items.filter (host.conflict.adjacent i)).length ≤ b * D :=
    host.conflictDegree_le labels degrees
  have spread : ∀ {x y}, x ≠ y → G.codegree x y ≤ B := by
    intro x y different
    apply Nat.le_floor
    exact (graphCodegree different).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) DR0.le)
  have heavy := host.cleanup_heavy_caps c rfl labels @spread
    (fun s => (slotBound s).trans (slotDouble.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))))
    (fun i => (conflicts i).trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
    T0 heavyCut smallCodegree heavyCapacity
  have heavySlots := c.heavy_slots_length_le uniform conflicts slotCapacity
  have heavyAt : ∀ i s, (heavyAtSlot c i s).length ≤ heavyCap := by
    intro i s
    apply Nat.le_trans _ (heavy.1 s)
    apply List.Nodup.length_le_of_subset (H.items_nodup.filter _)
    intro j listed
    obtain ⟨hj, mark⟩ := List.mem_filter.mp listed
    have condition : j ≠ i ∧ c.HeavyFor j s := of_decide_eq_true mark
    exact List.mem_filter.mpr ⟨hj, decide_eq_true condition.2⟩
  have hostCodegScale : (codegreeFactor : ℝ) * (μ * (D : ℝ) + 1) ≤ θ * (D : ℝ) := by
    have first : (codegreeFactor : ℝ) * μ ≤ θ / 2 := by
      have step := mul_le_mul_of_nonneg_left (min_le_right μHeavy (θ / (2 * ((codegreeFactor : ℝ) + 1))))
        (Nat.cast_nonneg codegreeFactor)
      refine step.trans ?_
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [θ0.le]
    have second := (div_le_iff₀ θ0).mp roomCodegree
    have move := mul_le_mul_of_nonneg_right first DR0.le
    linarith only [move, second]
  have hostDegreeCodegree : ∀ s t, s ≠ t → H.codegree s t ≤ upper :=
    fun s t different => Nat.le_floor ((hostCodegree s t different).trans hostCodegScale)
  let hostCap := 1 + k * slotCap + b * D + heavyCap + k * heavyCap + heavySlotCap * slotCap
  have nearby : ∀ i, (c.staticNeighbors i).card ≤ hostCap :=
    fun i => c.staticNeighbors_card_le uniform slotBound conflicts heavy.2 heavy.1 heavySlots i
  have staticScale : (hostCap : ℝ) ≤ C₀ * (D : ℝ) := by
    have lift : (slotCap : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast slotDouble
    have scaled1 := mul_le_mul_of_nonneg_left lift (Nat.cast_nonneg (α := ℝ) k)
    have scaled2 := mul_le_mul_of_nonneg_left lift (Nat.cast_nonneg (α := ℝ) heavySlotCap)
    have constants : 1 + (heavyCap : ℝ) + (k : ℝ) * (heavyCap : ℝ) ≤
        (1 + (heavyCap : ℝ) + (k : ℝ) * (heavyCap : ℝ)) * (D : ℝ) :=
      le_mul_of_one_le_right (by positivity) DR1
    dsimp [hostCap, C₀]
    push_cast
    linarith only [scaled1, scaled2, constants]
  have rootsScale : ((A * D * slotCap : Nat) : ℝ) ≤ F * (D : ℝ) ^ 2 := by
    have first : A * D * slotCap ≤ A * D * (2 * D) := Nat.mul_le_mul_left _ slotDouble
    have cast : ((A * D * slotCap : Nat) : ℝ) ≤ ((A * D * (2 * D) : Nat) : ℝ) := by
      exact_mod_cast first
    refine cast.trans_eq ?_
    dsimp [F]
    push_cast
    ring
  have meanSlotUpper : (slotCap : ℝ) * (p : ℝ) ≤ (1 + γ / 100) * (d : ℝ) := by
    have pR : 0 ≤ (p : ℝ) := by exact_mod_cast p0.le
    refine (mul_le_mul_of_nonneg_right slotR pR).trans_eq ?_
    rw [pEq]
    dsimp [U]
    field_simp
  obtain ⟨loLe, hiGe⟩ := cleanup_slot_cutoffs γ0.le γ1 d gammaMargin
  have conflictCut : 3 * (b : ℝ) * U + (d : ℝ) ≤ ((conflictLimit + 1 : Nat) : ℝ) := by
    have threshold := (Nat.lt_floor_add_one (w₀ * (d : ℝ))).le
    have wide : 3 * (b : ℝ) * U + (d : ℝ) ≤ w₀ * (d : ℝ) := by
      have eq : w₀ * (d : ℝ) = 10 * ((b : ℝ) * U + (d : ℝ)) := by
        dsimp [w₀, U]
        ring
      rw [eq]
      have nonneg : 0 ≤ (b : ℝ) * U := by positivity
      linarith only [nonneg, dR.le]
    push_cast
    exact wide.trans threshold
  let risk := markingRisk c (p : ℝ) (γ / 12) 1 k slotCap (b * D) heavyCap heavyCap upper
  have risk0 : 0 ≤ risk := by
    dsimp [risk, markingRisk]
    have h : 0 ≤ (p : ℝ) := by exact_mod_cast p0.le
    positivity
  have riskScaled := markingRisk_le_at_scales (k := k) (slotCap := slotCap) (conflictCap := b * D)
    (partnerCap := heavyCap) (heavyItemCap := heavyCap) (codegreeCap := upper)
    (D := (D : ℝ)) (d := (d : ℝ)) (b := (b : ℝ)) c DR0
    (by exact_mod_cast p0.le) U0.le (by positivity) θ0.le γ0.le γ1 dR.le pEq.le
    meanSlotUpper hiGe (by simp) conflictCut upperLe upperLe
  have budget : F * U * risk ≤ δ := by
    have heavySmall : F * U * (heavyCombined * (U / (D : ℝ))) ≤ δ / 4 * 2 := by
      have ample := (div_le_iff₀ δ0).mp roomRisk
      calc
        _ = (F * U * heavyCombined * U) / (D : ℝ) := by ring
        _ ≤ _ := (div_le_iff₀ DR0).mpr (by linarith only [ample])
    have scaled := mul_le_mul_of_nonneg_left riskScaled (mul_nonneg F0 U0.le)
    change F * U * risk ≤ _
    linarith only [heavySmall, scaled, smallHigh]
  have conflictDeg (i : Fin n) : c.conflictDegree (fun _ => true) i ≤ b * D := by
    change (H.items.filter fun j => true && host.conflict.adjacent i j).length ≤ _
    simpa only [Bool.true_and] using conflicts i
  have cond (i : Fin n) : (rootPosterior p p0 p1 i).mass (fun bits => c.Marks bits i) ≤ risk :=
    conditional_marked_mass_le c p0 p1 i uniform slotBound conflictDeg (heavy.2 i)
      (fun s _ => heavyAt i s) (show 2 ≤ c.mixedLimit from le_rfl) hostDegreeCodegree
      (by positivity) (by norm_num)
  have markMean (t : Test) (listed : t ∈ tests) :
      (realLaw n p p0.le p1).expectation (c.markedCount (rowItems H (row t)).toFinset) ≤
        δ * (D : ℝ) := by
    have listCount : ((rowItems H (row t)).toFinset.card : ℝ) ≤ F * (D : ℝ) ^ 2 := by
      refine le_trans ?_ rootsScale
      exact_mod_cast (List.toFinset_card_le _).trans
        ((rowItems_length_le (row t) slotCap slotBound).trans (Nat.mul_le_mul_right _ (rowSizes t listed)))
    exact markedCount_expectation_le_of_scaled_risk c _ DR0 F0 risk0 p0 p1 pEq.le
      listCount (fun i _ => cond i) budget
  have lowMean (t : Test) (listed : t ∈ tests) :
      (realLaw n p p0.le p1).expectation (fun bits => (lowSlotCount H (row t) lo bits : ℝ)) ≤
        δ * (D : ℝ) := by
    have rowReal : ((row t).length : ℝ) ≤ (A : ℝ) * (D : ℝ) := by exact_mod_cast rowSizes t listed
    refine lowSlotCount_expectation_le_of_initial_slack H (row t) lo DR0.le γ0.le γ1 dR.le p0.le p1
      rowReal ?_ loLe (smallLow.trans (by linarith only [δ0]))
    intro s _
    have pR : 0 ≤ (p : ℝ) := by exact_mod_cast p0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (slotDegrees s).1 pR)
    rw [pEq]
    dsimp [U, base]
    field_simp
    exact le_rfl
  let maxLoss := ⌊2 * δ * (D : ℝ)⌋₊
  have cut : 2 * δ * (D : ℝ) < (maxLoss : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨bits, selects⟩ := selection D toSelection c tests nodup row
    (threshold := lo) (markCap := maxLoss) (lowCap := maxLoss) uniform slotBound rowSizes rowsDistinct
    multiplicity nearby staticScale rootsScale (le_refl _) (le_refl _) cut cut p p0.le p1 pEq.le markMean lowMean
  exact ⟨{c with sampled := bits}, rfl, rfl, rfl, rfl, selects⟩

end
end WeakTotalColoring.CleanupSampling

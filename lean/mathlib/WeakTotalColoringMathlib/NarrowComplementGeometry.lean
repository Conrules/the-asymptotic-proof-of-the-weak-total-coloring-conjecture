import WeakTotalColoringMathlib.ComplementNarrowScales
import WeakTotalColoringMathlib.NarrowHandoff

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} [DecidableEq B] [Fintype B]
variable {n D : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
variable (blocks : B → Finset (Fin n)) (pairs : B → Finset (Fin n×Fin n))
variable (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
variable (sparse : Finset (Fin n)) (missing : Fin n → Fin (D+1))

theorem narrowGeometry_of_pairing (regular : G.Regular D) (width d K Kmiss Cmax : Nat)
    (sparseOutside : ∀ x ∈ sparse, ∀ b, x ∉ blocks b)
    (pairsValid : ∀ b, Valid G (blocks b) (pairs b))
    (useMaximum : ∀ b, D+1-((blocks b).card-(pairs b).card) <
      (narrowColors old (blocks b) (pairs b) width).card → maximum G (blocks b) (pairs b))
    (densityPositive : 0 < d)
    (density : ∀ b, (d:ℝ) ≤ (3/5:ℝ)*(((blocks b).card-3*(pairs b).card:Nat):ℝ))
    (slack : ∀ b, 2*((width:ℝ)+4*((narrowColors old (blocks b) (pairs b) width).card:ℝ)) ≤
      (3/5:ℝ)*(((blocks b).card-3*(pairs b).card:Nat):ℝ))
    (colorBound : ∀ b, (narrowColors old (blocks b) (pairs b) width).card ≤ Cmax)
    (exterior : ∀ b, D+1+(pairs b).card ≤ (blocks b).card+K)
    (missingCount : ∀ x c, ((neighbors G x).filter (fun y => missing y=c)).card ≤ Kmiss)
    (pairBudget : 16*(K:ℝ)*(2/(d:ℝ)) ≤ 1/8) :
    (activeNarrowLayout old blocks pairs width (D+1) apart).NarrowGeometry old sparse missing
      (fun _ => width) d K Kmiss (Cmax*width) Cmax := by
  let L := activeNarrowLayout old blocks pairs width (D+1) apart
  let L₀ := narrowLayout old blocks pairs width (D+1) apart
  let grid (b : B) := rawCells old (blocks b) (goodRows G (blocks b) (pairs b))
    (narrowColors old (blocks b) (pairs b) width)
  have raw (b : B) : L.raw old b = if 0 < L.need b then grid b else ∅ :=
    activeNarrowLayout_raw old blocks pairs width (D+1) apart b
  have maximumActive (b : B) (active : 0 < L.need b) : maximum G (blocks b) (pairs b) := by
    apply useMaximum
    exact Nat.sub_pos_iff_lt.mp active
  have area (b : B) (active : 0 < L.need b) :
      ((blocks b).card-3*(pairs b).card)*(L.need b) ≤ (L.raw old b).card := by
    rw [raw b,if_pos active]
    have asGrid := good_narrow_cells_lb regular old (blocks b) (pairs b)
      (maximumActive b active) (narrowColors old (blocks b) (pairs b) width)
    have pairCard := Finset.card_le_card (used_subset (pairsValid b))
    rw [used_card (pairsValid b)] at pairCard
    have omissionEq : D+1+(pairs b).card-(blocks b).card=L.omissionCount b := by
      change _ = D+1-((blocks b).card-(pairs b).card)
      omega
    dsimp only at asGrid
    rw [omissionEq] at asGrid
    exact asGrid
  have areaReal (b : B) (active : 0 < L.need b) :
      (((blocks b).card-3*(pairs b).card:Nat):ℝ)*(L.need b:ℝ) ≤ ((L.raw old b).card:ℝ) := by
    exact_mod_cast area b active
  refine {
    sparse_outside := sparseOutside
    degree := fun x => (regular x).le
    density_positive := densityPositive
    raw_density := ?_
    raw_slack := ?_
    raw_count := ?_
    column_count := ?_
    color_count := colorBound
    exterior := ?_
    missing_count := missingCount
    pair_budget := pairBudget }
  · intro b active
    have h := mul_le_mul_of_nonneg_right (density b) (Nat.cast_nonneg (L.need b))
    have counts := areaReal b active
    nlinarith only [h,counts]
  · intro b active
    have h := mul_le_mul_of_nonneg_right (slack b) (Nat.cast_nonneg (L.need b))
    have counts := areaReal b active
    change 2*(L.need b:ℝ)*((width:ℝ)+4*((narrowColors old (blocks b) (pairs b) width).card:ℝ)) ≤
      (3/5:ℝ)*((L.raw old b).card:ℝ)
    nlinarith only [h,counts]
  · intro b
    rw [raw b]
    by_cases active : 0 < L.need b
    · rw [if_pos active]
      exact (narrowRaw_card_le old (blocks b) (pairs b) width).trans (Nat.mul_le_mul_right _ (colorBound b))
    · simp [active]
  · intro b c
    rw [raw b]
    by_cases active : 0 < L.need b
    · rw [if_pos active]
      exact narrowRaw_fiber_card_le old (blocks b) (pairs b) width c
    · simp [active]
  · intro b x hx
    by_cases active : 0 < L.need b
    · have hx' : x ∈ goodRows G (blocks b) (pairs b) := by
        change x ∈ (if 0 < L₀.need b then L₀.goodRows b else ∅) at hx
        have pos : 0 < L₀.need b := active
        rwa [if_pos pos] at hx
      have h := goodRow_exterior_le G (blocks b) (pairs b) regular (maximumActive b active) hx'
      have bound := exterior b
      change (neighbors G x \ blocks b).card ≤ K
      omega
    · change x ∈ (if 0 < L₀.need b then L₀.goodRows b else ∅) at hx
      have no : ¬0 < L₀.need b := active
      simp [no] at hx

/-- The complement geometry supplies the density, capacity, and
exterior-degree inputs required by the narrow-selection handoff. -/
theorem eventually_narrow_handoff_geometry (scale A width C : Nat)
    (Apos : 0 < A) (widthPos : 0 < width) (scales : 4*A+width ≤ scale) :
    ∃ threshold : Nat, 0 < threshold ∧ ∀ D ≥ threshold,
      ∀ {n : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
      {I : Type u} [DecidableEq I] [Fintype I]
      (blocks : I → Finset (Fin n))
      (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
      (sparse : Finset (Fin n)) (missing : Fin n → Fin (D+1)) (Kmiss : Nat),
      let r := dyadicDegreeRoot D scale
      let gap := C*r^(scale-4*A)
      let target := r^(scale-2*A)
      let cap := r^(scale-A)
      let cutoff := r^(scale-width)
      G.Regular D →
      (∀ x ∈ sparse, ∀ b, x ∉ blocks b) →
      (∀ b, D+1 ≤ (blocks b).card+gap) →
      (∀ b, (blocks b).card ≤ D+1+gap) →
      (∀ b, (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤ C*r^(2*scale-4*A)) →
      (∀ x c, ((neighbors G x).filter (fun y => missing y=c)).card ≤ Kmiss) →
      ∃ pairs : I → Finset (Fin n×Fin n),
        (∀ b, Valid G (blocks b) (pairs b)) ∧
        (∀ b, highExterior G (blocks b) cap ⊆ used (pairs b)) ∧
        (∀ b e, e ∈ pairs b → e.1 ∉ highExterior G (blocks b) cap ∨ e.2 ∉ highExterior G (blocks b) cap) ∧
        (∀ b, (blocks b).card ≤ (pairs b).card+D+1 ∧ (pairs b).card ≤ target) ∧
        (∀ b, (activeNarrowLayout old blocks pairs cutoff (D+1) apart).need b ≤ 8*C*r^(scale-4*A-width)) ∧
        (activeNarrowLayout old blocks pairs cutoff (D+1) apart).NarrowGeometry old sparse missing
          (fun _ => cutoff) (D/4) (gap+target) Kmiss ((4*C*r^(scale-4*A))*cutoff) (4*C*r^(scale-4*A)) := by
  have scalePos : 0 < scale := by omega
  obtain ⟨d₁,_,select⟩ := eventually_narrow_geometry.{0} scale A width C Apos widthPos scales
  obtain ⟨d₂,_,power⟩ := eventually_dyadicDegreeRoot_ge scale (max 2560 (512*C)) scalePos
  refine ⟨max 20 (max d₁ d₂),by omega,?_⟩
  intro D big n G old I _ _ blocks apart sparse missing Kmiss
  let r := dyadicDegreeRoot D scale
  let gap := C*r^(scale-4*A)
  let target := r^(scale-2*A)
  let cap := r^(scale-A)
  let cutoff := r^(scale-width)
  let Cmax := 4*C*r^(scale-4*A)
  dsimp only
  intro regular outside close size boundary missingCount
  have d20 : 20 ≤ D := (le_max_left _ _).trans big
  have later : max d₁ d₂ ≤ D := (le_max_right _ _).trans big
  have rPos : 0 < r := dyadicDegreeRoot_pos D scale
  have enough : max 2560 (512*C) ≤ r := power D ((le_max_right _ _).trans later)
  have rLarge : 2560 ≤ r := (le_max_left _ _).trans enough
  have rC : 512*C ≤ r := (le_max_right _ _).trans enough
  have base : r^scale ≤ D := (dyadicDegreeRoot_power_bounds (by omega : 0 < D) scalePos).1
  have selected (b : I) := select D ((le_max_left _ _).trans later) (blocks b) old
    regular (close b) (size b) (boundary b)
  let pairs (b : I) := (selected b).choose
  have facts (b : I) := (selected b).choose_spec
  have valid (b : I) : Valid G (blocks b) (pairs b) := (facts b).1
  have capPairs (b : I) : (pairs b).card ≤ target := (facts b).2.2.2.2.1
  have narrowCap (b : I) : (narrowColors old (blocks b) (pairs b) cutoff).card ≤ Cmax :=
    (facts b).2.2.2.2.2.1
  have gapTarget : gap ≤ target :=
    scaled_dyadic_power_le rPos (by omega : C ≤ r) (by omega : scale-4*A < scale-2*A)
  have targetSmall : 2560*target ≤ D :=
    (scaled_dyadic_power_le rPos rLarge (by omega : scale-2*A < scale)).trans base
  have rowBudget (b : I) : D+1+(pairs b).card ≤ (blocks b).card+(gap+target) := by
    have h : D+1 ≤ (blocks b).card+gap := close b
    have small : (pairs b).card ≤ target := capPairs b
    omega
  have halfRows (b : I) : D ≤ 2*((blocks b).card-3*(pairs b).card) := by
    have h : D+1 ≤ (blocks b).card+gap := close b
    have small := capPairs b
    omega
  have smallWidth : 32*cutoff ≤ D :=
    (scaled_dyadic_power_le rPos (by omega : 32 ≤ r) (by omega : scale-width < scale)).trans base
  have few : 128*Cmax ≤ D := by
    change 128*(4*C*r^(scale-4*A)) ≤ D
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact (scaled_dyadic_power_le rPos rC (by omega : scale-4*A < scale)).trans base
  have dPos : 0 < D/4 := by omega
  have density (b : I) : ((D/4:Nat):ℝ) ≤ (3/5:ℝ)*(((blocks b).card-3*(pairs b).card:Nat):ℝ) := by
    have lower : (D:ℝ) ≤ 2*(((blocks b).card-3*(pairs b).card:Nat):ℝ) := by exact_mod_cast halfRows b
    have upper : 4*((D/4:Nat):ℝ) ≤ (D:ℝ) := by exact_mod_cast (show 4*(D/4) ≤ D by omega)
    linarith only [lower,upper,Nat.cast_nonneg (α := ℝ) (D/4)]
  have slack (b : I) : 2*((cutoff:ℝ)+4*((narrowColors old (blocks b) (pairs b) cutoff).card:ℝ)) ≤
      (3/5:ℝ)*(((blocks b).card-3*(pairs b).card:Nat):ℝ) := by
    have lower : (D:ℝ) ≤ 2*(((blocks b).card-3*(pairs b).card:Nat):ℝ) := by exact_mod_cast halfRows b
    have width : 32*(cutoff:ℝ) ≤ D := by exact_mod_cast smallWidth
    have count : 128*((narrowColors old (blocks b) (pairs b) cutoff).card:ℝ) ≤ D := by
      exact_mod_cast (Nat.mul_le_mul_left 128 (narrowCap b)).trans few
    linarith only [lower,width,count,Nat.cast_nonneg (α := ℝ) D]
  have pairBudget : 16*((gap+target:Nat):ℝ)*(2/((D/4:Nat):ℝ)) ≤ 1/8 := by
    have limit : 256*(gap+target) ≤ D/4 := by omega
    have limitReal : 256*((gap+target:Nat):ℝ) ≤ ((D/4:Nat):ℝ) := by exact_mod_cast limit
    have pos : 0 < ((D/4:Nat):ℝ) := by exact_mod_cast dPos
    rw [show 16*((gap+target:Nat):ℝ)*(2/((D/4:Nat):ℝ)) =
      (32*((gap+target:Nat):ℝ))/((D/4:Nat):ℝ) by ring]
    exact (div_le_iff₀ pos).mpr (by linarith only [limitReal])
  refine ⟨pairs,valid,fun b => (facts b).2.1,fun b => (facts b).2.2.1,?_,?_,?_⟩
  · intro b
    exact ⟨by simpa only [Nat.add_assoc] using (facts b).2.2.2.1,capPairs b⟩
  · intro b
    exact (facts b).2.2.2.2.2.2.2
  · exact narrowGeometry_of_pairing old blocks pairs apart sparse missing regular cutoff (D/4) (gap+target)
      Kmiss Cmax outside valid (fun b => (facts b).2.2.2.2.2.2.1) dPos density slack narrowCap rowBudget
      missingCount pairBudget

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

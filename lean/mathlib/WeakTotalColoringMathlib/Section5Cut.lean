import WeakTotalColoringMathlib.Section5CutLayout

namespace WeakTotalColoring.ColorCut

open FiniteProbability
open scoped Classical

noncomputable section

universe u

variable {n D : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (tag : Fin n → Tag)

def graphRelations (G : Graph (Fin n)) : Nibble.Relations (Fin n) where
  intersects := Eq
  conflicts := G.Adj
  intersects_refl := fun _ => rfl
  intersects_symm := Eq.symm
  conflicts_symm := G.adj_symm

def closedCutNeighbors (G : Graph (Fin n)) (v : Fin n) : List (Fin n) :=
  v :: cutNeighbors G v

theorem mem_closedCutNeighbors (G : Graph (Fin n)) (v x : Fin n) :
    x ∈ closedCutNeighbors G v ↔ (graphRelations G).Neighbor v x := by
  rw [closedCutNeighbors, List.mem_cons, mem_cutNeighbors]
  unfold Nibble.Relations.Neighbor graphRelations
  exact or_congr eq_comm Iff.rfl

def cutBad (z : ℚ) (t : CutTest n D Tag) (bits : Fin n → Bool) : Bool :=
  match t.2 with
  | none => starDeviation t.1 (cutMissingEnds old regular t.1) z bits
  | some (piece, none) => starDeviation t.1 (cutSubset G tag t.1 piece) z bits
  | some (piece, some c) => countDeviation (testedSites old c (cutSubset G tag t.1 piece)) z bits

theorem cutBad_local (z : ℚ) (t : CutTest n D Tag) :
    FiniteProbability.DependsOn (cutBad old regular tag z t) (fun x => (graphRelations G).Within 2 t.1 x) := by
  rcases t with ⟨v, _ | ⟨piece, _ | c⟩⟩
  · intro a b same
    apply starDeviation_depends
    rintro j (rfl | jMem)
    · exact same _ ((graphRelations G).within_self 2 _)
    · exact same _ ((graphRelations G).within_two ((graphRelations G).neighbor_refl _) (.inr
        (cutMissingEnds_adj old regular v j jMem)))
  · intro a b same
    apply starDeviation_depends
    rintro j (rfl | jMem)
    · exact same _ ((graphRelations G).within_self 2 _)
    · exact same _ ((graphRelations G).within_two ((graphRelations G).neighbor_refl _) (.inr
        ((mem_cutNeighbors G v j).mp ((cutSubset_sublist tag v piece).subset jMem))))
  · intro a b same
    apply countDeviation_depends
    rintro i ⟨s, hSite, rfl | rfl⟩
    · have mem : s.vertex ∈ cutSubset G tag v piece := by
        have row := List.mem_map_of_mem (f := Site.vertex) hSite
        rw [testedSites_vertices] at row
        exact (List.mem_filter.mp row).1
      have edge := (mem_cutNeighbors G v s.vertex).mp ((cutSubset_sublist tag v piece).subset mem)
      exact same _ ((graphRelations G).within_two ((graphRelations G).neighbor_refl _) (.inr edge))
    · have mem : s.vertex ∈ cutSubset G tag v piece := by
        have row := List.mem_map_of_mem (f := Site.vertex) hSite
        rw [testedSites_vertices] at row
        exact (List.mem_filter.mp row).1
      have edge := (mem_cutNeighbors G v s.vertex).mp ((cutSubset_sublist tag v piece).subset mem)
      exact same _ ((graphRelations G).within_two (.inr edge) (.inr s.cell.choose))

private theorem cast_countDeviation_mass_uniform {c : Fin (D + 1)} (sites : List (Site old c))
    (nd : (sites.map Site.vertex).Nodup) (length_le : sites.length ≤ D)
    {z : ℚ} (positiveZ : 0 < z) :
    ((RandomCut.law n).mass (countDeviation sites z) : ℝ) ≤ 2 * Real.exp (-(z : ℝ) ^ 2 / (4 * D)) := by
  by_cases empty : sites = []
  · subst sites
    have eq : countDeviation ([] : List (Site old c)) z = fun _ => false := by
      funext bits
      simp [countDeviation, eligibleCount, not_le.mpr positiveZ]
    rw [eq, mass_const]
    simp only [Bool.false_eq_true, if_false, Rat.cast_zero]
    positivity
  have len : 0 < sites.length := List.length_pos_iff.mpr empty
  have bound := countDeviation_mass_cast_le sites nd len positiveZ
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity : 0 < 4 * (sites.length : ℝ))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast length_le) (by norm_num)))

theorem cutBad_mass_le (K : Nat) (positiveK : 0 < K) (positiveD : 0 < D)
    (missingBound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    {z : ℚ} (positiveZ : 0 < z) (t : CutTest n D Tag) :
    ((RandomCut.law n).mass (cutBad old regular tag z t) : ℝ) ≤
      2 * Real.exp (-(z : ℝ) ^ 2 / (4 * (D : ℝ) * (K : ℝ) ^ 2)) := by
  have kOne : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt positiveK
  have kSq : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ kOne
  have d : 0 < (D : ℝ) := by exact_mod_cast positiveD
  have more : 4 * (D : ℝ) ≤ 4 * (D : ℝ) * (K : ℝ) ^ 2 := by nlinarith
  have starCmp (k : Nat) (hk : 0 < k) (hkK : k ≤ K) :
      2 * Real.exp (-(2 * (z : ℝ) ^ 2 / ((D : ℝ) * (k : ℝ) ^ 2))) ≤
        2 * Real.exp (-(z : ℝ) ^ 2 / (4 * (D : ℝ) * (K : ℝ) ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    have sqle : (k : ℝ)^2 ≤ (K : ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkK) 2
    have denom : (D : ℝ) * (k : ℝ) ^ 2 ≤ 4 * (D : ℝ) * (K : ℝ) ^ 2 := by nlinarith
    have pos : 0 < (D : ℝ) * (k : ℝ) ^ 2 := by positivity
    exact (div_le_div_of_nonneg_left (sq_nonneg _) pos denom).trans
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (z : ℝ)]) pos.le)
  rcases t with ⟨v, _ | ⟨piece, _ | c⟩⟩
  · apply (starDeviation_mass_cast_le v (cutMissingEnds old regular v) K D
      (cutMissingEnds_length_le old regular v) positiveK
      (cutMissingEnds_count_le old regular K missingBound v) positiveZ).trans
    exact starCmp K positiveK le_rfl
  · have mult (x : Fin n) : ((cutSubset G tag v piece).filter (fun a => decide (a = x))).length ≤ 1 := by
      change _ ≤ ([x] : List (Fin n)).length
      apply ((cutSubset_nodup tag v piece).filter _).length_le_of_subset
      intro y hy
      exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hy).2)
    apply (starDeviation_mass_cast_le v (cutSubset G tag v piece) 1 D
      (cutSubset_length_le regular tag v piece) (by decide) mult positiveZ).trans
    exact starCmp 1 (by decide) (Nat.succ_le_of_lt positiveK)
  · let sites := testedSites old c (cutSubset G tag v piece)
    have siteSublist : (sites.map Site.vertex).Sublist (cutSubset G tag v piece) := by
      rw [testedSites_vertices]
      exact List.filter_sublist
    have siteLen : sites.length ≤ D := by
      have count := siteSublist.length_le
      rw [List.length_map] at count
      exact count.trans (cutSubset_length_le regular tag v piece)
    apply (cast_countDeviation_mass_uniform old sites (siteSublist.nodup
      (cutSubset_nodup tag v piece)) siteLen positiveZ).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) more)

/-- An upper bound for the degree of the dependency graph of the cut tests. -/
def cutDepDegree (D : Nat) : Nat :=
  (D + 1) ^ 4 * (1 + (D + 1) * (D + 2))

private theorem exists_cut_events_good (K : Nat) (positiveK : 0 < K) (positiveD : 0 < D)
    (missingBound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    {z p : ℚ} (positiveZ : 0 < z)
    (small : 4 * p * ((cutDepDegree D : ℚ) + 1) ≤ 1)
    (tail : 2 * Real.exp (-(z : ℝ) ^ 2 / (4 * (D : ℝ) * (K : ℝ) ^ 2)) ≤ (p : ℝ)) :
    ∃ bits : Fin n → Bool, ∀ t ∈ section5Tests G D tag, cutBad old regular tag z t bits = false := by
  classical
  let tests := section5Tests G D tag
  let nearby := Nibble.possibleDependentTests (closedCutNeighbors G) (testsAt G D tag) 2
  let adj := fun t u => decide (u ≠ t ∧ u ∈ nearby [t.1])
  have degree (t : CutTest n D Tag) (_ : t ∈ tests) : (tests.filter (adj t)).length ≤ cutDepDegree D := by
    have len := Nibble.dependent_tests_length_le (closedCutNeighbors G) (testsAt G D tag)
      (D + 1) (1 + (D + 1) * (D + 2)) (fun v => by
        rw [closedCutNeighbors, List.length_cons, show (cutNeighbors G v).length = D from regular v])
      (testsAt_length regular tag) 2 [t.1]
    have bound : (nearby [t.1]).length ≤ cutDepDegree D := by simpa [nearby, cutDepDegree] using len
    apply Nat.le_trans _ bound
    apply (List.filter_sublist.nodup (section5Tests_nodup tag)).length_le_of_subset
    intro u hu
    exact (of_decide_eq_true (List.mem_filter.mp hu).2 : u ≠ t ∧ u ∈ nearby [t.1]).2
  have away (t : CutTest n D Tag) (_ : t ∈ tests) (u : CutTest n D Tag) (hu : u ∈ tests)
      (different : u ≠ t) (notAdjacent : adj t u = false) (x : Fin n)
      (tx : (graphRelations G).Within 2 t.1 x) : ¬ (graphRelations G).Within 2 u.1 x := by
    intro ux
    have path := (graphRelations G).within_join tx ((graphRelations G).within_symm ux)
    have inBall : u.1 ∈ Nibble.ballList (closedCutNeighbors G) 4 t.1 :=
      (Nibble.mem_ballList_iff (graphRelations G) (closedCutNeighbors G)
        (mem_closedCutNeighbors G) _ _ _).mpr path
    have member : u ∈ nearby [t.1] := List.mem_flatMap.mpr
      ⟨t.1, List.mem_cons_self, List.mem_flatMap.mpr ⟨u.1, inBall, mem_testsAt_of_mem_section5Tests tag hu⟩⟩
    exact of_decide_eq_false notAdjacent ⟨different, member⟩
  have bound (t : CutTest n D Tag) (_ : t ∈ tests) : (RandomCut.law n).mass (cutBad old regular tag z t) ≤ p := by
    have real := (cutBad_mass_le old regular tag K positiveK positiveD missingBound positiveZ t).trans tail
    exact_mod_cast real
  exact exists_avoiding_of_bounded_local_dependencies (fun _ : Fin n => RandomCut.fairBit)
    (cutBad old regular tag z) tests adj (fun t x => (graphRelations G).Within 2 t.1 x) p (cutDepDegree D)
    (section5Tests_nodup tag) small degree (fun t _ => cutBad_local old regular tag z t) away bound


private theorem abs_sub_half_lt_of_lost {count used lost total K : Nat} {z : ℚ}
    (parts : used + lost = total) (lostBound : lost ≤ K)
    (close : |(count : ℚ) - (used : ℚ) / 2| < z) :
    |(count : ℚ) - (total : ℚ) / 2| < z + (K : ℚ) / 2 := by
  have sum : (used : ℚ) + (lost : ℚ) = total := by exact_mod_cast parts
  have lostUpper : (lost : ℚ) ≤ K := by exact_mod_cast lostBound
  have lost0 : (0 : ℚ) ≤ lost := by positivity
  have half : |(used : ℚ) / 2 - (total : ℚ) / 2| ≤ (K : ℚ) / 2 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact (abs_sub_le (count : ℚ) ((used : ℚ) / 2) ((total : ℚ) / 2)).trans_lt
    (add_lt_add_of_lt_of_le close half)

/-- The simultaneous crossing, fixed-color, and missing-color cut estimates. -/
def Section5CutGood (K : Nat) (z : ℚ) (bits : Fin n → Bool) : Prop :=
    (∀ v piece,
        |(starCount v (cutSubset G tag v piece) bits : ℚ) -
          ((cutSubset G tag v piece).length : ℚ) / 2| < z) ∧
      (∀ v piece c,
        |(eligibleCount (testedSites old c (cutSubset G tag v piece)) bits : ℚ) -
          ((cutSubset G tag v piece).length : ℚ) / 2| < z + (K : ℚ) / 2) ∧
      (∀ v,
        |(((cutNeighbors G v).filter (fun x => decide (∃ y, old.HeadCell v (old.missingColor regular x) y ∧
          bits v ≠ bits y))).length : ℚ) - (D : ℚ) / 2| < z + (K : ℚ) / 2)

theorem section5CutGood_of_avoiding (K : Nat)
    (missingBound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    {z : ℚ} (positiveZ : 0 < z) (bits : Fin n → Bool)
    (good : ∀ t ∈ section5Tests G D tag, cutBad old regular tag z t bits = false) :
    Section5CutGood old regular tag K z bits := by
  classical
  have either (v : Fin n) (piece : Option Tag) :
      cutSubset G tag v piece = [] ∨ (∀ s, piece = some s → s ∈ (cutNeighbors G v).map tag) := by
    by_cases h : ∀ s, piece = some s → s ∈ (cutNeighbors G v).map tag
    · exact .inr h
    · push Not at h
      obtain ⟨s, rfl, absent⟩ := h
      exact .inl (cutSubset_eq_nil_of_absent tag v s absent)
  unfold Section5CutGood
  refine ⟨?_, ?_, ?_⟩
  · intro v piece
    rcases either v piece with empty | present
    · rw [empty]
      simpa [starCount] using positiveZ
    · have event := good (v, some (piece, none)) (regularTest_mem tag v piece none present)
      exact lt_of_not_ge (of_decide_eq_false event)
  · intro v piece c
    rcases either v piece with empty | present
    · rw [empty]
      have up : 0 < z + (K : ℚ) / 2 := lt_of_lt_of_le positiveZ (by linarith [Nat.cast_nonneg (α := ℚ) K])
      simpa [testedSites, eligibleCount] using up
    · have event := good (v, some (piece, some c)) (regularTest_mem tag v piece (some c) present)
      apply abs_sub_half_lt_of_lost (testedSites_length_add_missing old regular _ c)
        ((cutMissingSites_le_of_sublist old regular (cutSubset_sublist tag v piece) c).trans (missingBound v c))
      exact lt_of_not_ge (of_decide_eq_false event)
  · intro v
    rw [← starCount_cutMissingEnds_eq]
    have event := good (v, none) (missingTest_mem tag v)
    apply abs_sub_half_lt_of_lost (cutMissingEnds_length_add_missing old regular v)
      (missingBound v (old.missingColor regular v))
    exact lt_of_not_ge (of_decide_eq_false event)

/-- The three simultaneous cut estimates in Section 5. Each block and the sparse
set can be represented by a tag. The relative error uses the center's actual
neighborhood intersection, even when it is empty. -/
theorem exists_section5_cut (K : Nat) (positiveK : 0 < K) (positiveD : 0 < D)
    (missingBound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    {z p : ℚ} (positiveZ : 0 < z)
    (small : 4 * p * ((cutDepDegree D : ℚ) + 1) ≤ 1)
    (tail : 2 * Real.exp (-(z : ℝ) ^ 2 / (4 * (D : ℝ) * (K : ℝ) ^ 2)) ≤ (p : ℝ)) :
    ∃ bits : Fin n → Bool, Section5CutGood old regular tag K z bits := by
  obtain ⟨bits, good⟩ := exists_cut_events_good old regular tag K positiveK positiveD
    missingBound positiveZ small tail
  exact ⟨bits, section5CutGood_of_avoiding old regular tag K missingBound positiveZ bits good⟩

end

end WeakTotalColoring.ColorCut


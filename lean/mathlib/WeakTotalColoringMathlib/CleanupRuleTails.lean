import WeakTotalColoring.CleanupHigherSampling
import WeakTotalColoringMathlib.CleanupConcentration
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability Talagrand

universe u

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

def realLaw (n : Nat) (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    RealFiniteProbability (Fin n → Bool) :=
  bernoulliTrials (fun _ : Fin n => (p : ℝ))
    (fun _ => by exact_mod_cast p0) (fun _ => by exact_mod_cast p1)

theorem expectation_realLaw (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (n : Nat)
    (f : (Fin n → Bool) → ℝ) :
    (realLaw n p p0 p1).expectation f = (law n p p0 p1).toReal.expectation f := by
  induction n with
  | zero =>
    simp [realLaw, bernoulliTrials, independentTrials, law, FiniteProbability.independentTrials]
  | succ n ih =>
    unfold realLaw bernoulliTrials law
    rw [expectation_independentTrials_succ, FiniteProbability.expectation_toReal_independentTrials_succ]
    have tail (a : Bool) :
        (independentTrials (fun _ : Fin n => bernoulli (p : ℝ) (by exact_mod_cast p0)
          (by exact_mod_cast p1))).expectation (fun bits => f (Fin.cases a bits)) =
          (FiniteProbability.independentTrials
            (fun _ : Fin n => FiniteProbability.bernoulli p p0 p1)).toReal.expectation
              (fun bits => f (Fin.cases a bits)) :=
      ih _
    simp_rw [tail]
    rw [FiniteProbability.expectation_toReal_bernoulli]
    simp only [expectation, bernoulli, weightedSum, add_zero]
    ring

theorem mass_realLaw (p : ℚ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (n : Nat)
    (event : (Fin n → Bool) → Prop) :
    (realLaw n p p0 p1).mass event = ((law n p p0 p1).mass (fun bits => decide (event bits)) : ℝ) := by
  rw [← FiniteProbability.mass_toReal]
  unfold RealFiniteProbability.mass
  rw [expectation_realLaw]
  simp

private theorem expectation_sum {Ω : Type u} (P : RealFiniteProbability Ω)
    (roots : Finset (Fin n)) (f : Fin n → Ω → ℝ) :
    P.expectation (fun x => ∑ i ∈ roots, f i x) = ∑ i ∈ roots, P.expectation (f i) := by
  induction roots using Finset.induction_on with
  | empty => simp
  | @insert i xs away ih => simp only [Finset.sum_insert away, expectation_add, ih]

theorem markedCount_expectation_eq (d : ConflictCleanup H) (roots : Finset (Fin n))
    (P : RealFiniteProbability (Fin n → Bool)) :
    P.expectation (d.markedCount roots) = ∑ i ∈ roots, P.mass (fun bits => d.Marks bits i) := by
  have eq : d.markedCount roots = fun bits => ∑ i ∈ roots, if d.Marks bits i then (1 : ℝ) else 0 := by
    funext bits
    rw [← Finset.sum_filter]
    change (((roots.filter fun i => d.Marks bits i).card : ℝ)) = _
    simp
  rw [eq, expectation_sum]
  rfl

/-- Count each item using its conditional marking probability and its
probability of being sampled. This avoids charging items with multiple
reasons for deletion more than once. -/
theorem markedCount_expectation_le (d : ConflictCleanup H) (roots : Finset (Fin n))
    {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (risk : Fin n → ℝ)
    (conditional : ∀ i ∈ roots,
      (((law n p p0.le p1).condition (fun bits => bits i) (root_sample_pos p0 p1 i)).mass
        (fun bits => decide (d.Marks bits i)) : ℝ) ≤ risk i) :
    (realLaw n p p0.le p1).expectation (d.markedCount roots) ≤
      (p : ℝ) * ∑ i ∈ roots, risk i := by
  let P := law n p p0.le p1
  have hcalc (i : Fin n) : (realLaw n p p0.le p1).mass (fun bits => d.Marks bits i) =
      (p : ℝ) * ((P.condition (fun bits => bits i) (root_sample_pos p0 p1 i)).mass
        (fun bits => decide (d.Marks bits i)) : ℝ) := by
    have eventEq : (fun bits => bits i && decide (d.Marks bits i)) = fun bits => decide (d.Marks bits i) := by
      funext bits
      cases h : bits i <;> simp [ConflictCleanup.Marks, h]
    rw [mass_realLaw, FiniteProbability.mass_condition, eventEq, root_sample_mass, Rat.cast_div]
    have pR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p0
    field_simp [pR.ne']
    rfl
  rw [markedCount_expectation_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i inRoots
  rw [hcalc]
  exact mul_le_mul_of_nonneg_left (conditional i inRoots) (by exact_mod_cast p0.le)

def rootPosterior (p : ℚ) (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n) :
    RealFiniteProbability (Fin n → Bool) :=
  ((law n p p0.le p1).condition (fun bits => bits root) (root_sample_pos p0 p1 root)).toReal

theorem rootPosterior_samples_root {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n) :
    (rootPosterior p p0 p1 root).AlmostSure (fun bits => bits root = true) := by
  unfold rootPosterior
  rw [FiniteProbability.almostSure_toReal]
  intro row listed _
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp listed
  exact (List.mem_filter.mp hs).2

theorem posterior_count_mass_eq {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n)
    (tests : Finset (Fin n)) (away : root ∉ tests) (t : ℝ) :
    (rootPosterior p p0 p1 root).mass (fun bits => t ≤ sampledCount tests bits) =
      (realLaw n p p0.le p1).mass (fun bits => t ≤ sampledCount tests bits) := by
  let event : (Fin n → Bool) → Bool := fun bits => decide (t ≤ sampledCount tests bits)
  have depends : FiniteProbability.DependsOn event (fun i => i ≠ root) := by
    intro x y hx
    have eq : tests.filter (fun j => x j = true) = tests.filter (fun j => y j = true) := by
      apply Finset.filter_congr
      intro j hj
      rw [hx j (fun he => away (he ▸ hj))]
    change decide (t ≤ (((tests.filter fun j => x j = true).card : ℕ) : ℝ)) =
      decide (t ≤ (((tests.filter fun j => y j = true).card : ℕ) : ℝ))
    rw [eq]
  have eventEq : (fun bits => t ≤ sampledCount tests bits) = fun bits => event bits = true := by
    funext bits
    simp [event]
  rw [eventEq, rootPosterior, FiniteProbability.mass_toReal]
  rw [mass_condition_root_of_depends p0 p1 root event depends]
  rw [mass_realLaw]
  simp [event]

private theorem sampledCount_as_length (row : List (Fin n)) (nodup : row.Nodup)
    (bits : Fin n → Bool) :
    sampledCount row.toFinset bits = ((row.filter bits).length : ℝ) := by
  unfold sampledCount
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (nodup.filter _)]

private theorem rootPosterior_mass_mono {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n)
    {a b : (Fin n → Bool) → Prop}
    (imp : ∀ bits, bits root = true → a bits → b bits) :
    (rootPosterior p p0 p1 root).mass a ≤ (rootPosterior p p0 p1 root).mass b := by
  unfold RealFiniteProbability.mass
  apply (rootPosterior p p0 p1 root).expectation_mono_of_almostSure
  intro row listed positive
  by_cases ha : a row.1
  · simp [ha, imp row.1 (rootPosterior_samples_root p0 p1 root row listed positive) ha]
  · by_cases hb : b row.1 <;> simp [ha, hb]

private theorem posterior_count_tail {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n)
    (tests : Finset (Fin n)) (away : root ∉ tests) {hostCap : Nat} (cap : tests.card ≤ hostCap)
    {rate : ℝ} (rateNonneg : 0 ≤ rate) (t : ℝ) :
    (rootPosterior p p0 p1 root).mass (fun bits => t ≤ sampledCount tests bits) ≤
      Real.exp ((hostCap : ℝ) * (p : ℝ) * (Real.exp rate - 1) - rate * t) := by
  rw [posterior_count_mass_eq p0 p1 root tests away]
  unfold realLaw
  refine (sampledCount_upper_tail _ _ _ tests rate t rateNonneg).trans ?_
  apply Real.exp_le_exp.mpr
  have meanLe : (∑ _ ∈ tests, (p : ℝ)) ≤ (hostCap : ℝ) * (p : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by exact_mod_cast p0.le)
  have factorNonneg : 0 ≤ Real.exp rate - 1 := by
    simpa using (Real.exp_le_exp.mpr rateNonneg)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right meanLe factorNonneg) _

def degreeOverflow (d : ConflictCleanup H) (root : Fin n) (bits : Fin n → Bool) : Prop :=
  ∃ s, H.contains root s = true ∧ d.degreeLimit < ConflictCleanup.slotDegree (H := H) bits s

def conflictOverflow (d : ConflictCleanup H) (root : Fin n) (bits : Fin n → Bool) : Prop :=
  d.conflictLimit < d.conflictDegree bits root

/-- The sampled root is removed from the trial count at an incident slot.
It accounts for the shift from the strict integer overflow to a weak
inequality at the integer cutoff. -/
theorem conditional_degreeOverflow_mass_le (d : ConflictCleanup H) {p : ℚ}
    (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n) {k hostCap : Nat}
    (uniform : H.IsUniform k) (hostBound : ∀ s, H.degree s ≤ hostCap)
    {rate : ℝ} (rateNonneg : 0 ≤ rate) :
    (rootPosterior p p0 p1 root).mass (degreeOverflow d root) ≤
      (k : ℝ) * Real.exp ((hostCap : ℝ) * (p : ℝ) * (Real.exp rate - 1) - rate * d.degreeLimit) := by
  let Q := rootPosterior p p0 p1 root
  let slots := (H.slots.filter (H.contains root)).toFinset
  let event := fun s bits => d.degreeLimit < ConflictCleanup.slotDegree (H := H) bits s
  have repr : degreeOverflow d root = fun bits => ∃ s ∈ slots, event s bits := by
    funext bits
    simp [degreeOverflow, slots, H.mem_slots, event]
  have each (s : S) (listed : s ∈ slots) : Q.mass (event s) ≤
      Real.exp ((hostCap : ℝ) * (p : ℝ) * (Real.exp rate - 1) - rate * d.degreeLimit) := by
    let items := (H.incident s).toFinset
    let others := items.erase root
    have away : root ∉ others := Finset.notMem_erase _ _
    have contains := (List.mem_filter.mp (List.mem_toFinset.mp listed)).2
    have belongs : root ∈ items := List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨H.mem_items root, contains⟩)
    have testCount : others.card ≤ hostCap :=
      (Finset.card_erase_le).trans ((List.toFinset_card_le _).trans (hostBound s))
    have within : Q.mass (event s) ≤ Q.mass (fun bits => (d.degreeLimit : ℝ) ≤ sampledCount others bits) := by
      apply rootPosterior_mass_mono
      intro bits sampled excess
      have allEq : sampledCount items bits = (ConflictCleanup.slotDegree (H := H) bits s : ℝ) := by
        change sampledCount (H.incident s).toFinset bits = _
        rw [sampledCount_as_length (H.incident s) (H.items_nodup.filter _) bits]
        simp only [MultiHypergraph.incident, List.filter_filter]
        rfl
      have remainder : items.filter (fun j => bits j = true) =
          insert root (others.filter fun j => bits j = true) := by
        ext j
        by_cases eq : j = root
        · subst j; simp [belongs, sampled]
        · simp [others, eq]
      have cardEq : sampledCount items bits = 1 + sampledCount others bits := by
        unfold sampledCount
        rw [remainder, Finset.card_insert_of_notMem (fun h => away (Finset.mem_filter.mp h).1)]
        push_cast
        ring
      have integer : (d.degreeLimit : ℝ) + 1 ≤ (ConflictCleanup.slotDegree (H := H) bits s : ℝ) := by
        exact_mod_cast (show d.degreeLimit + 1 ≤ ConflictCleanup.slotDegree (H := H) bits s from excess)
      linarith
    exact within.trans (posterior_count_tail p0 p1 root others away testCount rateNonneg _)
  rw [repr]
  calc
    _ ≤ ∑ s ∈ slots, Q.mass (event s) := Q.mass_exists_finset_le slots event
    _ ≤ ∑ _ ∈ slots, _ := Finset.sum_le_sum each
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have c : slots.card = k :=
        (List.toFinset_card_of_nodup (H.slots_nodup.filter _)).trans (uniform root)
      rw [c]

/-- A conflict row omits the root because conflicts are irreflexive. -/
theorem conditional_conflictOverflow_mass_le (d : ConflictCleanup H) {p : ℚ}
    (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n) {hostCap : Nat}
    (hostBound : (H.items.filter (d.conflict.adjacent root)).length ≤ hostCap)
    {rate : ℝ} (rateNonneg : 0 ≤ rate) :
    (rootPosterior p p0 p1 root).mass (conflictOverflow d root) ≤
      Real.exp ((hostCap : ℝ) * (p : ℝ) * (Real.exp rate - 1) - rate * (d.conflictLimit + 1 : ℕ)) := by
  let row := H.items.filter (d.conflict.adjacent root)
  let Q := rootPosterior p p0 p1 root
  have away : root ∉ row.toFinset := by simp [row, d.conflict.irreflexive]
  apply le_trans _ (posterior_count_tail p0 p1 root row.toFinset away
    ((List.toFinset_card_le _).trans hostBound) rateNonneg (d.conflictLimit + 1 : ℕ))
  apply Q.mass_mono_of_event_imp
  intro bits h
  rw [sampledCount_as_length row (H.items_nodup.filter _) bits]
  change d.conflictLimit + 1 ≤
    (H.items.filter fun i => bits i && d.conflict.adjacent root i).length at h
  exact_mod_cast (show d.conflictLimit + 1 ≤ (row.filter bits).length by
    simpa only [row, List.filter_filter] using h)

private theorem marks_imp_six_events (d : ConflictCleanup H) {root : Fin n} {bits : Fin n → Bool}
    (marked : d.Marks bits root) :
    degreeOverflow d root bits ∨ conflictOverflow d root bits ∨ ruleThree d root bits = true ∨
    ruleFour d root bits = true ∨ ruleFive d root bits = true ∨ ruleSix H root bits = true := by
  obtain ⟨sampled, reason⟩ := marked
  cases reason with
  | @degree s atSlot excess => exact .inl ⟨s, atSlot, excess⟩
  | conflict excess => exact .inr (.inl excess)
  | @partners j jSampled partners =>
    have inPartners : j ∈ heavyPartners d root :=
      List.mem_filter.mpr ⟨H.mem_items j, decide_eq_true partners⟩
    refine .inr (.inr (.inl ?_))
    exact Bool.and_eq_true_iff.mpr ⟨sampled, List.any_eq_true.mpr
      ⟨j, List.mem_append_left _ inPartners, jSampled⟩⟩
  | @heavyOther j s ne jSampled atSlot heavy =>
    have inRow : j ∈ heavyAtSlot d root s :=
      List.mem_filter.mpr ⟨H.mem_items j, decide_eq_true ⟨ne, heavy⟩⟩
    refine .inr (.inr (.inl ?_))
    exact Bool.and_eq_true_iff.mpr ⟨sampled, List.any_eq_true.mpr ⟨j,
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨s, List.mem_filter.mpr ⟨H.mem_slots s, atSlot⟩, inRow⟩), jSampled⟩⟩
  | @mixed s light excess =>
    exact .inr (.inr (.inr (.inl (Bool.and_eq_true_iff.mpr
      ⟨sampled, decide_eq_true ⟨s, light, excess⟩⟩))))
  | @shortCycle m pos cycle lower upper isCycle all light rooted =>
    exact .inr (.inr (.inr (.inr (.inl (Bool.and_eq_true_iff.mpr
      ⟨sampled, decide_eq_true ⟨m, pos, cycle, lower, upper, isCycle, all, light, rooted⟩⟩)))))
  | @codegree s t ne atS atT excess =>
    exact .inr (.inr (.inr (.inr (.inr (Bool.and_eq_true_iff.mpr
      ⟨sampled, decide_eq_true ⟨s, t, ne, atS, atT, excess⟩⟩)))))

def markingRisk (d : ConflictCleanup H) (p degreeRate conflictRate : ℝ)
    (k slotCap conflictCap partnerCap heavyItemCap codegreeCap : Nat) : ℝ :=
  (k : ℝ) * Real.exp ((slotCap : ℝ) * p * (Real.exp degreeRate - 1) - degreeRate * d.degreeLimit) +
  Real.exp ((conflictCap : ℝ) * p * (Real.exp conflictRate - 1) -
    conflictRate * (d.conflictLimit + 1 : ℕ)) +
  ((partnerCap + k * heavyItemCap : Nat) : ℝ) * p +
  ((d.heavyLimit * (k * conflictCap) : Nat) : ℝ) * p ^ 2 +
  ((conflictCap * d.heavyLimit : Nat) : ℝ) * p ^ 2 +
  ((conflictCap * (conflictCap * d.heavyLimit) : Nat) : ℝ) * p ^ 3 +
  ((k * (k - 1) / 2 : Nat) : ℝ) * (((codegreeCap : ℝ) * p) * ((codegreeCap : ℝ) * p) / 2)

/-- A single item is charged to at most the sum of the six conditional
deletion probabilities. All six terms are explicit. -/
theorem conditional_marked_mass_le (d : ConflictCleanup H) {p : ℚ}
    (p0 : 0 < p) (p1 : p ≤ 1) (root : Fin n)
    {k slotCap conflictCap partnerCap heavyItemCap codegreeCap : Nat}
    (uniform : H.IsUniform k) (slotBound : ∀ s, H.degree s ≤ slotCap)
    (conflictBound : ∀ i, d.conflictDegree (fun _ => true) i ≤ conflictCap)
    (partnerBound : (heavyPartners d root).length ≤ partnerCap)
    (heavyBound : ∀ s, H.contains root s = true → (heavyAtSlot d root s).length ≤ heavyItemCap)
    (mixed : 2 ≤ d.mixedLimit) (codegree : ∀ s t, s ≠ t → H.codegree s t ≤ codegreeCap)
    {degreeRate conflictRate : ℝ} (degreeRate0 : 0 ≤ degreeRate) (conflictRate0 : 0 ≤ conflictRate) :
    (rootPosterior p p0 p1 root).mass (fun bits => d.Marks bits root) ≤
      markingRisk d (p : ℝ) degreeRate conflictRate k slotCap conflictCap partnerCap heavyItemCap codegreeCap := by
  let Q := rootPosterior p p0 p1 root
  let A := degreeOverflow d root
  let B := conflictOverflow d root
  let C := fun bits => ruleThree d root bits = true
  let D := fun bits => ruleFour d root bits = true
  let E := fun bits => ruleFive d root bits = true
  let F := fun bits => ruleSix H root bits = true
  have covered : Q.mass (fun bits => d.Marks bits root) ≤
      Q.mass (fun bits => A bits ∨ B bits ∨ C bits ∨ D bits ∨ E bits ∨ F bits) :=
    Q.mass_mono_of_event_imp (fun _ mark => marks_imp_six_events d mark)
  have a := conditional_degreeOverflow_mass_le d p0 p1 root uniform slotBound degreeRate0
  have row : (H.items.filter (d.conflict.adjacent root)).length ≤ conflictCap :=
    (conflictNeighbors_length d root).trans_le (conflictBound root)
  have b := conditional_conflictOverflow_mass_le d p0 p1 root row conflictRate0
  have c : Q.mass C ≤ ((partnerCap + k * heavyItemCap : Nat) : ℝ) * (p : ℝ) := by
    dsimp [Q, C, rootPosterior]
    rw [FiniteProbability.mass_toReal]
    exact_mod_cast conditional_ruleThree_mass_le d p0 p1 root uniform partnerBound heavyBound
  have e4 : Q.mass D ≤ ((d.heavyLimit * (k * conflictCap) : Nat) : ℝ) * (p : ℝ) ^ 2 := by
    dsimp [Q, D, rootPosterior]
    rw [FiniteProbability.mass_toReal]
    exact_mod_cast conditional_ruleFour_mass_le d p0 p1 root uniform mixed (conflictBound root)
  have e5 : Q.mass E ≤ ((conflictCap * d.heavyLimit : Nat) : ℝ) * (p : ℝ) ^ 2 +
      ((conflictCap * (conflictCap * d.heavyLimit) : Nat) : ℝ) * (p : ℝ) ^ 3 := by
    dsimp [Q, E, rootPosterior]
    rw [FiniteProbability.mass_toReal]
    exact_mod_cast conditional_ruleFive_mass_le d p0 p1 root conflictCap conflictBound
  have e6 : Q.mass F ≤ ((k * (k - 1) / 2 : Nat) : ℝ) *
      (((codegreeCap : ℝ) * (p : ℝ)) * ((codegreeCap : ℝ) * (p : ℝ)) / 2) := by
    dsimp [Q, F, rootPosterior]
    rw [FiniteProbability.mass_toReal]
    exact_mod_cast conditional_ruleSix_uniform_mass_le H p0 p1 root uniform codegree
  change Q.mass A ≤ _ at a
  change Q.mass B ≤ _ at b
  have u1 := Q.mass_or_le A (fun bits => B bits ∨ C bits ∨ D bits ∨ E bits ∨ F bits)
  have u2 := Q.mass_or_le B (fun bits => C bits ∨ D bits ∨ E bits ∨ F bits)
  have u3 := Q.mass_or_le C (fun bits => D bits ∨ E bits ∨ F bits)
  have u4 := Q.mass_or_le D (fun bits => E bits ∨ F bits)
  have u5 := Q.mass_or_le E F
  change Q.mass (fun bits => d.Marks bits root) ≤ _
  unfold markingRisk
  linarith only [covered, a, b, c, e4, e5, e6, u1, u2, u3, u4, u5]

theorem markedCount_expectation_le_uniform (d : ConflictCleanup H) (roots : Finset (Fin n))
    {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) {risk : ℝ}
    (conditional : ∀ i ∈ roots, (rootPosterior p p0 p1 i).mass (fun bits => d.Marks bits i) ≤ risk) :
    (realLaw n p p0.le p1).expectation (d.markedCount roots) ≤ (p : ℝ) * (roots.card : ℝ) * risk := by
  have raw := markedCount_expectation_le d roots p0 p1 (fun _ => risk) (by
    intro i listed
    have h := conditional i listed
    have eventEq : (fun bits => d.Marks bits i) = fun bits => decide (d.Marks bits i) = true := by
      funext bits
      simp
    rw [eventEq, rootPosterior, FiniteProbability.mass_toReal] at h
    exact h)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at raw
  exact raw

def markingExceptionBound (count cap hostCap : Nat) (p rate : ℝ) : ℝ :=
  ((count * hostCap ^ 3 : Nat) : ℝ) *
    Real.exp ((hostCap : ℝ) * p * (Real.exp rate - 1) - rate * cap)

/-- The cleanup's high-mark test after a uniform sample. The mean comes
from a common conditional marking risk, and the exceptional probability
comes from the local host-degree cap and the sampling rate. -/
theorem markedCount_high_tail (d : ConflictCleanup H) (roots : Finset (Fin n))
    {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1) (cap hostCap : Nat)
    (cap0 : 0 < cap) (hostBound : ∀ i, (d.staticNeighbors i).card ≤ hostCap)
    {risk rate t : ℝ} (rate0 : 0 ≤ rate)
    (conditional : ∀ i ∈ roots, (rootPosterior p p0 p1 i).mass (fun bits => d.Marks bits i) ≤ risk)
    (large : let b : ℝ := (d.markingCertificateSize : ℝ) * ((cap ^ 2 : Nat) : ℝ)
      let M := (p : ℝ) * (roots.card : ℝ) * risk
      let θ := markingExceptionBound roots.card cap hostCap (p : ℝ) rate
      96 * Real.sqrt (b * M) + 128 * b + 8 * θ * (roots.card : ℝ) < t) :
    let b : ℝ := (d.markingCertificateSize : ℝ) * ((cap ^ 2 : Nat) : ℝ)
    let M := (p : ℝ) * (roots.card : ℝ) * risk
    let θ := markingExceptionBound roots.card cap hostCap (p : ℝ) rate
    (realLaw n p p0.le p1).mass (fun bits => M + t < d.markedCount roots bits) ≤
      4 * Real.exp (-(t ^ 2 / (8 * b * (4 * M + t)))) + 4 * θ := by
  have sizePos : 0 < d.markingCertificateSize := by
    have lower : 4 ≤ d.markingCertificateSize := Nat.le_max_left _ _
    omega
  have pR0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p0.le
  have pR1 : (p : ℝ) ≤ 1 := by exact_mod_cast p1
  exact finite_linear_talagrand_upper (fun _ : Fin n => bernoulli (p : ℝ) pR0 pR1)
    (d.markedCount roots) (d.LocalSampledDegreeBound roots cap) (d.markedCount_observable roots cap)
    (by exact_mod_cast sizePos) (by exact_mod_cast Nat.pow_pos cap0)
    (fun bits => by unfold ConflictCleanup.markedCount countingStatistic; positivity)
    (fun bits => by
      change ((roots.filter (d.Marks bits)).card : ℝ) ≤ _
      exact_mod_cast Finset.card_filter_le roots (d.Marks bits))
    (d.localSampledDegree_exception_mass_le roots cap hostCap hostBound pR0 pR1 rate0)
    (markedCount_expectation_le_uniform d roots p0 p1 conditional) large

end
end WeakTotalColoring.CleanupSampling

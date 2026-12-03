import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring
namespace FiniteProbability

universe u

variable {Ω : Type u}

private theorem weightedSum_conditioned (event : Ω → Bool) (f : Ω → Rat) (scale : Rat)
    (rows : List (Ω × Rat)) :
    weightedSum f ((rows.filter fun row => event row.1).map fun row => (row.1, scale * row.2)) =
      scale * weightedSum (fun ω => if event ω then f ω else 0) rows := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    cases hω : event ω <;>
      simp [hω, weightedSum, ih, Rat.mul_assoc, Rat.mul_add, Rat.zero_add]

/-- The conditional distribution given an event of positive mass. -/
def condition (P : FiniteProbability Ω) (event : Ω → Bool) (h : 0 < P.mass event) : FiniteProbability Ω where
  support := (P.support.filter fun row => event row.1).map fun row => (row.1, (P.mass event)⁻¹ * row.2)
  nonneg := by
    intro row hr
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hr
    exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr h)) (P.nonneg source (List.mem_filter.mp hsource).1)
  normalized := by
    rw [weightedSum_conditioned]
    change (P.mass event)⁻¹ * P.mass event = 1
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt h)

theorem expectation_condition (P : FiniteProbability Ω) (event : Ω → Bool) (h : 0 < P.mass event)
    (f : Ω → Rat) : (P.condition event h).expectation f =
      P.expectation (fun ω => if event ω then f ω else 0) / P.mass event := by
  rw [Rat.div_def, Rat.mul_comm]
  exact weightedSum_conditioned event f (P.mass event)⁻¹ P.support

theorem mask_expectation_eq_mass_mul_condition (P : FiniteProbability Ω)
    (event : Ω → Bool) (h : 0 < P.mass event) (f : Ω → Rat) :
    P.expectation (fun ω => if event ω then f ω else 0) = P.mass event * (P.condition event h).expectation f := by
  rw [expectation_condition, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt h)]

theorem mass_condition (P : FiniteProbability Ω) (event : Ω → Bool) (h : 0 < P.mass event)
    (a : Ω → Bool) : (P.condition event h).mass a = P.mass (fun ω => event ω && a ω) / P.mass event := by
  unfold mass
  rw [expectation_condition]
  congr 2
  funext ω
  rcases Bool.eq_false_or_eq_true (event ω) with he | he <;> simp [he]

private theorem mask_expectation_partition (P : FiniteProbability Ω) (event q : Ω → Bool)
    (f : Ω → Rat) :
    P.expectation (fun ω => if q ω && event ω then f ω else 0) +
      P.expectation (fun ω => if !q ω && event ω then f ω else 0) =
      P.expectation (fun ω => if event ω then f ω else 0) := by
  rw [← expectation_add]
  apply congrArg P.expectation
  funext ω
  rcases Bool.eq_false_or_eq_true (event ω) with he | he <;>
    rcases Bool.eq_false_or_eq_true (q ω) with hq | hq <;> simp [he, hq, Rat.zero_add, Rat.add_zero]

/-- Conditional expectation before a binary reveal is the probability-weighted average of both branches. -/
theorem expectation_condition_split (P : FiniteProbability Ω) (event q : Ω → Bool)
    (h : 0 < P.mass event) (hHit : 0 < P.mass (fun ω => q ω && event ω))
    (hMiss : 0 < P.mass (fun ω => !q ω && event ω)) (f : Ω → Rat) :
    let prior := P.condition event h
    let p := prior.mass q
    prior.expectation f =
      p * (P.condition (fun ω => q ω && event ω) hHit).expectation f +
        (1 - p) * (P.condition (fun ω => !q ω && event ω) hMiss).expectation f := by
  let hit : Ω → Bool := fun ω => q ω && event ω
  let miss : Ω → Bool := fun ω => !q ω && event ω
  let a := P.mass event
  let b := P.mass hit
  let c := P.mass miss
  have hbalance : c + b = a := P.mass_partition event q
  have hHitMass : (P.condition event h).mass q = b / a := by
    rw [mass_condition]
    apply congrArg (· / a)
    apply congrArg P.mass
    funext ω
    exact Bool.and_comm _ _
  have hMissMass : 1 - b / a = c / a := by
    rw [← Rat.mul_inv_cancel a (Rat.ne_of_gt h)]
    simp only [Rat.div_def]
    grind
  have hPartition := mask_expectation_partition P event q f
  rw [mask_expectation_eq_mass_mul_condition P hit hHit, mask_expectation_eq_mass_mul_condition P miss hMiss] at hPartition
  dsimp only
  rw [hHitMass, hMissMass, P.expectation_condition event h f, ← hPartition]
  change (b * (P.condition hit hHit).expectation f + c * (P.condition miss hMiss).expectation f) / a = _
  simp only [Rat.div_def]
  grind

/-- Event that every coordinate passes its respective test. -/
def rectangle : {n : Nat} → {domain : Fin n → Type u} →
    ((i : Fin n) → domain i → Bool) → ((i : Fin n) → domain i) → Bool
  | 0, _, _, _ => true
  | _ + 1, _, tests, outcome =>
    tests 0 (outcome 0) && rectangle (fun i => tests i.succ) (fun i => outcome i.succ)

@[simp] theorem rectangle_eq_true {n : Nat} {domain : Fin n → Type u}
    (tests : (i : Fin n) → domain i → Bool) (outcome : (i : Fin n) → domain i) :
    rectangle tests outcome = true ↔ ∀ i, tests i (outcome i) = true := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    rw [rectangle, Bool.and_eq_true_iff, ih, Fin.forall_fin_succ]

private def rectangleMass : {n : Nat} → {domain : Fin n → Type u} →
    ((i : Fin n) → FiniteProbability (domain i)) → ((i : Fin n) → domain i → Bool) → Rat
  | 0, _, _, _ => 1
  | _ + 1, _, trials, tests => (trials 0).mass (tests 0) *
    rectangleMass (fun i => trials i.succ) (fun i => tests i.succ)

private theorem rectangleMass_pos {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : (i : Fin n) → domain i → Bool)
    (h : ∀ i, 0 < (trials i).mass (tests i)) : 0 < rectangleMass trials tests := by
  induction n with
  | zero => change (0 : Rat) < 1; decide
  | succ n ih =>
    exact Rat.mul_pos (h 0) (ih (fun i => trials i.succ) (fun i => tests i.succ) (fun i => h i.succ))

private theorem mask_rectangle_expectation {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : (i : Fin n) → domain i → Bool)
    (h : ∀ i, 0 < (trials i).mass (tests i)) (f : ((i : Fin n) → domain i) → Rat) :
    (independentTrials trials).expectation (fun outcome => if rectangle tests outcome then f outcome else 0) =
      rectangleMass trials tests * (independentTrials (fun i => (trials i).condition (tests i) (h i))).expectation f := by
  induction n with
  | zero => simp [independentTrials, rectangle, rectangleMass]
  | succ n ih =>
    let prior := independentTrials (fun (i : Fin n) => trials i.succ)
    let posterior := independentTrials (fun (i : Fin n) => (trials i.succ).condition (tests i.succ) (h i.succ))
    let tailMass := rectangleMass (fun (i : Fin n) => trials i.succ) (fun i => tests i.succ)
    let inner (head : domain 0) := posterior.expectation (fun tail => f (Fin.cases head tail))
    have hrow (head : domain 0) :
        prior.expectation (fun tail => if rectangle tests (Fin.cases head tail) then f (Fin.cases head tail) else 0) =
          tailMass * (if tests 0 head then inner head else 0) := by
      simp only [rectangle, Fin.cases_zero, Fin.cases_succ]
      rcases Bool.eq_false_or_eq_true (tests 0 head) with ht | ht
      · simpa [ht] using ih (fun i => trials i.succ) (fun i => tests i.succ) (fun i => h i.succ)
          (fun tail => f (Fin.cases head tail))
      · simp [ht]
    simp only [expectation_independentTrials_succ, rectangleMass]
    change (trials 0).expectation (fun head => prior.expectation (fun tail =>
        if rectangle tests (Fin.cases head tail) then f (Fin.cases head tail) else 0)) =
      ((trials 0).mass (tests 0) * tailMass) * ((trials 0).condition (tests 0) (h 0)).expectation inner
    rw [funext hrow, expectation_mul_left, mask_expectation_eq_mass_mul_condition (trials 0) (tests 0) (h 0)]
    grind

private theorem mass_rectangle {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : (i : Fin n) → domain i → Bool)
    (h : ∀ i, 0 < (trials i).mass (tests i)) :
    (independentTrials trials).mass (rectangle tests) = rectangleMass trials tests := by
  simpa [mass] using mask_rectangle_expectation trials tests h (fun _ => 1)

theorem mass_rectangle_pos {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : (i : Fin n) → domain i → Bool)
    (h : ∀ i, 0 < (trials i).mass (tests i)) : 0 < (independentTrials trials).mass (rectangle tests) := by
  rw [mass_rectangle trials tests h]
  exact rectangleMass_pos trials tests h

theorem rectangle_coordinate_pos {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : (i : Fin n) → domain i → Bool)
    (h : 0 < (independentTrials trials).mass (rectangle tests)) (i : Fin n) : 0 < (trials i).mass (tests i) := by
  have hle := (independentTrials trials).mass_mono (a := rectangle tests) (b := fun ω => tests i (ω i))
    (fun ω he => (rectangle_eq_true tests ω).mp he i)
  rw [mass_coordinate] at hle
  exact Rat.not_le.mp fun hle' => Rat.not_le.mpr h (Rat.le_trans hle hle')

/-- Conditioning independent trials on a positive rectangle conditions each coordinate separately. -/
theorem expectation_condition_rectangle {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : (i : Fin n) → domain i → Bool)
    (h : 0 < (independentTrials trials).mass (rectangle tests)) (f : ((i : Fin n) → domain i) → Rat) :
    ((independentTrials trials).condition (rectangle tests) h).expectation f =
      (independentTrials (fun i => (trials i).condition (tests i) (rectangle_coordinate_pos trials tests h i))).expectation f := by
  let hcoord := rectangle_coordinate_pos trials tests h
  rw [expectation_condition, mask_rectangle_expectation trials tests hcoord, mass_rectangle trials tests hcoord,
    Rat.mul_comm, Rat.mul_div_cancel (Rat.ne_of_gt (rectangleMass_pos trials tests hcoord))]

/-- A recorded answer as an admissibility test on one coordinate's value. -/
abbrev CoordinateAnswer {n : Nat} (domain : Fin n → Type u) := (i : Fin n) × (domain i → Bool)

/-- The event described by the recorded answers of a fixed transcript. -/
def transcriptEvent {n : Nat} {domain : Fin n → Type u} (answers : List (CoordinateAnswer domain))
    (outcome : (i : Fin n) → domain i) : Bool :=
  answers.all (fun a => a.2 (outcome a.1))

/-- The transcript's restriction on the selected coordinate, ignoring other coordinates' answers. -/
def transcriptCoordinate {n : Nat} {domain : Fin n → Type u} (answers : List (CoordinateAnswer domain))
    (i : Fin n) (value : domain i) : Bool :=
  answers.all (fun a => if h : i = a.1 then a.2 (h ▸ value) else true)

theorem transcript_eq_rectangle {n : Nat} {domain : Fin n → Type u}
    (answers : List (CoordinateAnswer domain)) :
    transcriptEvent answers = rectangle (transcriptCoordinate answers) := by
  funext outcome
  apply Bool.eq_iff_iff.mpr
  rw [transcriptEvent, List.all_eq_true, rectangle_eq_true]
  constructor
  · intro h i
    apply List.all_eq_true.mpr
    intro answer hm
    by_cases heq : i = answer.1
    · subst i
      simpa using h answer hm
    · simp [heq]
  · intro h answer hm
    have hanswer := (List.all_eq_true.mp (h answer.1)) answer hm
    simpa using hanswer

theorem transcript_coordinate_pos {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (answers : List (CoordinateAnswer domain))
    (h : 0 < (independentTrials trials).mass (transcriptEvent answers)) (i : Fin n) :
    0 < (trials i).mass (transcriptCoordinate answers i) :=
  rectangle_coordinate_pos trials _ (transcript_eq_rectangle answers ▸ h) i

/-- Fixed positive-mass transcripts preserve the product law, with each coordinate restricted separately. -/
theorem expectation_condition_transcript {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (answers : List (CoordinateAnswer domain))
    (h : 0 < (independentTrials trials).mass (transcriptEvent answers))
    (f : ((i : Fin n) → domain i) → Rat) :
    ((independentTrials trials).condition (transcriptEvent answers) h).expectation f =
      (independentTrials (fun i => (trials i).condition (transcriptCoordinate answers i)
        (transcript_coordinate_pos trials answers h i))).expectation f := by
  have hEq := transcript_eq_rectangle answers
  rw [expectation_condition, hEq, ← expectation_condition _ _ (hEq ▸ h)]
  exact expectation_condition_rectangle trials _ (hEq ▸ h) f

/-- A finite adaptive sequence of binary coordinate queries. -/
inductive QueryTree {n : Nat} (domain : Fin n → Type u) where
  | stop : QueryTree domain
  | ask (i : Fin n) (test : domain i → Bool) (onHit onMiss : QueryTree domain) : QueryTree domain

namespace QueryTree

variable {n : Nat} {domain : Fin n → Type u}

/-- Coordinate restrictions read off from a complete branch of the query tree. -/
def transcript : QueryTree domain → List Bool → Option (List (CoordinateAnswer domain))
  | .stop, [] => some []
  | .ask i test hit _, true :: rest => (transcript hit rest).map (⟨i, test⟩ :: ·)
  | .ask i test _ miss, false :: rest => (transcript miss rest).map (⟨i, fun x => !test x⟩ :: ·)
  | _, _ => none

/-- The given answers are exactly the outcomes of the queries along a complete branch. -/
def follows (outcome : (i : Fin n) → domain i) : QueryTree domain → List Bool → Bool
  | .stop, [] => true
  | .ask i test hit _, true :: rest => test (outcome i) && follows outcome hit rest
  | .ask i test _ miss, false :: rest => !test (outcome i) && follows outcome miss rest
  | _, _ => false

theorem follows_eq_transcriptEvent (tree : QueryTree domain) (branch : List Bool)
    (answers : List (CoordinateAnswer domain)) (h : tree.transcript branch = some answers)
    (outcome : (i : Fin n) → domain i) : tree.follows outcome branch = transcriptEvent answers outcome := by
  induction tree generalizing branch answers with
  | stop =>
    cases branch with
    | nil =>
      simp [transcript] at h
      subst answers
      rfl
    | cons _ _ => simp [transcript] at h
  | ask i test hit miss ihHit ihMiss =>
    cases branch with
    | nil => simp [transcript] at h
    | cons answer rest =>
      cases answer
      · cases ht : miss.transcript rest <;> simp [transcript, ht] at h
        subst answers
        simp [follows, transcriptEvent, ihMiss _ _ ht]
      · cases ht : hit.transcript rest <;> simp [transcript, ht] at h
        subst answers
        simp [follows, transcriptEvent, ihHit _ _ ht]

end QueryTree

end FiniteProbability
end WeakTotalColoring

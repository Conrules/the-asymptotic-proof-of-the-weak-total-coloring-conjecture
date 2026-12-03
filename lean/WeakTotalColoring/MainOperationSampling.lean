import WeakTotalColoring.Options
import WeakTotalColoring.Conditioning

namespace WeakTotalColoring

universe u v

namespace FiniteProbability

/-- Independent products factor the mass of events on the separate factors. -/
theorem mass_product_and {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (e : A → Bool) (f : B → Bool) :
    (P.product Q).mass (fun x => e x.1 && f x.2) = P.mass e * Q.mass f := by
  rw [P.mass_product, ← P.expectation_indicator, ← P.expectation_mul_right]
  congr 1
  funext x
  cases hx : e x
  · simp [hx, mass_const, Rat.zero_mul]
  · simp [hx, Rat.one_mul]

end FiniteProbability

open FiniteProbability

/-- The weighted main-operation proposals of Section 11. The ambient
experiment supplies the joint distribution of roles, marks and
orientations, independent of the proposal and retention trials. -/
structure MainOperationExperiment (n : Nat) (Label : Type u) (Ambient : Type v) where
  labels : Fin n → List Label
  weight : Fin n → Rat
  weight_nonneg : ∀ i, 0 ≤ weight i
  theta : Rat
  theta_nonneg : 0 ≤ theta
  proposal_le_one : ∀ i, theta * weight i ≤ 1
  ambient : FiniteProbability Ambient
  permitted : Fin n → Ambient → Bool

namespace MainOperationExperiment

variable {n : Nat} {Label : Type u} {Ambient : Type v}
variable (d : MainOperationExperiment n Label Ambient)

abbrev Proposals (n : Nat) := Fin n → Bool

def Competes (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ label, label ∈ d.labels i ∧ label ∈ d.labels j

noncomputable def competitors (i : Fin n) : List (Fin n) :=
  open Classical in (List.finRange n).filter (fun j => decide (d.Competes i j))

theorem mem_competitors (i j : Fin n) : j ∈ d.competitors i ↔ d.Competes i j := by
  classical
  simp [competitors, List.mem_finRange]

theorem not_mem_own_competitors (i : Fin n) : i ∉ d.competitors i :=
  fun hi => ((d.mem_competitors i i).mp hi).1 rfl

def proposalTrial (i : Fin n) : FiniteProbability Bool :=
  bernoulli (d.theta * d.weight i) (Rat.mul_nonneg d.theta_nonneg (d.weight_nonneg i))
    (d.proposal_le_one i)

def proposalLaw : FiniteProbability ((Proposals n)) :=
  independentTrials d.proposalTrial

noncomputable def noCompetitor (i : Fin n) (ρ : (Proposals n)) : Bool :=
  !((d.competitors i).any ρ)

noncomputable def isolationMass (i : Fin n) : Rat :=
  d.proposalLaw.mass (d.noCompetitor i)

def permissionMass (i : Fin n) : Rat :=
  d.ambient.mass (d.permitted i)

theorem proposal_mass (i : Fin n) :
    d.proposalLaw.mass (fun ρ => ρ i) = d.theta * d.weight i := by
  exact (mass_coordinate d.proposalTrial i id).trans (mass_bernoulli_true _ _ _)

/-- Union bound for loss of isolation in the proposal experiment. -/
theorem isolation_ge {i : Fin n} {p : Rat}
    (load : ((d.competitors i).map (fun j => d.theta * d.weight j)).sum ≤ 2 * p) :
    1 - 2 * p ≤ d.isolationMass i := by
  let tests : List ((Proposals n) → Bool) := (d.competitors i).map (fun j ρ => ρ j)
  have hmap : (tests.map d.proposalLaw.mass) =
      (d.competitors i).map (fun j => d.theta * d.weight j) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => d.proposal_mass j)
  have hm := Options.isolation_mass_ge d.proposalLaw tests p (by rw [hmap]; exact load)
  simp only [tests, List.any_map] at hm
  exact hm

/-- An operation's own proposal bit is independent of the absence
of competitors, since the operation is excluded from its own list. -/
theorem isolated_proposal_mass (i : Fin n) :
    d.proposalLaw.mass (fun ρ => ρ i && d.noCompetitor i ρ) =
      (d.theta * d.weight i) * d.isolationMass i := by
  have hp : DependsOn (fun (ρ : (Proposals n)) => ρ i) (fun j => j = i) :=
    fun _ _ h => h i rfl
  have hi : DependsOn (d.noCompetitor i) (fun j => j ∈ d.competitors i) := by
    intro a b he
    unfold noCompetitor
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨j, hj, hja⟩
      exact ⟨j, hj, (he j hj) ▸ hja⟩
    · rintro ⟨j, hj, hjb⟩
      exact ⟨j, hj, (he j hj).symm ▸ hjb⟩
  have hd : ∀ j, j = i → j ∉ d.competitors i := by
    intro j hj
    subst j
    exact d.not_mem_own_competitors i
  change (independentTrials d.proposalTrial).mass (fun ρ => ρ i && d.noCompetitor i ρ) = _
  rw [mass_and_of_disjoint_coordinates d.proposalTrial _ _ _ _ hp hi hd]
  exact congrArg (fun x => x * d.isolationMass i) (d.proposal_mass i)

abbrev Attempts (Ambient : Type v) (n : Nat) := Ambient × Proposals n

def attemptLaw : FiniteProbability ((Attempts Ambient n)) :=
  d.ambient.product d.proposalLaw

noncomputable def attempt (i : Fin n) (a : (Attempts Ambient n)) : Bool :=
  d.permitted i a.1 && (a.2 i && d.noCompetitor i a.2)

theorem attempt_mass (i : Fin n) :
    d.attemptLaw.mass (d.attempt i) =
      d.permissionMass i * ((d.theta * d.weight i) * d.isolationMass i) := by
  unfold attemptLaw attempt
  rw [mass_product_and d.ambient d.proposalLaw (d.permitted i)
    (fun a => a i && d.noCompetitor i a), isolated_proposal_mass]
  rfl

/-- The common factor in the mass of a permitted isolated proposal,
before multiplication by its weight. -/
noncomputable def denominator (i : Fin n) : Rat :=
  d.theta * d.isolationMass i * d.permissionMass i

noncomputable def acceptanceRate (scale : Rat) (i : Fin n) : Rat :=
  scale / d.denominator i

theorem acceptanceRate_bounds {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (i : Fin n) :
    0 ≤ d.acceptanceRate scale i ∧ d.acceptanceRate scale i ≤ 1 := by
  have hd : 0 < d.denominator i := by
    exact Rat.not_le.mp (fun h => Rat.not_le.mpr (small i) (Rat.le_trans h nonneg))
  constructor
  · apply Rat.not_lt.mp
    intro negative
    have h := (Rat.div_lt_iff hd).mp negative
    rw [Rat.zero_mul] at h
    exact Rat.not_lt.mpr nonneg h
  · apply Rat.not_lt.mp
    intro tooLarge
    have h := (Rat.lt_div_iff hd).mp tooLarge
    rw [Rat.one_mul] at h
    exact Rat.not_lt.mpr (Rat.le_of_lt (small i)) h

noncomputable def acceptanceTrial {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (i : Fin n) : FiniteProbability Bool :=
  bernoulli (d.acceptanceRate scale i) (d.acceptanceRate_bounds nonneg small i).1
    (d.acceptanceRate_bounds nonneg small i).2

noncomputable def retentionLaw {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) :
    FiniteProbability ((Attempts Ambient n) × (Fin n → Bool)) :=
  d.attemptLaw.product (independentTrials (d.acceptanceTrial nonneg small))

noncomputable def retained (i : Fin n) (ω : (Attempts Ambient n) × (Fin n → Bool)) : Bool :=
  d.attempt i ω.1 && ω.2 i

/-- The manuscript's calibrated independent retention trials give
the exact marginal lambda times the original operation weight. -/
theorem retained_mass {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (i : Fin n) :
    (d.retentionLaw nonneg small).mass (d.retained i) = scale * d.weight i := by
  have hd : 0 < d.denominator i := by
    exact Rat.not_le.mp (fun h => Rat.not_le.mpr (small i) (Rat.le_trans h nonneg))
  have hCoin : (independentTrials (d.acceptanceTrial nonneg small)).mass
      (fun ρ => ρ i) = d.acceptanceRate scale i := by
    exact (mass_coordinate (d.acceptanceTrial nonneg small) i id).trans
      (mass_bernoulli_true _ _ _)
  unfold retentionLaw retained
  have hCancel : d.acceptanceRate scale i * d.denominator i = scale :=
    Rat.div_mul_cancel (Rat.ne_of_gt hd)
  calc
    _ = d.attemptLaw.mass (d.attempt i) *
        (independentTrials (d.acceptanceTrial nonneg small)).mass (fun a => a i) :=
      mass_product_and d.attemptLaw (independentTrials (d.acceptanceTrial nonneg small))
        (d.attempt i) (fun a => a i)
    _ = (d.acceptanceRate scale i * d.denominator i) * d.weight i := by
      rw [d.attempt_mass, hCoin]
      unfold denominator
      grind
    _ = _ := by rw [hCancel]

/-- Every label belongs to at most one retained item in every outcome. -/
theorem retained_label_unique {ω : (Attempts Ambient n) × (Fin n → Bool)} {i j : Fin n} {label : Label}
    (hi : d.retained i ω = true) (hj : d.retained j ω = true)
    (hli : label ∈ d.labels i) (hlj : label ∈ d.labels j) : i = j := by
  classical
  by_cases he : i = j
  · exact he
  · have hCompetition : j ∈ d.competitors i :=
      (d.mem_competitors i j).mpr ⟨he, label, hli, hlj⟩
    have hNo : d.noCompetitor i ω.1.2 = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).1).2).2
    have hProposal : ω.1.2 j = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hj).1).2).1
    have hAny : (d.competitors i).any ω.1.2 = true :=
      List.any_eq_true.mpr ⟨j, hCompetition, hProposal⟩
    simp [noCompetitor, hAny] at hNo


private theorem expectation_count {E : Type _} {A : Type _}
    (P : FiniteProbability E) (test : A → E → Bool) (indexes : List A) :
    P.expectation (fun ω => (((indexes.filter (fun i => test i ω)).length : Nat) : Rat)) =
      (indexes.map (fun i => P.mass (test i))).sum := by
  induction indexes with
  | nil => simp [FiniteProbability.expectation_const]
  | cons i indexes ih =>
    have he : (fun ω => (((i :: indexes).filter (fun j => test j ω)).length : Rat)) =
      (fun ω => (if test i ω then (1 : Rat) else 0) +
        (((indexes.filter (fun j => test j ω)).length : Nat) : Rat)) := by
      funext ω
      cases h : test i ω <;> simp [h, Rat.natCast_add, Rat.add_comm, Rat.zero_add]
    rw [he, P.expectation_add, P.expectation_indicator, ih]
    rfl

private theorem sum_mul_left {A : Type _} (rows : List A) (f : A → Rat) (a : Rat) :
    (rows.map (fun i => a * f i)).sum = a * (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons i rows ih => simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

abbrev Outcomes (Ambient : Type v) (n : Nat) := Attempts Ambient n × Proposals n

/-- For a finite row of operation indices, count retained items as a rational-valued random variable. -/
noncomputable def retainedCount (rows : List (Fin n)) (ω : Outcomes Ambient n) : Rat :=
  ((rows.filter (fun i => d.retained i ω)).length : Rat)

/-- Retention makes the expected count equal to the weighted row total times the common scale. -/
theorem expected_retainedCount {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (rows : List (Fin n)) :
    (d.retentionLaw nonneg small).expectation (d.retainedCount rows) =
      scale * (rows.map d.weight).sum := by
  unfold retainedCount
  rw [expectation_count, List.map_congr_left (fun i _ => d.retained_mass nonneg small i),
    sum_mul_left]

/-- If a row can only retain items on a role or mark event, conditioning
divides its unconditional expected count by that event's probability. -/
theorem conditional_retainedCount {scale : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (rows : List (Fin n))
    (event : Outcomes Ambient n → Bool)
    (positive : 0 < (d.retentionLaw nonneg small).mass event)
    (requires : ∀ i ∈ rows, ∀ ω, d.retained i ω = true → event ω = true) :
    ((d.retentionLaw nonneg small).condition event positive).expectation (d.retainedCount rows) =
      scale * (rows.map d.weight).sum / (d.retentionLaw nonneg small).mass event := by
  let P := d.retentionLaw nonneg small
  have hc (i : Fin n) (hi : i ∈ rows) :
      (P.condition event positive).mass (d.retained i) = (scale * d.weight i) / P.mass event := by
    have he : (fun ω => event ω && d.retained i ω) = d.retained i := by
      funext ω
      cases h : d.retained i ω
      · simp
      · simp [requires i hi ω h]
    rw [P.mass_condition, he]
    exact congrArg (· / P.mass event) (d.retained_mass nonneg small i)
  unfold retainedCount
  rw [expectation_count, List.map_congr_left (fun i hi => hc i hi)]
  change (rows.map (fun i => (scale * d.weight i) / P.mass event)).sum =
    scale * (rows.map d.weight).sum / P.mass event
  simp only [Rat.div_def]
  rw [show (fun i => (scale * d.weight i) * (P.mass event)⁻¹) =
      (fun i => (scale * (P.mass event)⁻¹) * d.weight i) from funext (fun i => by grind),
      sum_mul_left]
  grind

/-- The target-slot calculation in Section 11: the weighted row equals
the conditioning probability times D, so its conditional mean is scale·D. -/
theorem conditional_target_mean {scale D : Rat} (nonneg : 0 ≤ scale)
    (small : ∀ i, scale < d.denominator i) (rows : List (Fin n))
    (event : Outcomes Ambient n → Bool)
    (positive : 0 < (d.retentionLaw nonneg small).mass event)
    (requires : ∀ i ∈ rows, ∀ ω, d.retained i ω = true → event ω = true)
    (weights : (rows.map d.weight).sum = (d.retentionLaw nonneg small).mass event * D) :
    ((d.retentionLaw nonneg small).condition event positive).expectation (d.retainedCount rows) =
      scale * D := by
  rw [d.conditional_retainedCount nonneg small rows event positive requires, weights]
  let mass := (d.retentionLaw nonneg small).mass event
  change (scale * (mass * D)) / mass = scale * D
  rw [show scale * (mass * D) = (scale * D) * mass by grind,
    Rat.mul_div_cancel (Rat.ne_of_gt positive)]


noncomputable def labelRow (label : Label) : List (Fin n) :=
  open Classical in (List.finRange n).filter (fun i => decide (label ∈ d.labels i))

noncomputable def labelWeight (label : Label) : Rat :=
  ((d.labelRow label).map d.weight).sum

private noncomputable def labelProposed (label : Label) (ρ : Proposals n) : Bool :=
  (d.labelRow label).any ρ

private theorem labelProposed_mass_le (label : Label) :
    d.proposalLaw.mass (d.labelProposed label) ≤ d.theta * d.labelWeight label := by
  let tests := (d.labelRow label).map (fun (j : Fin n) (ρ : Proposals n) => ρ j)
  have hm := d.proposalLaw.mass_any_le tests
  have hmap : tests.map d.proposalLaw.mass =
      (d.labelRow label).map (fun j => d.theta * d.weight j) := by
    unfold tests
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => d.proposal_mass j)
  rw [hmap, sum_mul_left] at hm
  simp only [tests, List.any_map] at hm
  exact hm

private theorem sum_bounded {A : Type _} (l : List A) (f : A → Rat) (B : Rat)
    (bound : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ (l.length : Rat) * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x List.mem_cons_self
    have hs := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    change f x + (xs.map f).sum ≤ ((xs.length + 1 : Nat) : Rat) * B
    simp only [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
    have h1 := (Rat.add_le_add_right (c := (xs.map f).sum)).mpr hx
    have h2 := (Rat.add_le_add_left (c := B)).mpr hs
    have h12 := Rat.le_trans h1 h2
    rw [Rat.add_comm B] at h12
    exact h12

/-- The weighted union bound in Section 11, applied once to proposals
using each label and then to the labels of the specified operation. -/
theorem isolation_ge_of_label_load {b : Nat} {B : Rat} (i : Fin n)
    (labelBound : ∀ label, d.labelWeight label ≤ B)
    (sizeBound : (d.labels i).length ≤ b)
    (nonnegativeBound : 0 ≤ B) :
    1 - ((b : Rat) * (d.theta * B)) ≤ d.isolationMass i := by
  classical
  let tests := (d.labels i).map d.labelProposed
  have hsub (ρ : Proposals n) (h : (d.competitors i).any ρ = true) :
      tests.any (fun e => e ρ) = true := by
    obtain ⟨j, hj, hρ⟩ := List.any_eq_true.mp h
    obtain ⟨_, label, hLabel, hOther⟩ := (d.mem_competitors i j).mp hj
    apply List.any_eq_true.mpr
    refine ⟨d.labelProposed label, List.mem_map.mpr ⟨label,hLabel,rfl⟩, ?_⟩
    apply List.any_eq_true.mpr
    exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hOther⟩, hρ⟩
  have hMass := d.proposalLaw.mass_mono hsub
  have hsum : (tests.map d.proposalLaw.mass).sum ≤ ((d.labels i).length : Rat) * (d.theta * B) := by
    unfold tests
    rw [List.map_map]
    apply sum_bounded
    intro label _
    exact Rat.le_trans (d.labelProposed_mass_le label)
      (Rat.mul_le_mul_of_nonneg_left (labelBound label) d.theta_nonneg)
  have hc : ((d.labels i).length : Rat) * (d.theta * B) ≤ (b : Rat) * (d.theta * B) :=
    Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr sizeBound) (Rat.mul_nonneg d.theta_nonneg nonnegativeBound)
  have hcompare := Rat.le_trans hMass (Rat.le_trans (d.proposalLaw.mass_any_le tests)
    (Rat.le_trans hsum hc))
  unfold isolationMass noCompetitor
  rw [d.proposalLaw.mass_not, Rat.le_sub_iff]
  have h := (Rat.add_le_add_left (c := 1 - ((b : Rat) * (d.theta * B)))).mpr hcompare
  simpa only [Rat.sub_add_cancel] using h

/-- The usual Section 11 specialization bounds the probability of
isolation by three quarters. -/
theorem isolation_three_quarters {b : Nat} {B : Rat} (i : Fin n)
    (labelBound : ∀ label, d.labelWeight label ≤ B)
    (sizeBound : (d.labels i).length ≤ b)
    (nonnegativeBound : 0 ≤ B)
    (small : (b : Rat) * (d.theta * B) ≤ (1 : Rat) / 4) :
    (3 : Rat) / 4 ≤ d.isolationMass i := by
  have hb := d.isolation_ge_of_label_load i labelBound sizeBound nonnegativeBound
  exact Rat.le_trans (by grind) hb

end MainOperationExperiment


namespace PermissionMask

/-- One optional required Boolean value for each independent ambient trial. -/
abbrev Mask (n : Nat) := Fin n → Option Bool

/-- A coordinate passes if it agrees with the required value, when specified. -/
def test : Option Bool → Bool → Bool
  | none, _ => true
  | some required, b => b == required

def event {n : Nat} (mask : Mask n) : (Fin n → Bool) → Bool :=
  rectangle (fun i => test (mask i))

theorem event_eq_true {n : Nat} (mask : Mask n) (ω : Fin n → Bool) :
    event mask ω = true ↔ ∀ i b, mask i = some b → ω i = b := by
  unfold event
  rw [rectangle_eq_true]
  constructor
  · intro h i b hb
    simpa [test, hb] using h i
  · intro h i
    cases hb : mask i with
    | none => simp [test]
    | some b => simp [test, h i b hb]

def testsUsed : {n : Nat} → Mask n → Nat
  | 0, _ => 0
  | _ + 1, mask => testsUsed (fun i => mask i.succ) + if (mask 0).isSome then 1 else 0

private theorem mass_event_succ {n : Nat} (trial : Fin (n + 1) → FiniteProbability Bool)
    (mask : Mask (n + 1)) :
    (independentTrials trial).mass (event mask) =
      (trial 0).mass (test (mask 0)) *
      (independentTrials (fun (i : Fin n) => trial i.succ)).mass (event (fun i => mask i.succ)) := by
  unfold event
  rw [mass_independentTrials_succ]
  let tail := independentTrials (fun (i : Fin n) => trial i.succ)
  let tailTest : (Fin n → Bool) → Bool := rectangle (fun i => test (mask i.succ))
  change (trial 0).expectation (fun head => tail.mass
    (fun rest => rectangle (fun i => test (mask i)) (Fin.cases head rest))) =
    (trial 0).mass (test (mask 0)) * tail.mass tailTest
  have h (head : Bool) : tail.mass
      (fun rest => rectangle (fun i => test (mask i)) (Fin.cases head rest)) =
      (if test (mask 0) head then (1 : Rat) else 0) * tail.mass tailTest := by
    simp only [rectangle, Fin.cases_zero, Fin.cases_succ]
    cases htest : test (mask 0) head
    · simp [mass_const, Rat.zero_mul]
    · simp only [Bool.true_and, if_true, Rat.one_mul]
      rfl
  rw [funext h, expectation_mul_right, expectation_indicator]

/-- Requiring specified outcomes of independent coordinate trials costs
at most the product of their individual lower bounds. -/
theorem mass_ge {n : Nat} (trial : Fin n → FiniteProbability Bool) (mask : Mask n)
    (floor : Rat) (nonneg : 0 ≤ floor)
    (lower : ∀ i b, mask i = some b → floor ≤ (trial i).mass (test (some b))) :
    floor ^ testsUsed mask ≤ (independentTrials trial).mass (event mask) := by
  induction n with
  | zero =>
    simp only [testsUsed, Rat.pow_zero, event, rectangle, mass_const]
    exact Rat.le_refl
  | succ n ih =>
    let rest : Mask n := fun i => mask i.succ
    let tail := independentTrials (fun (i : Fin n) => trial i.succ)
    have hTail := ih (fun i => trial i.succ) rest (fun i => lower i.succ)
    rw [mass_event_succ, testsUsed]
    cases hhead : mask 0 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Nat.add_zero]
      change floor ^ testsUsed rest ≤ (trial 0).mass (fun _ => true) * tail.mass (event rest)
      simpa [mass_const] using
        (show floor ^ testsUsed rest ≤ tail.mass (event rest) from hTail)
    | some b =>
      simp only [Option.isSome_some, if_true, Rat.pow_succ]
      have hHead := lower 0 b hhead
      calc
        _ ≤ (tail.mass (event rest)) * floor := Rat.mul_le_mul_of_nonneg_right hTail nonneg
        _ ≤ (tail.mass (event rest)) * (trial 0).mass (test (some b)) :=
          Rat.mul_le_mul_of_nonneg_left hHead (tail.mass_nonneg _)
        _ = _ := Rat.mul_comm _ _

private theorem pow_antitone {x : Rat} (nonneg : 0 ≤ x) (leOne : x ≤ 1)
    {m n : Nat} (h : m ≤ n) : x ^ n ≤ x ^ m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n h ih =>
    rw [Rat.pow_succ]
    apply Rat.le_trans _ ih
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left leOne (Rat.pow_nonneg nonneg)

theorem mass_ge_capped {n cap : Nat} (trial : Fin n → FiniteProbability Bool) (mask : Mask n)
    (floor : Rat) (nonneg : 0 ≤ floor) (leOne : floor ≤ 1)
    (count_le : testsUsed mask ≤ cap)
    (lower : ∀ i b, mask i = some b → floor ≤ (trial i).mass (test (some b))) :
    floor ^ cap ≤ (independentTrials trial).mass (event mask) :=
  Rat.le_trans (pow_antitone nonneg leOne count_le) (mass_ge trial mask floor nonneg lower)

/-- The independent roles, marks and edge orientations in Section 11,
with coordinate masks specifying the permission conditions. -/
theorem ambient_permission_lower {nr nm no L : Nat}
    (roles : Fin nr → FiniteProbability Bool) (marks : Fin nm → FiniteProbability Bool)
    (orientations : Fin no → FiniteProbability Bool)
    (roleMask : Mask nr) (markMask : Mask nm) (orientationMask : Mask no)
    (eta unmarked : Rat)
    (eta_nonneg : 0 ≤ eta) (eta_le : eta ≤ 1)
    (unmarked_nonneg : 0 ≤ unmarked) (unmarked_le : unmarked ≤ 1)
    (role_count : testsUsed roleMask ≤ L + 1) (mark_count : testsUsed markMask ≤ 2)
    (orientation_count : testsUsed orientationMask ≤ L)
    (role_floor : ∀ i b, roleMask i = some b → eta ≤ (roles i).mass (test (some b)))
    (mark_floor : ∀ i b, markMask i = some b → unmarked ≤ (marks i).mass (test (some b)))
    (orientation_floor : ∀ i b, orientationMask i = some b →
      (1 : Rat) / 2 ≤ (orientations i).mass (test (some b))) :
    eta ^ (L + 1) * unmarked ^ 2 * ((1 : Rat) / 2) ^ L ≤
      (((independentTrials roles).product (independentTrials marks)).product
        (independentTrials orientations)).mass (fun ω =>
          (event roleMask ω.1.1 && event markMask ω.1.2) && event orientationMask ω.2) := by
  let R := independentTrials roles
  let M := independentTrials marks
  let O := independentTrials orientations
  have hr := mass_ge_capped roles roleMask eta eta_nonneg eta_le role_count role_floor
  have hm := mass_ge_capped marks markMask unmarked unmarked_nonneg unmarked_le mark_count mark_floor
  have ho := mass_ge_capped orientations orientationMask ((1 : Rat) / 2)
    (by grind) (by grind) orientation_count orientation_floor
  calc
    _ ≤ (R.mass (event roleMask) * M.mass (event markMask)) * ((1 : Rat) / 2) ^ L := by
      apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg (by grind))
      exact Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right hr (Rat.pow_nonneg unmarked_nonneg))
        (Rat.mul_le_mul_of_nonneg_left hm (R.mass_nonneg _))
    _ ≤ (R.mass (event roleMask) * M.mass (event markMask)) * O.mass (event orientationMask) :=
      Rat.mul_le_mul_of_nonneg_left ho (Rat.mul_nonneg (R.mass_nonneg _) (M.mass_nonneg _))
    _ = _ := by
      have hRM := mass_product_and R M (event roleMask) (event markMask)
      have hO := mass_product_and (R.product M) O
        (fun ω => event roleMask ω.1 && event markMask ω.2) (event orientationMask)
      exact ((congrArg (fun a => a * O.mass (event orientationMask)) hRM).symm).trans hO.symm

end PermissionMask

end WeakTotalColoring

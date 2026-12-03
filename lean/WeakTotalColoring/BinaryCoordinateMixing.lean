import WeakTotalColoring.Conditioning
import WeakTotalColoring.RandomCut

namespace WeakTotalColoring.BinaryCoordinateMixing

open FiniteProbability

abbrev Word (n : Nat) := Fin n → Bool

/-- The probability of matching prescribed values in `n` independent fair bits. -/
def remainingWeight (n : Nat) : Rat := ((1 : Rat) / 2) ^ n

@[simp] theorem remainingWeight_zero : remainingWeight 0 = 1 := Rat.pow_zero _

theorem remainingWeight_succ (n : Nat) : remainingWeight (n + 1) = remainingWeight n / 2 := by
  unfold remainingWeight
  rw [Rat.pow_succ]
  grind [Rat.div_def]

theorem remainingWeight_pos (n : Nat) : 0 < remainingWeight n := by
  apply Rat.pow_pos
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)

theorem remainingWeight_mul_pow_two (n : Nat) : remainingWeight n * ((2 ^ n : Nat) : Rat) = 1 := by
  induction n with
  | zero => simp [Rat.mul_one]
  | succ n ih =>
    rw [remainingWeight_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat]
    grind [Rat.div_def]

theorem expectation_fairBit (f : Bool → Rat) :
    RandomCut.fairBit.expectation f = (f true + f false) / 2 := by
  unfold RandomCut.fairBit
  rw [expectation_bernoulli]
  grind [Rat.div_def]

theorem fairBit_eq_mass (b : Bool) :
    RandomCut.fairBit.mass (fun a => decide (a = b)) = 1 / 2 := by
  rw [mass, expectation_fairBit]
  cases b <;> simp [Rat.add_zero, Rat.zero_add]

theorem fairBit_xor_eq_mass (initial target : Bool) :
    RandomCut.fairBit.mass (fun flip => decide ((initial ^^ flip) = target)) = 1 / 2 := by
  have eq : (fun flip => decide ((initial ^^ flip) = target)) =
      fun flip => decide (flip = (initial ^^ target)) := by
    funext flip
    cases flip <;> cases initial <;> cases target <;> rfl
  rw [eq, fairBit_eq_mass]

/-- Exact probability of independent coordinate conditions of probability one half each. -/
theorem fairRectangle_mass {n : Nat} (tests : Fin n → Bool → Bool)
    (halves : ∀ i, RandomCut.fairBit.mass (tests i) = 1 / 2) :
    (RandomCut.law n).mass (rectangle tests) = remainingWeight n := by
  induction n with
  | zero => simp [rectangle]
  | succ n ih =>
    change (independentTrials (fun _ : Fin (n + 1) => RandomCut.fairBit)).mass (rectangle tests) = _
    rw [mass_independentTrials_succ]
    have row (head : Bool) : (RandomCut.law n).mass (fun tail => rectangle tests (Fin.cases head tail)) =
        (if tests 0 head then 1 else 0) * remainingWeight n := by
      simp only [rectangle, Fin.cases_zero, Fin.cases_succ]
      cases h : tests 0 head
      · simp [mass_const]
      · simpa [h] using ih (fun i => tests i.succ) (fun i => halves i.succ)
    change RandomCut.fairBit.expectation (fun head => (RandomCut.law n).mass
      (fun tail => rectangle tests (Fin.cases head tail))) = remainingWeight (n + 1)
    rw [funext row, expectation_mul_right, expectation_indicator, halves, remainingWeight_succ]
    grind [Rat.div_def]

def sameWord {n : Nat} (a b : Word n) : Bool := rectangle (fun i bit => decide (bit = b i)) a

@[simp] theorem sameWord_eq_true {n : Nat} (a b : Word n) : sameWord a b = true ↔ a = b := by
  rw [sameWord, rectangle_eq_true]
  constructor
  · intro h
    funext i
    exact of_decide_eq_true (h i)
  · rintro rfl i
    exact decide_eq_true rfl

def xorWord {n : Nat} (a flips : Word n) : Word n := fun i => a i ^^ flips i

theorem fairWord_mass {n : Nat} (target : Word n) :
    (RandomCut.law n).mass (fun outcome => sameWord outcome target) = remainingWeight n :=
  fairRectangle_mass (fun i bit => decide (bit = target i)) (fun i => fairBit_eq_mass (target i))

theorem fairXorWord_mass {n : Nat} (initial target : Word n) :
    (RandomCut.law n).mass (fun flips => sameWord (xorWord initial flips) target) = remainingWeight n := by
  have hevent : (fun flips => sameWord (xorWord initial flips) target) =
      rectangle (fun i coin => decide ((initial i ^^ coin) = target i)) := by
    funext flips
    apply Bool.eq_iff_iff.mpr
    rw [sameWord, rectangle_eq_true, rectangle_eq_true]
    rfl
  rw [hevent]
  exact fairRectangle_mass _ (fun i => fairBit_xor_eq_mass (initial i) (target i))

/-- The future kernel is zero for incompatible prefixes and otherwise `2⁻ⁿ`. -/
def collisionKernel (n : Nat) (agree : Bool) : Rat := if agree then remainingWeight n else 0

/-- Exact final-color probability with the processed prefix fixed. -/
theorem finalColor_mass {p n : Nat} (processed targetPrefix : Word p) (initial target : Word n) :
    (RandomCut.law n).mass (fun flips => sameWord processed targetPrefix &&
      sameWord (xorWord initial flips) target) = collisionKernel n (sameWord processed targetPrefix) := by
  cases h : sameWord processed targetPrefix
  · simp [mass_const, collisionKernel]
  · simpa [h, collisionKernel] using fairXorWord_mass initial target

/-- Exact probability that independent future flips produce equal final colors. -/
theorem finalEquality_mass {p n : Nat} (prefixA prefixB : Word p) (initialA initialB : Word n) :
    ((RandomCut.law n).product (RandomCut.law n)).mass (fun draw => sameWord prefixA prefixB &&
      sameWord (xorWord initialB draw.2) (xorWord initialA draw.1)) = collisionKernel n (sameWord prefixA prefixB) := by
  rw [mass_product]
  have row (flips : Word n) : (RandomCut.law n).mass (fun coins => sameWord prefixA prefixB &&
      sameWord (xorWord initialB coins) (xorWord initialA flips)) = collisionKernel n (sameWord prefixA prefixB) :=
    finalColor_mass prefixA prefixB initialB (xorWord initialA flips)
  rw [funext row, expectation_const]

private theorem product_mass_separate {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (e : A → Bool) (f : B → Bool) :
    (P.product Q).mass (fun draw => e draw.1 && f draw.2) = P.mass e * Q.mass f := by
  rw [mass_product]
  have row (a : A) : Q.mass (fun b => e a && f b) = (if e a then (1 : Rat) else 0) * Q.mass f := by
    cases e a <;> simp [mass_const]
  rw [funext row, expectation_mul_right, expectation_indicator]

private theorem product_mass_first {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (e : A → Bool) :
    (P.product Q).mass (fun draw => e draw.1) = P.mass e := by
  simpa only [Bool.and_true, mass_univ, Rat.mul_one] using product_mass_separate P Q e (fun _ => true)

private theorem product_fixed_prefix_mass {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (fixed check : A → Bool)
    (h : 0 < (P.product Q).mass (fun draw => fixed draw.1)) (b : Bool) (suffixEvent : B → Bool)
    (agrees : ∀ a, fixed a = true → check a = b) :
    ((P.product Q).condition (fun draw => fixed draw.1) h).mass (fun draw => check draw.1 && suffixEvent draw.2) =
      Q.mass (fun v => b && suffixEvent v) := by
  rw [mass_condition]
  have mask : (fun draw : A × B => fixed draw.1 && (check draw.1 && suffixEvent draw.2)) =
      fun draw => fixed draw.1 && (b && suffixEvent draw.2) := by
    funext draw
    cases hx : fixed draw.1
    · simp
    · rw [agrees draw.1 hx]
  rw [mask, product_mass_separate P Q fixed (fun v => b && suffixEvent v), product_mass_first P Q fixed]
  have hp : 0 < P.mass fixed := by rwa [product_mass_first P Q fixed] at h
  rw [Rat.mul_comm, Rat.mul_div_cancel (Rat.ne_of_gt hp)]

theorem fixedPrefix_mass_pos {p n : Nat} (fixed : Word p) :
    0 < ((RandomCut.law p).product (RandomCut.law n)).mass (fun draw => sameWord draw.1 fixed) := by
  rw [product_mass_first (RandomCut.law p) (RandomCut.law n) (fun word => sameWord word fixed), fairWord_mass]
  exact remainingWeight_pos p

/-- Conditioning a fair product on its actual positive-mass prefix leaves the suffix kernel. -/
theorem finalColor_given_prefix {p n : Nat} (fixed targetPrefix : Word p) (initial target : Word n) :
    (((RandomCut.law p).product (RandomCut.law n)).condition (fun draw => sameWord draw.1 fixed)
      (fixedPrefix_mass_pos fixed)).mass (fun draw => sameWord draw.1 targetPrefix &&
      sameWord (xorWord initial draw.2) target) = collisionKernel n (sameWord fixed targetPrefix) := by
  rw [product_fixed_prefix_mass (RandomCut.law p) (RandomCut.law n)
    (fun word => sameWord word fixed) (fun word => sameWord word targetPrefix)
    (fixedPrefix_mass_pos fixed) (sameWord fixed targetPrefix)
    (fun flips => sameWord (xorWord initial flips) target)]
  · exact finalColor_mass fixed targetPrefix initial target
  · intro word hw
    rw [(sameWord_eq_true word fixed).mp hw]

theorem fixedPrefixes_mass_pos {p n : Nat} (fixedA fixedB : Word p) :
    0 < (((RandomCut.law p).product (RandomCut.law p)).product ((RandomCut.law n).product (RandomCut.law n))).mass
      (fun draw => sameWord draw.1.1 fixedA && sameWord draw.1.2 fixedB) := by
  rw [product_mass_first ((RandomCut.law p).product (RandomCut.law p)) ((RandomCut.law n).product (RandomCut.law n))
    (fun pair => sameWord pair.1 fixedA && sameWord pair.2 fixedB),
    product_mass_separate (RandomCut.law p) (RandomCut.law p)
      (fun word => sameWord word fixedA) (fun word => sameWord word fixedB), fairWord_mass, fairWord_mass]
  exact Rat.mul_pos (remainingWeight_pos p) (remainingWeight_pos p)

/-- The equal-final-color kernel also holds after conditioning on both processed prefixes. -/
theorem finalEquality_given_prefixes {p n : Nat} (fixedA fixedB : Word p) (initialA initialB : Word n) :
    ((((RandomCut.law p).product (RandomCut.law p)).product ((RandomCut.law n).product (RandomCut.law n))).condition
      (fun draw => sameWord draw.1.1 fixedA && sameWord draw.1.2 fixedB) (fixedPrefixes_mass_pos fixedA fixedB)).mass
      (fun draw => sameWord draw.1.1 draw.1.2 &&
        sameWord (xorWord initialB draw.2.2) (xorWord initialA draw.2.1)) = collisionKernel n (sameWord fixedA fixedB) := by
  rw [product_fixed_prefix_mass ((RandomCut.law p).product (RandomCut.law p))
    ((RandomCut.law n).product (RandomCut.law n))
    (fun pair => sameWord pair.1 fixedA && sameWord pair.2 fixedB) (fun pair => sameWord pair.1 pair.2)
    (fixedPrefixes_mass_pos fixedA fixedB) (sameWord fixedA fixedB)
    (fun pair => sameWord (xorWord initialB pair.2) (xorWord initialA pair.1))]
  · exact finalEquality_mass fixedA fixedB initialA initialB
  · intro pair hp
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
    rw [(sameWord_eq_true _ _).mp ha, (sameWord_eq_true _ _).mp hb]

/-- The future kernel when the next bit has just been processed at both positions. -/
def afterRound (n : Nat) (agree bitA bitB coinA coinB : Bool) : Rat :=
  collisionKernel n (agree && decide ((bitA ^^ coinA) = (bitB ^^ coinB)))

theorem expected_equality_weight (n : Nat) (initial target : Bool) :
    RandomCut.fairBit.expectation (fun flip => collisionKernel n (decide ((initial ^^ flip) = target))) =
      remainingWeight (n + 1) := by
  let hit := fun flip => decide ((initial ^^ flip) = target)
  have scale : (fun flip => collisionKernel n (hit flip)) =
      fun flip => (if hit flip then (1 : Rat) else 0) * remainingWeight n := by
    funext flip
    cases hit flip <;> simp [collisionKernel]
  change RandomCut.fairBit.expectation (fun flip => collisionKernel n (hit flip)) = _
  rw [scale, expectation_mul_right, expectation_indicator]
  change RandomCut.fairBit.mass (fun flip => decide ((initial ^^ flip) = target)) * remainingWeight n = _
  rw [fairBit_xor_eq_mass, remainingWeight_succ]
  grind [Rat.div_def]

/-- With separate fair flips the expected post-round kernel equals the previous kernel. -/
theorem independent_round_kernel (n : Nat) (agree bitA bitB : Bool) :
    (RandomCut.fairBit.product RandomCut.fairBit).expectation
      (fun draw => afterRound n agree bitA bitB draw.1 draw.2) = collisionKernel (n + 1) agree := by
  cases agree
  · simp [afterRound, collisionKernel]
  · rw [expectation_product]
    have row (coinA : Bool) : RandomCut.fairBit.expectation
        (fun coinB => afterRound n true bitA bitB coinA coinB) = remainingWeight (n + 1) := by
      have heq : (fun coinB => afterRound n true bitA bitB coinA coinB) =
          fun coinB => collisionKernel n (decide ((bitB ^^ coinB) = (bitA ^^ coinA))) := by
        funext coinB
        simp only [afterRound, Bool.true_and]
        apply congrArg (collisionKernel n)
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        exact eq_comm
      rw [heq, expected_equality_weight]
    rw [funext row, expectation_const]
    rfl

/-- A shared coin preserves agreement of the two processed bits. -/
theorem shared_round_kernel (n : Nat) (agree bitA bitB : Bool) :
    RandomCut.fairBit.expectation (fun coin => afterRound n agree bitA bitB coin coin) =
      collisionKernel n (agree && decide (bitA = bitB)) := by
  have eq : (fun coin => afterRound n agree bitA bitB coin coin) =
      fun _ => collisionKernel n (agree && decide (bitA = bitB)) := by
    funext coin
    cases bitA <;> cases bitB <;> cases coin <;> rfl
  rw [eq, expectation_const]

/-- Replacing the two independent flips by a shared flip can increase the expected kernel by
    at most half the weight of matching the still-unexplored coordinates. -/
theorem shared_round_correction_le (n : Nat) (agree bitA bitB : Bool) :
    RandomCut.fairBit.expectation (fun coin => afterRound n agree bitA bitB coin coin) ≤
      (RandomCut.fairBit.product RandomCut.fairBit).expectation
        (fun draw => afterRound n agree bitA bitB draw.1 draw.2) + remainingWeight n / 2 := by
  rw [shared_round_kernel, independent_round_kernel]
  have hnonneg : 0 ≤ remainingWeight n / 2 :=
    remainingWeight_succ n ▸ Rat.le_of_lt (remainingWeight_pos (n + 1))
  cases agree
  · simpa [collisionKernel, Rat.zero_add] using hnonneg
  · by_cases same : bitA = bitB
    · simp only [same, eq_self, decide_true, Bool.and_self, collisionKernel, if_true, remainingWeight_succ]
      grind [Rat.div_def]
    · simpa [same, collisionKernel, remainingWeight_succ] using Rat.add_nonneg hnonneg hnonneg

/-- Summing the shared-coin corrections in reverse chronological order telescopes. -/
theorem correction_budget_sum (rounds : Nat) :
    ((List.range rounds).map (fun n => remainingWeight n / 2)).sum = 1 - remainingWeight rounds := by
  induction rounds with
  | zero => simp [Rat.sub_self]
  | succ rounds ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, remainingWeight_succ]
    simp only [List.map_cons, List.sum_cons]
    grind [Rat.div_def]

private theorem list_sum_le_of_each {A : Type u} (items : List A) (f g : A → Rat)
    (each : ∀ a ∈ items, f a ≤ g a) : (items.map f).sum ≤ (items.map g).sum := by
  induction items with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have ha := each a List.mem_cons_self
    have ht := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ha) (Rat.add_le_add_left.mpr ht)

/-- If a vertex shares at most one swap in each round, the sum of its positive corrections
    over the rounds is bounded by the available geometric budget, strictly below one. -/
theorem per_vertex_correction_lt_one {Partner : Type u} (rounds : Nat) (partners : Nat → List Partner)
    (correction : Nat → Partner → Rat) (onePerRound : ∀ n < rounds, (partners n).length ≤ 1)
    (perPartner : ∀ n < rounds, ∀ p ∈ partners n, correction n p ≤ remainingWeight n / 2) :
    ((List.range rounds).map (fun n => ((partners n).map (correction n)).sum)).sum < 1 := by
  have le := list_sum_le_of_each (List.range rounds) (fun n => ((partners n).map (correction n)).sum)
    (fun n => remainingWeight n / 2) (by
      intro n hn
      have hround := List.mem_range.mp hn
      have hsize := onePerRound n hround
      cases eq : partners n with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        rw [← remainingWeight_succ]
        exact Rat.le_of_lt (remainingWeight_pos (n + 1))
      | cons p tail =>
        have htail : tail = [] := by
          rw [eq, List.length_cons] at hsize
          exact List.length_eq_zero_iff.mp (by omega)
        have h := perPartner n hround p (by rw [eq]; exact List.mem_cons_self)
        simpa only [htail, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero] using h)
  rw [correction_budget_sum] at le
  apply Rat.not_le.mp
  intro h
  have impossible := Rat.le_trans h le
  have hp := remainingWeight_pos rounds
  grind

end WeakTotalColoring.BinaryCoordinateMixing

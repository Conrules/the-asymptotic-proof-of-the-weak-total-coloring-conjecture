import WeakTotalColoring.KempeRound
import WeakTotalColoring.MixingSchedule

namespace WeakTotalColoring.MixingPotentials

open FiniteProbability

universe u v

private def total {A : Type u} (items : List A) (f : A → Rat) : Rat := (items.map f).sum

@[simp] private theorem total_nil {A : Type u} (f : A → Rat) : total [] f = 0 := rfl

@[simp] private theorem total_cons {A : Type u} (x : A) (xs : List A) (f : A → Rat) :
    total (x :: xs) f = f x + total xs f := rfl

private theorem total_congr {A : Type u} (xs : List A) {f g : A → Rat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left eq]

private theorem total_add {A : Type u} (xs : List A) (f g : A → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => simp only [total_cons, ih]; grind

private theorem total_const {A : Type u} (xs : List A) (a : Rat) :
    total xs (fun _ => a) = (xs.length : Rat) * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [total_cons, ih, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul]
    rw [Rat.one_mul, Rat.add_comm]

private theorem total_scale {A : Type u} (xs : List A) (f : A → Rat) (c : Rat) :
    total xs (fun a => f a * c) = total xs f * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Rat.add_mul]

private theorem total_mono {A : Type u} (xs : List A) {f g : A → Rat} (le : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have head := le x List.mem_cons_self
    have tail := ih (fun y hy => le y (List.mem_cons_of_mem _ hy))
    exact Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr tail)

private theorem total_filter {A : Type u} (xs : List A) (pred : A → Bool) (f : A → Rat) :
    total (xs.filter pred) f = total xs (fun a => if pred a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : pred x <;> simp [h, ih, Rat.zero_add]

private theorem total_swap {A : Type u} {B : Type v} (as : List A) (bs : List B)
    (f : A → B → Rat) :
    total as (fun a => total bs (f a)) = total bs (fun b => total as (fun a => f a b)) := by
  induction as with
  | nil => simp [total_const]
  | cons a as ih => simp only [total_cons]; rw [total_add, ih]

private theorem total_single {A : Type u} [DecidableEq A] (xs : List A) (nd : xs.Nodup)
    (k : A) (hk : k ∈ xs) (value : Rat) :
    total xs (fun x => if x = k then value else 0) = value := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨away, ndTail⟩ := List.nodup_cons.mp nd
    by_cases eq : x = k
    · subst x
      simp only [total_cons]
      have tailZero : total xs (fun a => if a = k then value else 0) = total xs (fun _ => 0) :=
        total_congr xs (fun a ha => if_neg (fun h : a = k => away (h ▸ ha)))
      rw [tailZero]
      simp [total_const, Rat.add_zero]
    · have present := (List.mem_cons.mp hk).resolve_left (Ne.symm eq)
      simp [eq, ih ndTail present, Rat.zero_add]

private theorem expectation_total {A : Type u} {Ω : Type v} (P : FiniteProbability Ω)
    (items : List A) (f : A → Ω → Rat) :
    P.expectation (fun ω => total items (fun x => f x ω)) =
      total items (fun x => P.expectation (f x)) := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [total_cons]
    rw [P.expectation_add, ih]

private theorem expectation_coordinate {n : Nat} (i : Fin n) (f : Bool → Rat) :
    (RandomCut.law n).expectation (fun bits => f (bits i)) = RandomCut.fairBit.expectation f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    unfold RandomCut.law
    rw [expectation_independentTrials_succ]
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero, expectation_const]
    | succ i =>
      simp only [Fin.cases_succ]
      rw [show (independentTrials (fun _ : Fin n => RandomCut.fairBit)).expectation
        (fun bits => f (bits i)) = RandomCut.fairBit.expectation f from ih i]
      rw [expectation_const]

private theorem expectation_fair_choice (a b : Rat) :
    RandomCut.fairBit.expectation (fun bit => if bit then b else a) = (a + b) / 2 := by
  unfold RandomCut.fairBit
  rw [expectation_bernoulli, show 1 - (1 / 2 : Rat) = 1 / 2 by grind [Rat.div_def]]
  grind [Rat.div_def]

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]

variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

/-- Finite coordinates used by a simultaneous round. -/
abbrev Coin (G : Graph V) (D : Nat) := Fin ((D + 1) * G.vertices.length)

/-- The active endpoints of a single coin, independently of the test weights. -/
noncomputable def endpoints (coin : Coin G D) : List V :=
  G.vertices.filter fun x =>
    let c := old.missingColor regular x
    decide (KempeRound.coinIndex old partner x c = coin ∧ partner c ≠ c)

theorem mem_endpoints {coin : Coin G D} {x : V} :
    x ∈ endpoints old regular partner coin ↔
      KempeRound.coinIndex old partner x (old.missingColor regular x) = coin ∧
        partner (old.missingColor regular x) ≠ old.missingColor regular x := by
  simp [endpoints, G.mem_vertices]

theorem endpoints_length_le_two (involutive : ∀ c, partner (partner c) = c) (coin : Coin G D) :
    (endpoints old regular partner coin).length ≤ 2 := by
  obtain ⟨covered, _, size, covers⟩ := KempeRound.coin_affects_at_most_two old partner involutive regular coin
  apply Nat.le_trans _ size
  apply (List.filter_sublist.nodup G.vertices_nodup).length_le_of_subset
  intro x hx
  obtain ⟨key, moves⟩ := (mem_endpoints old regular partner).mp hx
  exact covers x key moves

variable (weights : V → Rat) (future : Fin (D + 1) → Rat)

/-- The potential of a weighted test for a specified future coefficient vector. -/
noncomputable def potential (coloring : EdgeColoring G (Fin (D + 1))) : Rat :=
  total G.vertices (fun x => weights x * future (coloring.missingColor regular x))

omit [DecidableEq V] in
theorem potential_nonneg (coloring : EdgeColoring G (Fin (D + 1)))
    (hWeight : ∀ x, 0 ≤ weights x) (hFuture : ∀ c, 0 ≤ future c) :
    0 ≤ potential regular weights future coloring := by
  have h := total_mono G.vertices (f := fun _ => 0)
    (g := fun x => weights x * future (coloring.missingColor regular x))
    (fun x _ => Rat.mul_nonneg (hWeight x) (hFuture _))
  simpa [total_const, potential] using h

/-- Fixed-point colors have a deterministic contribution to this round. -/
noncomputable def deterministicPart : Rat :=
  total G.vertices fun x =>
    let c := old.missingColor regular x
    if partner c = c then weights x * future c else 0

omit [DecidableEq V] in
theorem deterministicPart_nonneg (hWeight : ∀ x, 0 ≤ weights x)
    (hFuture : ∀ c, 0 ≤ future c) : 0 ≤ deterministicPart old regular partner weights future := by
  let f := fun x =>
    let c := old.missingColor regular x
    if partner c = c then weights x * future c else 0
  have h := total_mono G.vertices (f := fun _ => 0) (g := f) (fun x _ => by
    dsimp [f]
    split
    · exact Rat.mul_nonneg (hWeight x) (hFuture _)
    · exact Rat.le_refl)
  simpa [total_const, deterministicPart, f] using h

/-- The path contribution is a function of just its own bit. -/
noncomputable def pathContribution (coin : Coin G D) (bit : Bool) : Rat :=
  total (endpoints old regular partner coin) fun x =>
    let c := old.missingColor regular x
    weights x * future (if bit then partner c else c)

theorem pathContribution_bounded (involutive : ∀ c, partner (partner c) = c) (wMax : Rat)
    (hwMax : 0 ≤ wMax) (hweight : ∀ x, 0 ≤ weights x ∧ weights x ≤ wMax)
    (hfuture : ∀ c, 0 ≤ future c ∧ future c ≤ 1) (coin : Coin G D) (bit : Bool) :
    0 ≤ pathContribution old regular partner weights future coin bit ∧
      pathContribution old regular partner weights future coin bit ≤ 2 * wMax := by
  classical
  let xs := endpoints old regular partner coin
  let f := fun x =>
    let c := old.missingColor regular x
    weights x * future (if bit then partner c else c)
  have hTerm (x : V) : 0 ≤ f x ∧ f x ≤ wMax := by
    dsimp [f]
    exact ⟨Rat.mul_nonneg (hweight x).1 (hfuture _).1,
      Rat.le_trans (by simpa using Rat.mul_le_mul_of_nonneg_left (hfuture _).2 (hweight x).1)
        (hweight x).2⟩
  change 0 ≤ total xs f ∧ total xs f ≤ 2 * wMax
  constructor
  · have h := total_mono xs (f := fun _ => 0) (fun x _ => (hTerm x).1)
    simpa [total_const] using h
  · calc
      _ ≤ total xs (fun _ => wMax) := total_mono xs (fun x _ => (hTerm x).2)
      _ = (xs.length : Rat) * wMax := total_const xs wMax
      _ ≤ 2 * wMax := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (endpoints_length_le_two old regular partner involutive coin)) hwMax

/-- The weighted potential after a round is its fixed part plus the sum of
the one-coin path contributions. -/
theorem potential_recolor_eq (involutive : ∀ c, partner (partner c) = c) (bits : Coin G D → Bool) :
    potential regular weights future (KempeRound.recolor old partner involutive bits) =
      deterministicPart old regular partner weights future +
        total (List.finRange ((D + 1) * G.vertices.length))
          (fun coin => pathContribution old regular partner weights future coin (bits coin)) := by
  classical
  let coins := List.finRange ((D + 1) * G.vertices.length)
  let c := old.missingColor regular
  let key := fun x => KempeRound.coinIndex old partner x (c x)
  let item := fun (coin : Coin G D) x => weights x * future (if bits coin then partner (c x) else c x)
  have expand (coin : Coin G D) :
      pathContribution old regular partner weights future coin (bits coin) =
        total G.vertices (fun x => if key x = coin ∧ partner (c x) ≠ c x then item coin x else 0) := by
    simp only [pathContribution, endpoints, total_filter, decide_eq_true_eq, c, key, item]
  change _ = _ + total coins (fun coin => pathContribution old regular partner weights future coin (bits coin))
  simp only [expand]
  rw [total_swap]
  change total G.vertices (fun x => weights x *
    future ((KempeRound.recolor old partner involutive bits).missingColor regular x)) =
    total G.vertices (fun x => if partner (c x) = c x then weights x * future (c x) else 0) +
      total G.vertices (fun x => total coins fun coin =>
        if key x = coin ∧ partner (c x) ≠ c x then item coin x else 0)
  rw [← total_add]
  apply total_congr
  intro x _
  rw [KempeRound.recolor_missingColor]
  change item (key x) x = _
  by_cases fixed : partner (c x) = c x
  · simp [fixed, total_const, item, Rat.add_zero]
  · simp only [fixed, if_false, Rat.zero_add]
    rw [← total_single coins (List.nodup_finRange _) (key x) (List.mem_finRange _) (item (key x) x)]
    apply total_congr
    intro coin _
    by_cases eq : coin = key x
    · subst coin
      simp [fixed]
    · simp [eq, Ne.symm eq]

theorem potential_recolor_eq_ofFn (involutive : ∀ c, partner (partner c) = c) (bits : Coin G D → Bool) :
    potential regular weights future (KempeRound.recolor old partner involutive bits) =
      deterministicPart old regular partner weights future +
        (List.ofFn (fun coin => pathContribution old regular partner weights future coin (bits coin))).sum := by
  rw [potential_recolor_eq old regular partner weights future involutive]
  simp [total, List.finRange, List.map_ofFn, Function.comp_def]

/-- Pull the future color coefficients back through one fair pairing round. -/
def average (future : Fin (D + 1) → Rat) (partner : Fin (D + 1) → Fin (D + 1)) (c : Fin (D + 1)) : Rat :=
  (future c + future (partner c)) / 2

omit [DecidableEq V] in
theorem average_unit (unit : ∀ c, 0 ≤ future c ∧ future c ≤ 1) (c : Fin (D + 1)) :
    0 ≤ average future partner c ∧ average future partner c ≤ 1 := by
  unfold average
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.add_nonneg (unit c).1 (unit (partner c)).1)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)))
  · apply Rat.not_lt.mp
    intro tooLarge
    have tooLarge' := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mp tooLarge
    rw [Rat.one_mul] at tooLarge'
    have hle : future c + future (partner c) ≤ 2 := by
      have left := (Rat.add_le_add_right (c := future (partner c))).mpr (unit c).2
      have right := (Rat.add_le_add_left (c := (1 : Rat))).mpr (unit (partner c)).2
      exact Rat.le_trans left (Rat.le_trans right (by grind))
    exact Rat.not_lt.mpr hle tooLarge'

/-- Exact martingale relation for weighted missing-color potentials. -/
theorem expectation_potential_recolor (involutive : ∀ c, partner (partner c) = c) :
    (KempeRound.law G (D + 1)).expectation
      (fun bits => potential regular weights future (KempeRound.recolor old partner involutive bits)) =
      potential regular weights (average future partner) old := by
  change _ = total G.vertices (fun x => weights x * average future partner (old.missingColor regular x))
  simp only [potential, expectation_total]
  apply total_congr
  intro x _
  simp only [KempeRound.recolor_missingColor, expectation_mul_left, KempeRound.applyColor]
  let c := old.missingColor regular x
  let i := KempeRound.coinIndex old partner x c
  have eval (bit : Bool) :
      future (if bit then partner c else c) = (if bit then future (partner c) else future c) := by
    cases bit <;> rfl
  change weights x * (RandomCut.law _).expectation (fun bits => future
    (if bits i then partner c else c)) = _
  simp only [eval]
  exact congrArg (fun a => weights x * a)
    ((expectation_coordinate i (fun bit => if bit then future (partner c) else future c)).trans
      (expectation_fair_choice (future c) (future (partner c))))

/-- The mean of the independent path sum, plus the deterministic contribution,
is the old potential with averaged future coefficients. -/
theorem pathSum_mean (involutive : ∀ c, partner (partner c) = c) :
    deterministicPart old regular partner weights future +
      total (List.finRange ((D + 1) * G.vertices.length)) (fun i =>
        RandomCut.fairBit.expectation (pathContribution old regular partner weights future i)) =
      potential regular weights (average future partner) old := by
  rw [← expectation_potential_recolor old regular partner weights future involutive]
  simp only [potential_recolor_eq old regular partner weights future involutive, expectation_add,
    expectation_const, expectation_total]
  congr 1
  apply total_congr
  intro i _
  exact (expectation_coordinate i (pathContribution old regular partner weights future i)).symm

/-- A test reads a coin only if one of its active endpoints has nonzero weight. -/
def reads (coin : Coin G D) : Prop :=
  ∃ x ∈ endpoints old regular partner coin, weights x ≠ 0

/-- Event that the recolored test exceeds its target bound. -/
noncomputable def exceeds (involutive : ∀ c, partner (partner c) = c)
    (bound : Rat) (bits : Coin G D → Bool) : Bool :=
  decide (bound < potential regular weights future (KempeRound.recolor old partner involutive bits))

theorem exceeds_depends (involutive : ∀ c, partner (partner c) = c) (bound : Rat) :
    DependsOn (exceeds old regular partner weights future involutive bound) (reads old regular partner weights) := by
  intro a b agree
  unfold exceeds
  rw [potential_recolor_eq old regular partner weights future involutive,
    potential_recolor_eq old regular partner weights future involutive]
  have hsum : total (List.finRange ((D + 1) * G.vertices.length)) (fun i =>
      pathContribution old regular partner weights future i (a i)) =
      total (List.finRange ((D + 1) * G.vertices.length)) (fun i =>
        pathContribution old regular partner weights future i (b i)) := by
    apply total_congr
    intro i _
    by_cases used : reads old regular partner weights i
    · rw [agree i used]
    · unfold pathContribution
      apply total_congr
      intro x hx
      have zero : weights x = 0 := Classical.byContradiction fun nonzero => used ⟨x, hx, nonzero⟩
      simp [zero]
  rw [hsum]

section SimultaneousTests

variable {Test : Type v} [DecidableEq Test]

private theorem flatMap_length_le {A : Type u} {B : Type v} (xs : List A) (f : A → List B)
    (Bnd : Nat) (bounded : ∀ x ∈ xs, (f x).length ≤ Bnd) :
    (xs.flatMap f).length ≤ xs.length * Bnd := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ht := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have hh := bounded x List.mem_cons_self
    omega

variable (tests : List Test) (weight : Test → V → Rat)

/-- Enumerate potential neighbors of a weighted test through a nonzero-weight
vertex, one of the coin's at most two endpoints, and a test using that endpoint. -/
private noncomputable def dependentTests (i : Test) : List Test :=
  (G.vertices.filter (fun x => decide (weight i x ≠ 0))).flatMap fun x =>
    let key := KempeRound.coinIndex old partner x (old.missingColor regular x)
    (endpoints old regular partner key).flatMap fun y =>
      tests.filter (fun j => decide (weight j y ≠ 0))

omit [DecidableEq Test] in
private theorem dependentTests_length (involutive : ∀ c, partner (partner c) = c)
    (i : Test) (siteCap testCap : Nat)
    (sites : (G.vertices.filter (fun x => decide (weight i x ≠ 0))).length ≤ siteCap)
    (uses : ∀ x, (tests.filter (fun j => decide (weight j x ≠ 0))).length ≤ testCap) :
    (dependentTests old regular partner tests weight i).length ≤ siteCap * (2 * testCap) := by
  apply Nat.le_trans (flatMap_length_le _ _ (2 * testCap) ?_)
  · exact Nat.mul_le_mul_right _ sites
  · intro x _
    apply Nat.le_trans (flatMap_length_le _ _ testCap (fun y _ => uses y))
    exact Nat.mul_le_mul_right _ (endpoints_length_le_two old regular partner involutive _)

private noncomputable def testAdj (i j : Test) : Bool :=
  decide (j ≠ i ∧ j ∈ dependentTests old regular partner tests weight i)

private theorem testAdj_disjoint {i j : Test} (hj : j ∈ tests) (different : j ≠ i)
    (notAdjacent : testAdj old regular partner tests weight i j = false) :
    ∀ coin, reads old regular partner (weight i) coin → ¬ reads old regular partner (weight j) coin := by
  intro coin this other
  obtain ⟨x, hx, wx⟩ := this
  obtain ⟨y, hy, wy⟩ := other
  have key := ((mem_endpoints old regular partner).mp hx).1
  have neighbor : j ∈ dependentTests old regular partner tests weight i := by
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_filter.mpr ⟨G.mem_vertices x, decide_eq_true wx⟩, ?_⟩
    exact List.mem_flatMap.mpr ⟨y, key.symm ▸ hy,
      List.mem_filter.mpr ⟨hj, decide_eq_true wy⟩⟩
  have ht : testAdj old regular partner tests weight i j = true := decide_eq_true ⟨different, neighbor⟩
  rw [notAdjacent] at ht
  contradiction

/-- Enforce all weighted test bounds in a round from individual event masses.
Each test has at most `2 * siteCap * testCap` possible dependencies. -/
theorem exists_round_for_weighted_tests (involutive : ∀ c, partner (partner c) = c)
    (futures : Test → Fin (D + 1) → Rat) (bounds : Test → Rat) (p : Rat)
    (siteCap testCap : Nat) (nodup : tests.Nodup)
    (sites : ∀ i ∈ tests, (G.vertices.filter (fun x => decide (weight i x ≠ 0))).length ≤ siteCap)
    (uses : ∀ x, (tests.filter (fun j => decide (weight j x ≠ 0))).length ≤ testCap)
    (small : 4 * p * (((siteCap * (2 * testCap) : Nat) : Rat) + 1) ≤ 1)
    (masses : ∀ i ∈ tests, (KempeRound.law G (D + 1)).mass
      (exceeds old regular partner (weight i) (futures i) involutive (bounds i)) ≤ p) :
    ∃ bits : Coin G D → Bool, ∀ i ∈ tests, potential regular (weight i) (futures i)
      (KempeRound.recolor old partner involutive bits) ≤ bounds i := by
  let bad := fun i => exceeds old regular partner (weight i) (futures i) involutive (bounds i)
  let adj := testAdj old regular partner tests weight
  let support := fun i => reads old regular partner (weight i)
  have degree : ∀ i ∈ tests, (tests.filter (adj i)).length ≤ siteCap * (2 * testCap) := by
    intro i hi
    apply Nat.le_trans _ (dependentTests_length old regular partner tests weight involutive
      i siteCap testCap (sites i hi) uses)
    apply (List.filter_sublist.nodup nodup).length_le_of_subset
    intro j hj
    exact (of_decide_eq_true (List.mem_filter.mp hj).2 :
      j ≠ i ∧ j ∈ dependentTests old regular partner tests weight i).2
  obtain ⟨bits, good⟩ := exists_avoiding_of_bounded_local_dependencies
    (fun _ : Coin G D => RandomCut.fairBit) bad tests adj support p (siteCap * (2 * testCap))
    nodup small degree (fun i _ => exceeds_depends old regular partner (weight i) (futures i) involutive (bounds i))
    (fun _ _ _ hj ne na => testAdj_disjoint old regular partner tests weight hj ne na)
    masses
  refine ⟨bits, fun i hi => Rat.not_lt.mp ?_⟩
  have falseValue := good i hi
  exact fun h => by
    have trueValue : bad i bits = true := decide_eq_true h
    rw [falseValue] at trueValue
    contradiction

end SimultaneousTests

section FixedSchedule

variable {Test : Type v} [DecidableEq Test]

/-- Realize the averaging order in `MixingSchedule.applySchedule` by performing
the assigned swaps from the end of the list toward its start. -/
def executeRounds (old : EdgeColoring G (Fin (D + 1))) :
    List (Fin (D + 1) × (Coin G D → Bool)) → EdgeColoring G (Fin (D + 1))
  | [] => old
  | (shift, bits) :: earlier => KempeRound.recolorAtShift (executeRounds old earlier) shift bits

/-- The exact effect of applying the same affine potential bound in each round. -/
def repeatedBound (factor error start : Rat) : Nat → Rat
  | 0 => start
  | count + 1 => factor * repeatedBound factor error start count + error

theorem repeatedBound_mono (factor error : Rat) (hFactor : 0 ≤ factor) {start later : Rat}
    (hStart : start ≤ later) (count : Nat) :
    repeatedBound factor error start count ≤ repeatedBound factor error later count := by
  induction count with
  | zero => exact hStart
  | succ count ih => exact Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left ih hFactor)

/-- Iterate simultaneous weighted-test bounds along a fixed palette schedule. -/
theorem exists_schedule_for_weighted_tests
    (shifts : List (Fin (D + 1))) (tests : List Test) (weight : Test → V → Rat)
    (goal : Test → Fin (D + 1) → Rat) (unit : ∀ i ∈ tests, ∀ c, 0 ≤ goal i c ∧ goal i c ≤ 1)
    (factor : Rat) (hFactor : 0 ≤ factor) (error : Test → Rat) (p : Rat)
    (siteCap testCap : Nat) (nodup : tests.Nodup)
    (sites : ∀ i ∈ tests, (G.vertices.filter (fun x => decide (weight i x ≠ 0))).length ≤ siteCap)
    (uses : ∀ x, (tests.filter (fun j => decide (weight j x ≠ 0))).length ≤ testCap)
    (small : 4 * p * (((siteCap * (2 * testCap) : Nat) : Rat) + 1) ≤ 1)
    (masses : ∀ (coloring : EdgeColoring G (Fin (D + 1))) (shift : Fin (D + 1)) (i : Test), i ∈ tests →
      ∀ (f : Fin (D + 1) → Rat), (∀ c, 0 ≤ f c ∧ f c ≤ 1) →
        let partner := ModularPairing.partner shift
        let bound := factor * potential regular (weight i) (average f partner) coloring + error i
        (KempeRound.law G (D + 1)).mass (exceeds coloring regular partner (weight i) f
          (ModularPairing.partner_involution shift) bound) ≤ p) :
    ∃ assignments : List (Fin (D + 1) × (Coin G D → Bool)), assignments.map Prod.fst = shifts ∧
      ∀ i ∈ tests, potential regular (weight i) (goal i) (executeRounds old assignments) ≤
        repeatedBound factor (error i)
          (potential regular (weight i) (MixingSchedule.applySchedule shifts goal i) old) shifts.length := by
  induction shifts generalizing goal with
  | nil =>
    exact ⟨[], rfl, fun _ _ => Rat.le_refl⟩
  | cons shift tail ih =>
    let partner := ModularPairing.partner shift
    let future := fun i => average (goal i) partner
    let involutive := ModularPairing.partner_involution shift
    obtain ⟨earlier, earlierShifts, earlierBounds⟩ :=
      ih future (fun i hi c => average_unit partner (goal i) (unit i hi) c)
    let current := executeRounds old earlier
    let budget := fun i => factor * potential regular (weight i) (future i) current + error i
    have hMass : ∀ i ∈ tests, (KempeRound.law G (D + 1)).mass
        (exceeds current regular partner (weight i) (goal i) involutive (budget i)) ≤ p :=
      fun i hi => masses current shift i hi (goal i) (unit i hi)
    obtain ⟨bits, newBounds⟩ := exists_round_for_weighted_tests current regular partner tests weight
      involutive goal budget p siteCap testCap nodup sites uses small hMass
    refine ⟨(shift, bits) :: earlier, by simp [earlierShifts], ?_⟩
    intro i hi
    exact Rat.le_trans (newBounds i hi) (Rat.add_le_add_right.mpr
      (Rat.mul_le_mul_of_nonneg_left (earlierBounds i hi) hFactor))

end FixedSchedule

section GroupInitialization

variable {Test : Type v}

/-- Indicator function of a tested palette group. -/
def groupIndicator (colors : Test → List (Fin (D + 1))) (i : Test) (c : Fin (D + 1)) : Rat :=
  if c ∈ colors i then 1 else 0

theorem groupIndicator_unit (colors : Test → List (Fin (D + 1))) (i : Test) (c : Fin (D + 1)) :
    0 ≤ groupIndicator colors i c ∧ groupIndicator colors i c ≤ 1 := by
  unfold groupIndicator
  split <;> decide

private theorem groupIndicator_eq_sum (colors : Test → List (Fin (D + 1))) (i : Test)
    (nd : (colors i).Nodup) (c : Fin (D + 1)) :
    groupIndicator colors i c = total (colors i) (fun a => if c = a then 1 else 0) := by
  unfold groupIndicator
  by_cases chosen : c ∈ colors i
  · rw [if_pos chosen]
    calc
      1 = total (colors i) (fun a => if a = c then 1 else 0) :=
        (total_single (colors i) nd c chosen 1).symm
      _ = _ := total_congr (colors i) (fun a _ => by
        by_cases eq : a = c
        · simp [eq]
        · simp [eq, Ne.symm eq])
  · rw [if_neg chosen]
    have h := total_congr (colors i) (g := fun _ => 0) (f := fun a => if c = a then 1 else 0)
      (fun a ha => if_neg (fun eq : c = a => chosen (eq.symm ▸ ha)))
    simpa [total_const] using h.symm

private theorem average_total (shift : Fin (D + 1)) (colors : List (Fin (D + 1)))
    (vectors : Fin (D + 1) → Fin (D + 1) → Rat) (c : Fin (D + 1)) :
    ModularPairing.average shift (fun row => total colors (fun col => vectors col row)) c =
      total colors (fun col => ModularPairing.average shift (vectors col) c) := by
  simp only [ModularPairing.average, Rat.div_def, total_scale, total_add]

private theorem applySchedule_total (shifts : List (Fin (D + 1))) (colors : Test → List (Fin (D + 1)))
    (vectors : Fin (D + 1) → Fin (D + 1) → Rat) (i : Test) (c : Fin (D + 1)) :
    MixingSchedule.applySchedule shifts (fun i row => total (colors i) (fun col => vectors col row)) i c =
      total (colors i) (fun col => MixingSchedule.applySchedule shifts vectors col c) := by
  induction shifts generalizing vectors with
  | nil => rfl
  | cons shift tail ih =>
    have move : MixingSchedule.averageFamily shift (fun i row => total (colors i) (fun col => vectors col row)) =
        fun i row => total (colors i) (fun col => MixingSchedule.averageFamily shift vectors col row) := by
      funext i row
      exact average_total shift (colors i) vectors row
    simp only [MixingSchedule.applySchedule]
    rw [move]
    exact ih _

/-- The total vertex weight appearing in a test. -/
def weightMass (G : Graph V) (weight : V → Rat) : Rat := total G.vertices weight

omit [DecidableEq V] in
/-- A uniform pointwise transition cap bounds a group's initial weighted
potential by its size times the cap and the total vertex weight. -/
theorem initial_group_potential_le (shifts : List (Fin (D + 1)))
    (colors : Test → List (Fin (D + 1))) (nd : ∀ i, (colors i).Nodup) (i : Test)
    (weight : V → Rat) (nonneg : ∀ x, 0 ≤ weight x) (entryCap : Rat)
    (transitionCap : ∀ col row, MixingSchedule.transition shifts col row ≤ entryCap) :
    potential regular weight (MixingSchedule.applySchedule shifts (groupIndicator colors) i) old ≤
      weightMass G weight * (((colors i).length : Rat) * entryCap) := by
  have expand : groupIndicator colors = fun i row =>
      total (colors i) (fun col => if row = col then 1 else 0) := by
    funext i c
    exact groupIndicator_eq_sum colors i (nd i) c
  have one (c : Fin (D + 1)) :
      MixingSchedule.applySchedule shifts (groupIndicator colors) i c ≤ ((colors i).length : Rat) * entryCap := by
    rw [expand, applySchedule_total, ← total_const]
    exact total_mono _ (fun col _ => transitionCap col c)
  unfold potential weightMass
  rw [← total_scale]
  exact total_mono _ (fun x _ => Rat.mul_le_mul_of_nonneg_left
    (one (old.missingColor regular x)) (nonneg x))

end GroupInitialization

end WeakTotalColoring.MixingPotentials

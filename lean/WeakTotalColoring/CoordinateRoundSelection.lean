import WeakTotalColoring.CoordinateKempeMixing

namespace WeakTotalColoring.CoordinateKempeMixing

open FiniteProbability

universe u v

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]

private theorem flatMap_length_le {A : Type u} {B : Type v} (rows : List A) (f : A → List B)
    (cap : Nat) (bounded : ∀ a ∈ rows, (f a).length ≤ cap) :
    (rows.flatMap f).length ≤ rows.length * cap := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have front := bounded a List.mem_cons_self
    have rest := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    omega

theorem flatMap_pairs_nodup {A : Type u} {B : Type v} (rows : List A) (columns : List B)
    (ndA : rows.Nodup) (ndB : columns.Nodup) :
    (rows.flatMap (fun a => columns.map (a, ·))).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons a rows ih =>
    obtain ⟨away, ndTail⟩ := List.nodup_cons.mp ndA
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ndB.imp (fun h eq => h (congrArg Prod.snd eq))),
      ih ndTail, ?_⟩
    intro p hp q hq eq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a', listed, row⟩ := List.mem_flatMap.mp hq
    obtain ⟨b', _, equal⟩ := List.mem_map.mp row
    have same : a' = a := congrArg Prod.fst (equal.trans eq.symm)
    exact away (same ▸ listed)

section ScopeLLL

variable {Test : Type v} [DecidableEq Test]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (coordinate : Nat)
variable (tests : List Test) (scope : Test → List V)

private def scopeReads (test : Test) (coin : MixingPotentials.Coin G D) : Prop :=
  ∃ x ∈ scope test, x ∈ MixingPotentials.endpoints old regular (partner coordinate) coin

private noncomputable def scopeNeighbors (test : Test) : List Test :=
  (scope test).flatMap fun x =>
    (MixingPotentials.endpoints old regular (partner coordinate) (missingCoin old regular coordinate x)).flatMap
      fun y => tests.filter (fun j => decide (y ∈ scope j))

omit [DecidableEq Test] in
private theorem scopeNeighbors_length (test : Test) (scopeCap incidenceCap : Nat)
    (bounded : (scope test).length ≤ scopeCap)
    (incidences : ∀ x, (tests.filter (fun j => decide (x ∈ scope j))).length ≤ incidenceCap) :
    (scopeNeighbors old regular coordinate tests scope test).length ≤ scopeCap * (2 * incidenceCap) := by
  apply Nat.le_trans (flatMap_length_le _ _ (2 * incidenceCap) ?_)
  · exact Nat.mul_le_mul_right _ bounded
  · intro x _
    apply Nat.le_trans (flatMap_length_le _ _ incidenceCap (fun y _ => incidences y))
    exact Nat.mul_le_mul_right _ (MixingPotentials.endpoints_length_le_two old regular
      (partner coordinate) (partner_involutive coordinate) _)

/-- One local-lemma selection for mixed tests, using only their scopes and
the two active endpoints of every coin. -/
theorem exists_avoiding_of_scopes
    (bad : Test → (MixingPotentials.Coin G D → Bool) → Bool) (p : Rat)
    (scopeCap incidenceCap : Nat) (nd : tests.Nodup)
    (bounded : ∀ i ∈ tests, (scope i).length ≤ scopeCap)
    (incidences : ∀ x, (tests.filter (fun j => decide (x ∈ scope j))).length ≤ incidenceCap)
    (small : 4 * p * (((scopeCap * (2 * incidenceCap) : Nat) : Rat) + 1) ≤ 1)
    (depends : ∀ i ∈ tests, DependsOn (bad i) (scopeReads old regular coordinate scope i))
    (masses : ∀ i ∈ tests, (KempeRound.law G (D + 1)).mass (bad i) ≤ p) :
    ∃ bits, ∀ i ∈ tests, bad i bits = false := by
  classical
  let adj := fun i j => decide (j ≠ i ∧ j ∈ scopeNeighbors old regular coordinate tests scope i)
  have hdegree (i : Test) (hi : i ∈ tests) : (tests.filter (adj i)).length ≤ scopeCap * (2 * incidenceCap) := by
    apply Nat.le_trans _ (scopeNeighbors_length old regular coordinate tests scope i scopeCap incidenceCap
      (bounded i hi) incidences)
    apply (List.filter_sublist.nodup nd).length_le_of_subset
    intro j hj
    exact (of_decide_eq_true (List.mem_filter.mp hj).2 :
      j ≠ i ∧ j ∈ scopeNeighbors old regular coordinate tests scope i).2
  have hdisjoint (i j : Test) (hj : j ∈ tests) (ne : j ≠ i) (na : adj i j = false) (coin : MixingPotentials.Coin G D)
      (usedI : scopeReads old regular coordinate scope i coin) :
      ¬ scopeReads old regular coordinate scope j coin := by
    rintro ⟨y, hy, yCoin⟩
    obtain ⟨x, hx, xCoin⟩ := usedI
    have eq : missingCoin old regular coordinate x = coin := ((MixingPotentials.mem_endpoints old regular _).mp xCoin).1
    have member : j ∈ scopeNeighbors old regular coordinate tests scope i := List.mem_flatMap.mpr
      ⟨x, hx, List.mem_flatMap.mpr ⟨y, eq.symm ▸ yCoin, List.mem_filter.mpr ⟨hj, decide_eq_true hy⟩⟩⟩
    have yes : adj i j = true := decide_eq_true ⟨ne, member⟩
    rw [na] at yes
    contradiction
  exact exists_avoiding_of_bounded_local_dependencies (fun _ : MixingPotentials.Coin G D => RandomCut.fairBit)
    bad tests adj (scopeReads old regular coordinate scope) p (scopeCap * (2 * incidenceCap)) nd small hdegree
    depends (fun i _ j hj ne na => hdisjoint i j hj ne na) masses

end ScopeLLL

/-- At this round only groups with a coordinate left to expose need
concentration tests. -/
def activeGroups (D coordinate : Nat) : List Nat :=
  (binaryExponents (D + 1)).filter (fun group => decide (coordinate < group))

theorem activeGroups_lt {coordinate group : Nat} (h : group ∈ activeGroups D coordinate) :
    coordinate < group := of_decide_eq_true (List.mem_filter.mp h).2

private def collisionTests (G : Graph V) (D coordinate : Nat) : List (V × Nat) :=
  G.vertices.flatMap (fun v => (activeGroups D coordinate).map (v, ·))

private theorem collisionTests_scopeBound (regular : G.Regular D) (coordinate : Nat) (x : V) :
    ((collisionTests G D coordinate).filter (fun p => decide (x ∈ scoreScope G p.1))).length ≤
      (D + D * D) * (activeGroups D coordinate).length := by
  let groups := activeGroups D coordinate
  let rows := fun (v : V) => groups.map (v, ·)
  have nd : (collisionTests G D coordinate).Nodup :=
    flatMap_pairs_nodup G.vertices groups G.vertices_nodup (List.filter_sublist.nodup (binaryExponents_nodup _))
  have bound : ((scoreScope G x).flatMap rows).length ≤ (D + D * D) * groups.length := by
    apply Nat.le_trans (flatMap_length_le _ _ groups.length (fun _ _ => by simp [rows]))
    exact Nat.mul_le_mul_right _ (scoreScope_length regular x)
  apply Nat.le_trans _ bound
  apply (List.filter_sublist.nodup nd).length_le_of_subset
  rintro ⟨v, g⟩ hs
  obtain ⟨listed, scope⟩ := List.mem_filter.mp hs
  obtain ⟨root, _, row⟩ := List.mem_flatMap.mp listed
  obtain ⟨group, groupMem, eq⟩ := List.mem_map.mp row
  have atScope : v ∈ scoreScope G x := scoreScope_symm (of_decide_eq_true scope)
  have equal : group = g := congrArg Prod.snd eq
  exact List.mem_flatMap.mpr ⟨v, atScope, List.mem_map.mpr ⟨g, equal ▸ groupMem, rfl⟩⟩

section MixedRound

variable {Test : Type v} [DecidableEq Test]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (coordinate : Nat)
variable (tests : List Test) (weights : Test → V → Rat) (targets : Test → Fin (D + 1))

def weightScope (i : Test) : List V :=
  G.vertices.filter (fun x => decide (weights i x ≠ 0))

omit [DecidableEq V] [DecidableEq Test] in
private theorem mem_weightScope (i : Test) (x : V) :
    x ∈ weightScope (G := G) weights i ↔ weights i x ≠ 0 := by simp [weightScope, G.mem_vertices]

/-- Select one coordinate round that satisfies all weighted singleton tests and
all active-group collision tests simultaneously. -/
theorem exists_mixed_round
    (weightBound : Test → Rat) (collisionBound : V → Nat → Rat)
    (p : Rat) (sites incidences : Nat) (nd : tests.Nodup)
    (bounded : ∀ i ∈ tests, (weightScope (G := G) weights i).length ≤ sites)
    (reuse : ∀ x, (tests.filter (fun i => decide (weights i x ≠ 0))).length ≤ incidences)
    (small : let deg := max sites (D + D * D) *
        (2 * (incidences + (D + D * D) * (activeGroups D coordinate).length))
      4 * p * ((deg : Rat) + 1) ≤ 1)
    (weightMass : ∀ i ∈ tests, (KempeRound.law G (D + 1)).mass
      (MixingPotentials.exceeds old regular (partner coordinate) (weights i)
        (kernel (coordinate + 1) (targets i)) (partner_involutive coordinate) (weightBound i)) ≤ p)
    (collisionMass : ∀ v group, group ∈ activeGroups D coordinate →
      (KempeRound.law G (D + 1)).mass
        (groupScoreExceeds old regular coordinate group v (collisionBound v group)) ≤ p) :
    ∃ bits : MixingPotentials.Coin G D → Bool,
      (∀ i ∈ tests, MixingPotentials.potential regular (weights i) (kernel (coordinate + 1) (targets i))
        (recolor old coordinate bits) ≤ weightBound i) ∧
      (∀ v group, group ∈ activeGroups D coordinate →
        groupScore (recolor old coordinate bits) regular (coordinate + 1) group v ≤ collisionBound v group) := by
  let collider := collisionTests G D coordinate
  let combined := tests.map (Sum.inl : Test → Test ⊕ (V × Nat)) ++ collider.map Sum.inr
  let scope : Test ⊕ (V × Nat) → List V := fun i => match i with
    | .inl j => weightScope (G := G) weights j
    | .inr p => scoreScope G p.1
  let bad : Test ⊕ (V × Nat) → (MixingPotentials.Coin G D → Bool) → Bool := fun i => match i with
    | .inl j => MixingPotentials.exceeds old regular (partner coordinate) (weights j)
        (kernel (coordinate + 1) (targets j)) (partner_involutive coordinate) (weightBound j)
    | .inr (v, group) => groupScoreExceeds old regular coordinate group v (collisionBound v group)
  have colliderND : collider.Nodup := flatMap_pairs_nodup G.vertices (activeGroups D coordinate)
    G.vertices_nodup (List.filter_sublist.nodup (binaryExponents_nodup _))
  have combinedND : combined.Nodup := by
    unfold combined
    rw [List.nodup_append]
    exact ⟨List.pairwise_map.mpr (nd.imp (fun ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (colliderND.imp (fun ne eq => ne (Sum.inr.inj eq))),
      fun a ha b hb eq => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
        contradiction⟩
  have member (i : Test) : Sum.inl i ∈ combined ↔ i ∈ tests := by simp [combined]
  have memberPair (pair : V × Nat) :
      Sum.inr pair ∈ combined ↔ pair.2 ∈ activeGroups D coordinate := by
    rcases pair with ⟨v, g⟩
    simp [combined, collider, collisionTests, G.mem_vertices]
  have hscope (i : Test ⊕ (V × Nat)) (hi : i ∈ combined) :
      (scope i).length ≤ max sites (D + D * D) := by
    cases i with
    | inl i => exact Nat.le_trans (bounded i ((member i).mp hi)) (Nat.le_max_left _ _)
    | inr i => exact Nat.le_trans (scoreScope_length regular i.1) (Nat.le_max_right _ _)
  have hIncidence (x : V) :
      (combined.filter (fun j => decide (x ∈ scope j))).length ≤
        incidences + (D + D * D) * (activeGroups D coordinate).length := by
    have weightsEq : (fun j => decide (x ∈ scope (.inl j))) = (fun j => decide (weights j x ≠ 0)) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp [scope, mem_weightScope]
    simp only [combined, List.filter_append, List.filter_map, List.length_append, List.length_map, Function.comp_def]
    rw [weightsEq]
    exact Nat.add_le_add (reuse x) (collisionTests_scopeBound regular coordinate x)
  have hRead (i : Test ⊕ (V × Nat)) (hi : i ∈ combined) :
      DependsOn (bad i) (scopeReads old regular coordinate scope i) := by
    cases i with
    | inl i =>
      intro a b eq
      apply MixingPotentials.exceeds_depends old regular (partner coordinate) (weights i)
        (kernel (coordinate + 1) (targets i)) (partner_involutive coordinate) (weightBound i) a b
      rintro coin ⟨x, endpoint, weight⟩
      exact eq coin ⟨x, (mem_weightScope (G := G) weights i x).mpr weight, endpoint⟩
    | inr pair =>
      exact groupScoreExceeds_depends old regular coordinate pair.2 pair.1 (activeGroups_lt ((memberPair pair).mp hi))
        (collisionBound pair.1 pair.2)
  have hMass (i : Test ⊕ (V × Nat)) (hi : i ∈ combined) : (KempeRound.law G (D + 1)).mass (bad i) ≤ p := by
    cases i with
    | inl i => exact weightMass i ((member i).mp hi)
    | inr i => exact collisionMass i.1 i.2 ((memberPair i).mp hi)
  obtain ⟨bits, good⟩ := exists_avoiding_of_scopes old regular coordinate combined scope bad p
    (max sites (D + D * D)) (incidences + (D + D * D) * (activeGroups D coordinate).length)
    combinedND hscope hIncidence small hRead hMass
  refine ⟨bits, ?_, ?_⟩
  · intro i hi
    apply Rat.not_lt.mp
    intro greater
    have rejected := good (.inl i) ((member i).mpr hi)
    have hit : bad (.inl i) bits = true := decide_eq_true greater
    rw [rejected] at hit
    contradiction
  · intro v group hg
    apply Rat.not_lt.mp
    intro greater
    have rejected := good (.inr (v, group)) ((memberPair (v,group)).mpr hg)
    have hit : bad (.inr (v,group)) bits = true := decide_eq_true greater
    rw [rejected] at hit
    contradiction

end MixedRound

section HistorySelection

variable {Test : Type v}
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (tests : List Test) (weights : Test → V → Rat) (targets : Test → Fin (D + 1))
variable (factor : Rat) (additive : Test → Rat) (error : Rat)

/-- The single-round bounds used to propagate all weighted and collision tests. -/
def RoundGood (current : EdgeColoring G (Fin (D + 1))) (coordinate : Nat)
    (bits : MixingPotentials.Coin G D → Bool) : Prop :=
  (∀ i ∈ tests,
    MixingPotentials.potential regular (weights i) (kernel (coordinate + 1) (targets i))
      (recolor current coordinate bits) ≤
    factor * MixingPotentials.potential regular (weights i) (kernel coordinate (targets i)) current + additive i) ∧
  ∀ v group, group ∈ activeGroups D coordinate →
    groupScore (recolor current coordinate bits) regular (coordinate + 1) group v ≤
      (KempeRound.law G (D + 1)).expectation
        (fun draw => groupScore (recolor current coordinate draw) regular (coordinate + 1) group v) + error

/-- Good bounds are evaluated at their actual states along the history. -/
def HistoryGood (history : Nat → MixingPotentials.Coin G D → Bool) (rounds : Nat) : Prop :=
  ∀ coordinate < rounds,
    RoundGood regular tests weights targets factor additive error (coloringAfter old history coordinate)
      coordinate (history coordinate)

private theorem coloringAfter_congr_prefix (a b : Nat → MixingPotentials.Coin G D → Bool) (t : Nat)
    (agree : ∀ j < t, a j = b j) : coloringAfter old a t = coloringAfter old b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have same := ih (fun j hj => agree j (Nat.lt_trans hj (Nat.lt_succ_self t)))
    simp only [coloringAfter]
    rw [same, agree t (Nat.lt_succ_self t)]

/-- Any extension rule valid on good prefixes yields a complete chosen history. -/
theorem exists_history_of_round_extension (rounds : Nat)
    (extend : ∀ history coordinate, coordinate < rounds →
      HistoryGood old regular tests weights targets factor additive error history coordinate →
      ∃ bits, RoundGood regular tests weights targets factor additive error (coloringAfter old history coordinate)
        coordinate bits) :
    ∃ history, HistoryGood old regular tests weights targets factor additive error history rounds := by
  have aux : ∀ limit ≤ rounds, ∃ history,
      HistoryGood old regular tests weights targets factor additive error history limit := by
    intro limit
    induction limit with
    | zero => exact fun _ => ⟨fun _ _ => false, fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)⟩
    | succ t ih =>
      intro bound
      obtain ⟨base, good⟩ := ih (Nat.le_trans (Nat.le_succ t) bound)
      obtain ⟨bits, next⟩ := extend base t (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) bound) good
      let history := fun j => if j = t then bits else base j
      refine ⟨history, ?_⟩
      intro j hj
      have hBefore (k : Nat) (hk : k < j) : history k = base k := by
        have different : k ≠ t := by omega
        simp [history, different]
      rw [coloringAfter_congr_prefix old history base j hBefore]
      by_cases eq : j = t
      · subst j
        simpa [history] using next
      · have earlier : j < t := by omega
        simpa [history, eq] using good j earlier
  exact aux rounds (Nat.le_refl _)

/-- The weighted-test cap grows by its fixed affine recurrence at each step. -/
theorem weightedPotential_of_good_history
    (history : Nat → MixingPotentials.Coin G D → Bool) (rounds : Nat)
    (good : HistoryGood old regular tests weights targets factor additive error history rounds)
    (factorNonneg : 0 ≤ factor) (i : Test) (hi : i ∈ tests) :
    MixingPotentials.potential regular (weights i) (kernel rounds (targets i)) (coloringAfter old history rounds) ≤
      MixingPotentials.repeatedBound factor (additive i)
        (MixingPotentials.potential regular (weights i) (kernel 0 (targets i)) old) rounds := by
  induction rounds with
  | zero => exact Rat.le_refl
  | succ t ih =>
    have before := ih (fun j hj => good j (Nat.lt_trans hj (Nat.lt_succ_self t)))
    have one := (good t (Nat.lt_succ_self t)).1 i hi
    exact Rat.le_trans one (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left before factorNonneg))

private noncomputable def correctionSum (history : Nat → MixingPotentials.Coin G D → Bool) (v : V) (rounds : Nat) : Rat :=
  ((List.range rounds).map (fun j => localCorrection (coloringAfter old history j) regular j v)).sum

private theorem correctionSum_succ (history : Nat → MixingPotentials.Coin G D → Bool) (v : V) (rounds : Nat) :
    correctionSum old regular history v (rounds + 1) = correctionSum old regular history v rounds +
      localCorrection (coloringAfter old history rounds) regular rounds v := by
  simp [correctionSum, List.range_succ, List.map_append, List.sum_append, Rat.add_zero]

private theorem localPotential_of_good_history_aux
    (history : Nat → MixingPotentials.Coin G D → Bool) (rounds : Nat)
    (good : HistoryGood old regular tests weights targets factor additive error history rounds)
    (errorNonneg : 0 ≤ error) (v : V) :
    localPotential (coloringAfter old history rounds) regular rounds v ≤
      localPotential old regular 0 v + correctionSum old regular history v rounds +
        (rounds : Rat) * (((binaryExponents (D + 1)).length : Rat) * error) := by
  induction rounds with
  | zero =>
    simp [coloringAfter, correctionSum, Rat.zero_mul, Rat.add_zero]
  | succ t ih =>
    have before := ih (fun j hj => good j (Nat.lt_trans hj (Nat.lt_succ_self t)))
    have pass := (good t (Nat.lt_succ_self t)).2
    have lists (group : Nat) (hg : group ∈ binaryExponents (D + 1)) (active : t < group) :
        group ∈ activeGroups D t := List.mem_filter.mpr ⟨hg, decide_eq_true active⟩
    have one := localPotential_update (coloringAfter old history t) regular t v (history t) error errorNonneg
      (fun group hg active => pass v group (lists group hg active))
    have grow := Rat.le_trans one (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr before))
    change localPotential (recolor (coloringAfter old history t) t (history t)) regular (t + 1) v ≤ _
    rw [correctionSum_succ, Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
    grind

/-- Cumulative collision error is one group error per round, plus a single
degree-sized total correction across the whole history. -/
theorem localPotential_of_good_history
    (history : Nat → MixingPotentials.Coin G D → Bool) (rounds : Nat)
    (good : HistoryGood old regular tests weights targets factor additive error history rounds)
    (errorNonneg : 0 ≤ error) (v : V) :
    localPotential (coloringAfter old history rounds) regular rounds v ≤
      localPotential old regular 0 v + (G.degree v : Rat) +
        (rounds : Rat) * (((binaryExponents (D + 1)).length : Rat) * error) := by
  apply Rat.le_trans (localPotential_of_good_history_aux old regular tests weights targets factor additive error
    history rounds good errorNonneg v)
  exact Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr (total_localCorrection_le_degree regular old history v rounds))

/-- Every next-group mean is bounded by the initial total, degree reserve,
and the already incurred round errors. -/
theorem next_group_mean_of_good_history
    (history : Nat → MixingPotentials.Coin G D → Bool) (rounds : Nat)
    (good : HistoryGood old regular tests weights targets factor additive error history rounds)
    (errorNonneg : 0 ≤ error) (v : V) (group : Nat) (listed : group ∈ binaryExponents (D + 1)) :
    (KempeRound.law G (D + 1)).expectation (fun bits =>
      groupScore (recolor (coloringAfter old history rounds) rounds bits) regular (rounds + 1) group v) ≤
      localPotential old regular 0 v + (G.degree v : Rat) +
        (rounds : Rat) * (((binaryExponents (D + 1)).length : Rat) * error) := by
  let current := coloringAfter old history rounds
  have mean := Rat.le_trans (expected_groupScore_le_expected_total current regular rounds group v listed)
    (expected_localPotential_le current regular rounds v)
  have prev := localPotential_of_good_history_aux old regular tests weights targets factor additive error
    history rounds good errorNonneg v
  have correction : correctionSum old regular history v (rounds + 1) ≤ (G.degree v : Rat) :=
    total_localCorrection_le_degree regular old history v (rounds + 1)
  rw [correctionSum_succ] at correction
  have all := Rat.le_trans mean (Rat.add_le_add_right.mpr prev)
  grind

end HistorySelection

end WeakTotalColoring.CoordinateKempeMixing

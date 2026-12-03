import WeakTotalColoring.Basic
import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring

universe u v

variable {V : Type u} {C : Type v} {G : Graph V} {n : Nat}

/-- The finite reserve choices at the uncovered targets of Section 12.
Each option specifies the endpoints of the edge receiving the extra
color and the old color assigned to its target. -/
structure ReserveOptions (G : Graph V) (C : Type v) (n : Nat) where
  count : Fin n → Nat
  target : Fin n → V
  endpoints : ∀ x, Fin (count x) → V × V
  color : ∀ x, Fin (count x) → C

namespace ReserveOptions

variable (d : ReserveOptions G C n)

abbrev Choice := Σ x : Fin n, Fin (d.count x)
abbrev Outcome := (x : Fin n) → Fin (d.count x)
abbrev Pair := d.Choice × d.Choice

/-- The choices whose target coordinate equals x. -/
def choicesAt (x : Fin n) : List d.Choice :=
  (List.finRange (d.count x)).map fun i => ⟨x, i⟩

def choices : List d.Choice := (List.finRange n).flatMap d.choicesAt

theorem mem_choices (p : d.Choice) : p ∈ d.choices := by
  rcases p with ⟨x, i⟩
  exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem choicesAt_nodup (x : Fin n) : (d.choicesAt x).Nodup := by
  unfold choicesAt List.Nodup
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange (d.count x)).imp
  intro i j h hij
  have hv : i.val = j.val := congrArg (fun p : d.Choice => p.snd.val) hij
  exact h (Fin.ext hv)

theorem choices_nodup : d.choices.Nodup := by
  unfold choices List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => d.choicesAt_nodup x, ?_⟩
  apply (List.nodup_finRange n).imp
  intro x y h a ha b hb heq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact h (congrArg Sigma.fst heq)

def uses (p : d.Choice) (z : V) : Prop :=
  (d.endpoints p.1 p.2).1 = z ∨ (d.endpoints p.1 p.2).2 = z

def Conflicts (p q : d.Choice) : Prop :=
  p.1 ≠ q.1 ∧
    (d.uses q (d.endpoints p.1 p.2).1 ∨ d.uses q (d.endpoints p.1 p.2).2 ∨
      (G.Adj (d.target p.1) (d.target q.1) ∧ d.color p.1 p.2 = d.color q.1 q.2))

theorem conflicts_symm {p q : d.Choice} (h : d.Conflicts p q) :
    d.Conflicts q p := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h | h | ⟨ha, hc⟩
  · rcases h with h | h
    · exact .inl (.inl h.symm)
    · exact .inr (.inl (.inl h.symm))
  · rcases h with h | h
    · exact .inl (.inr h.symm)
    · exact .inr (.inl (.inr h.symm))
  · exact .inr (.inr ⟨G.adj_symm ha, hc.symm⟩)

variable [DecidableEq V] [DecidableEq C]

instance (p : d.Choice) (z : V) : Decidable (d.uses p z) :=
  inferInstanceAs (Decidable (_ = z ∨ _ = z))

instance (p q : d.Choice) : Decidable (d.Conflicts p q) := by
  unfold Conflicts
  infer_instance

/-- Each forbidden option pair is listed once, in increasing target order. -/
def badPairs : List d.Pair :=
  (d.choices.flatMap fun p => d.choices.map fun q => (p, q)).filter
    fun p => decide (p.1.1 < p.2.1 ∧ d.Conflicts p.1 p.2)

theorem mem_badPairs (p : d.Pair) :
    p ∈ d.badPairs ↔ p.1.1 < p.2.1 ∧ d.Conflicts p.1 p.2 := by
  have hm : p ∈ d.choices.flatMap (fun a => d.choices.map (fun b => (a, b))) :=
    List.mem_flatMap.mpr ⟨p.1, d.mem_choices p.1,
      List.mem_map.mpr ⟨p.2, d.mem_choices p.2, rfl⟩⟩
  simp [badPairs, hm]

theorem badPairs_nodup : d.badPairs.Nodup := by
  apply List.filter_sublist.nodup
  unfold List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro p _
    apply List.pairwise_map.mpr
    apply d.choices_nodup.imp
    intro q r h hpair
    exact h (congrArg Prod.snd hpair)
  · apply d.choices_nodup.imp
    intro p q h a ha b hb heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact h (congrArg Prod.fst heq)

/-- An atomic bad event specifies both of its selected options. -/
def selected (p : d.Choice) (ω : d.Outcome) : Bool :=
  decide (ω p.1 = p.2)

def badEvent (p : d.Pair) (ω : d.Outcome) : Bool :=
  d.selected p.1 ω && d.selected p.2 ω

def support (p : d.Pair) : Fin n → Prop :=
  fun x => x = p.1.1 ∨ x = p.2.1

instance (p : d.Pair) (x : Fin n) : Decidable (d.support p x) :=
  inferInstanceAs (Decidable (x = p.1.1 ∨ x = p.2.1))

def related (p q : d.Pair) : Bool :=
  decide (d.support p q.1.1 ∨ d.support p q.2.1)

omit [DecidableEq V] [DecidableEq C] in
theorem eq_badEvent_of_eq_on_support (p : d.Pair) (ω ω' : d.Outcome)
    (h : ∀ x, d.support p x → ω x = ω' x) :
    d.badEvent p ω = d.badEvent p ω' := by
  unfold badEvent selected
  rw [h _ (.inl rfl), h _ (.inr rfl)]

omit [DecidableEq V] [DecidableEq C] in
theorem disjoint_of_unrelated {p q : d.Pair} (h : d.related p q = false) :
    ∀ x, d.support p x → ¬ d.support q x := by
  simp only [related, decide_eq_false_iff_not] at h
  intro x hp hq
  rcases hq with hx | hx
  · exact h (.inl (hx ▸ hp))
  · exact h (.inr (hx ▸ hp))

/-- The outcome picks no pair sharing an extra-color endpoint or producing
a same-colored adjacency between distinct uncovered targets. -/
def Compatible (ω : d.Outcome) : Prop :=
  ∀ x y, ¬ d.Conflicts ⟨x, ω x⟩ ⟨y, ω y⟩

theorem compatible_of_avoiding {ω : d.Outcome}
    (h : ∀ p ∈ d.badPairs, d.badEvent p ω = false) : d.Compatible ω := by
  intro x y hc
  have hne : x ≠ y := hc.1
  rcases Fin.lt_or_lt_of_ne hne with ht | ht
  · have hb := h (⟨x, ω x⟩, ⟨y, ω y⟩) ((d.mem_badPairs _).mpr ⟨ht, hc⟩)
    simp [badEvent, selected] at hb
  · have hb := h (⟨y, ω y⟩, ⟨x, ω x⟩)
      ((d.mem_badPairs _).mpr ⟨ht, d.conflicts_symm hc⟩)
    simp [badEvent, selected] at hb


private theorem length_filter_or_le {A : Type _} (xs : List A) (p q : A → Bool) :
    (xs.filter fun x => p x || q x).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

private theorem flatMap_length_le {A : Type _} {B : Type _} (xs : List A) (f : A → List B) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

omit [DecidableEq V] [DecidableEq C] in
private theorem row_count_le (p : d.Choice → Bool) (s : Fin n → Bool) (R K : Nat)
    (rows : ((List.finRange n).filter s).length ≤ R)
    (supports : ∀ c, p c = true → s c.1 = true)
    (perRow : ∀ x, ((d.choicesAt x).filter p).length ≤ K) :
    (d.choices.filter p).length ≤ R * K := by
  have hc : ∀ xs : List (Fin n), ((xs.flatMap d.choicesAt).filter p).length ≤
      (xs.filter s).length * K := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := perRow x
      cases hs : s x
      · have hempty : (d.choicesAt x).filter p = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro c hm
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
          cases hpc : p ⟨x,i⟩
          · exact Bool.noConfusion
          · have := supports ⟨x,i⟩ hpc
            simp [hs] at this
        simpa [List.filter_append, hempty, hs] using ih
      · simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
          hs, if_true, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  exact Nat.le_trans (hc (List.finRange n)) (Nat.mul_le_mul_right K rows)

/-- The Section 12 local counts. For an endpoint, at most R uncovered
targets have an option touching it, with at most two such options each.
An uncovered target has at most R uncovered neighbors, each of which
has at most one option using a prescribed color. -/
structure LocalBounds (R : Nat) : Prop where
  endpointTargets : ∀ z, ((List.finRange n).filter (fun x =>
    decide (∃ i : Fin (d.count x), d.uses ⟨x, i⟩ z))).length ≤ R
  choicesPerEndpoint : ∀ x z, ((d.choicesAt x).filter (fun a => decide (d.uses a z))).length ≤ 2
  adjacentTargets : ∀ x, ((List.finRange n).filter (fun y =>
    G.adj (d.target x) (d.target y))).length ≤ R
  choicesPerColor : ∀ x c, ((d.choicesAt x).filter (fun a => decide (d.color a.1 a.2 = c))).length ≤ 1

theorem partners_le {R : Nat} (localBounds : d.LocalBounds R) (p : d.Choice) :
    (d.choices.filter fun q => decide (d.Conflicts p q)).length ≤ 5 * R := by
  let a : d.Choice → Bool := fun q => decide (d.uses q (d.endpoints p.1 p.2).1)
  let b : d.Choice → Bool := fun q => decide (d.uses q (d.endpoints p.1 p.2).2)
  let c : d.Choice → Bool := fun q => decide
    (G.Adj (d.target p.1) (d.target q.1) ∧ d.color p.1 p.2 = d.color q.1 q.2)
  have ha : (d.choices.filter a).length ≤ R * 2 := by
    apply d.row_count_le a _ R 2 (localBounds.endpointTargets (d.endpoints p.1 p.2).1) _
      (fun x => localBounds.choicesPerEndpoint x (d.endpoints p.1 p.2).1)
    intro q hq
    exact decide_eq_true (show ∃ i, d.uses ⟨q.1,i⟩ _ from ⟨q.2, of_decide_eq_true hq⟩)
  have hb : (d.choices.filter b).length ≤ R * 2 := by
    apply d.row_count_le b _ R 2 (localBounds.endpointTargets (d.endpoints p.1 p.2).2) _
      (fun x => localBounds.choicesPerEndpoint x (d.endpoints p.1 p.2).2)
    intro q hq
    exact decide_eq_true (show ∃ i, d.uses ⟨q.1,i⟩ _ from ⟨q.2, of_decide_eq_true hq⟩)
  have hc : (d.choices.filter c).length ≤ R * 1 := by
    refine d.row_count_le c _ R 1 (localBounds.adjacentTargets p.1) ?_ ?_
    · intro q hq
      have hpq : G.Adj (d.target p.1) (d.target q.1) ∧
          d.color p.1 p.2 = d.color q.1 q.2 := of_decide_eq_true hq
      exact hpq.1
    · intro x
      refine Nat.le_trans ((List.filter_sublist.nodup (d.choicesAt_nodup x)).length_le_of_subset ?_)
        (localBounds.choicesPerColor x (d.color p.1 p.2))
      intro q hq
      obtain ⟨hq, hn⟩ := List.mem_filter.mp hq
      have hpq : G.Adj (d.target p.1) (d.target q.1) ∧
          d.color p.1 p.2 = d.color q.1 q.2 := of_decide_eq_true hn
      exact List.mem_filter.mpr ⟨hq, decide_eq_true hpq.2.symm⟩
  have hsub : d.choices.filter (fun q => decide (d.Conflicts p q)) ⊆
      d.choices.filter (fun q => a q || (b q || c q)) := by
    intro q hq
    obtain ⟨hq, hbad⟩ := List.mem_filter.mp hq
    have hbad : d.Conflicts p q := of_decide_eq_true hbad
    refine List.mem_filter.mpr ⟨hq, ?_⟩
    simp only [Bool.or_eq_true]
    rcases hbad.2 with h | h | h
    · exact .inl (decide_eq_true h)
    · exact .inr (.inl (decide_eq_true h))
    · exact .inr (.inr (decide_eq_true h))
  have hle := (List.filter_sublist.nodup d.choices_nodup).length_le_of_subset hsub
  have hU := length_filter_or_le d.choices a (fun q => b q || c q)
  have hV := length_filter_or_le d.choices b c
  omega

private def incidences (x : Fin n) : List d.Pair :=
  d.badPairs.filter (fun q => decide (d.support q x))

private def ordered (p q : d.Choice) : d.Pair :=
  if p.1 < q.1 then (p,q) else (q,p)

theorem incidences_le {D B : Nat} (options : ∀ x, d.count x ≤ D)
    (partners : ∀ p, (d.choices.filter fun q => decide (d.Conflicts p q)).length ≤ B)
    (x : Fin n) : (d.incidences x).length ≤ D * B := by
  let packed := (d.choicesAt x).flatMap fun p =>
    (d.choices.filter fun q => decide (d.Conflicts p q)).map (d.ordered p)
  have hsub : d.incidences x ⊆ packed := by
    intro p hp
    obtain ⟨hbad, hx⟩ := List.mem_filter.mp hp
    obtain ⟨hlt, hc⟩ := (d.mem_badPairs p).mp hbad
    have hx : d.support p x := of_decide_eq_true hx
    rcases p with ⟨⟨a, i⟩, ⟨b, j⟩⟩
    rcases hx with hx | hx
    · change x = a at hx
      subst x
      apply List.mem_flatMap.mpr
      refine ⟨⟨a,i⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨⟨b,j⟩, List.mem_filter.mpr ⟨d.mem_choices _, decide_eq_true hc⟩,
        if_pos hlt⟩
    · change x = b at hx
      subst x
      change a < b at hlt
      have hn : ¬ b < a := by omega
      apply List.mem_flatMap.mpr
      refine ⟨⟨b,j⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨⟨a,i⟩, List.mem_filter.mpr ⟨d.mem_choices _,
        decide_eq_true (d.conflicts_symm hc)⟩, if_neg hn⟩
  apply Nat.le_trans ((List.filter_sublist.nodup d.badPairs_nodup).length_le_of_subset hsub)
  have hle := flatMap_length_le (d.choicesAt x)
    (fun p => (d.choices.filter fun q => decide (d.Conflicts p q)).map (d.ordered p)) B
    (fun p _ => by simpa using partners p)
  apply Nat.le_trans hle
  have hcount : (d.choicesAt x).length = d.count x := by simp [choicesAt]
  rw [hcount]
  exact Nat.mul_le_mul_right B (options x)

/-- Each pair event reads its two targets. Its dependence degree is
bounded by twice the number of events reading a single target. -/
theorem related_le {D R : Nat} (options : ∀ x, d.count x ≤ D)
    (localBounds : d.LocalBounds R) (p : d.Pair) :
    (d.badPairs.filter (d.related p)).length ≤ 10 * D * R := by
  let a : d.Pair → Bool := fun q => decide (d.support q p.1.1)
  let b : d.Pair → Bool := fun q => decide (d.support q p.2.1)
  have hsub : d.badPairs.filter (d.related p) ⊆
      d.badPairs.filter (fun q => a q || b q) := by
    intro q hq
    obtain ⟨hq, hr⟩ := List.mem_filter.mp hq
    have hs : d.support p q.1.1 ∨ d.support p q.2.1 := of_decide_eq_true hr
    refine List.mem_filter.mpr ⟨hq, ?_⟩
    simp only [Bool.or_eq_true]
    rcases hs with (h | h) | (h | h)
    · exact .inl (decide_eq_true (.inl h.symm))
    · exact .inr (decide_eq_true (.inl h.symm))
    · exact .inl (decide_eq_true (.inr h.symm))
    · exact .inr (decide_eq_true (.inr h.symm))
  have hle := (List.filter_sublist.nodup d.badPairs_nodup).length_le_of_subset hsub
  have hU := length_filter_or_le d.badPairs a b
  have ha : (d.badPairs.filter a).length ≤ D * (5 * R) :=
    d.incidences_le options (d.partners_le localBounds) _
  have hb : (d.badPairs.filter b).length ≤ D * (5 * R) :=
    d.incidences_le options (d.partners_le localBounds) _
  calc
    _ ≤ (d.badPairs.filter (fun q => a q || b q)).length := hle
    _ ≤ (d.badPairs.filter a).length + (d.badPairs.filter b).length := hU
    _ ≤ D * (5 * R) + D * (5 * R) := Nat.add_le_add ha hb
    _ = 10 * D * R := by
      rw [← Nat.mul_add, show 5 * R + 5 * R = 10 * R by omega]
      ac_rfl


private theorem one_div_nonneg {a : Rat} (ha : 0 < a) : 0 ≤ (1 : Rat) / a := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.le_of_lt (Rat.inv_pos.mpr ha)

private theorem one_div_le_one_div {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  apply Rat.le_of_mul_le_mul_right _ hb
  calc
    (1 : Rat) / b * b = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hb)
    _ = (1 : Rat) / a * a := (Rat.div_mul_cancel (Rat.ne_of_gt ha)).symm
    _ ≤ (1 : Rat) / a * b := Rat.mul_le_mul_of_nonneg_left hab (one_div_nonneg ha)

private theorem numeric_criterion {L K : Nat} (hL : 0 < L)
    (h : 4 * (K + 1) ≤ L * L) :
    (4 : Rat) * ((1 : Rat) / (L : Rat) * ((1 : Rat) / (L : Rat))) *
      ((K : Rat) + 1) ≤ 1 := by
  have hL' : (0 : Rat) < (L : Rat) := Rat.natCast_pos.mpr hL
  have hcast : (4 : Rat) * ((K : Rat) + 1) ≤ (L : Rat) * (L : Rat) := by
    have hrat : ((4 * (K + 1) : Nat) : Rat) ≤ ((L * L : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr h
    simpa only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] using hrat
  let q : Rat := (1 : Rat) / (L : Rat)
  have hq : 0 ≤ q * q := Rat.mul_nonneg (one_div_nonneg hL') (one_div_nonneg hL')
  calc
    _ = (q * q) * ((4 : Rat) * ((K : Rat) + 1)) := by
      change 4 * (q * q) * ((K : Rat) + 1) = (q * q) * (4 * ((K : Rat) + 1))
      rw [Rat.mul_comm 4 (q * q), Rat.mul_assoc]
    _ ≤ (q * q) * ((L : Rat) * (L : Rat)) := Rat.mul_le_mul_of_nonneg_left hcast hq
    _ = 1 := by
      have hcancel : q * (L : Rat) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hL')
      calc
        _ = (q * (L : Rat)) * (q * (L : Rat)) := by
          rw [Rat.mul_assoc q q, ← Rat.mul_assoc q (L : Rat) (L : Rat),
            Rat.mul_comm (q * (L : Rat)) (L : Rat), ← Rat.mul_assoc q (L : Rat)]
        _ = 1 := by simp [hcancel]

open FiniteProbability in
/-- The reserve-option selection step of Lemma 12.1 with integer bounds.
Every target has between L and D choices. R bounds the local uncovered
target counts, and the numeric hypothesis ensures the symmetric local lemma. -/
theorem exists_compatible {L D R : Nat} (hL : 0 < L)
    (lower : ∀ x, L ≤ d.count x) (upper : ∀ x, d.count x ≤ D)
    (localBounds : d.LocalBounds R) (numeric : 4 * (10 * D * R + 1) ≤ L * L) :
    ∃ ω : d.Outcome, d.Compatible ω := by
  let positive : ∀ x, 0 < d.count x := fun x => Nat.lt_of_lt_of_le hL (lower x)
  let trial : (x : Fin n) → FiniteProbability (Fin (d.count x)) :=
    fun x => uniformFin (d.count x) (positive x)
  let P := independentTrials trial
  let q : Rat := (1 : Rat) / (L : Rat)
  have hL' : (0 : Rat) < (L : Rat) := Rat.natCast_pos.mpr hL
  have hq : 0 ≤ q := one_div_nonneg hL'
  have hmass (p : d.Pair) (hp : p ∈ d.badPairs) : P.mass (d.badEvent p) ≤ q * q := by
    have hne := ((d.mem_badPairs p).mp hp).2.1
    change (independentTrials trial).mass
      (fun ω => (decide (ω p.1.1 = p.1.2)) && (decide (ω p.2.1 = p.2.2))) ≤ q * q
    rw [mass_two_coordinates trial hne (fun a => decide (a = p.1.2))
      (fun b => decide (b = p.2.2))]
    change (uniformFin (d.count p.1.1) (positive p.1.1)).mass _ *
      (uniformFin (d.count p.2.1) (positive p.2.1)).mass _ ≤ q * q
    rw [uniformFin_mass_eq, uniformFin_mass_eq]
    have hlo (x : Fin n) : (1 : Rat) / (d.count x : Rat) ≤ q :=
      one_div_le_one_div hL' (Rat.natCast_le_natCast.mpr (lower x))
    have hpos : (0 : Rat) < (d.count p.2.1 : Rat) := Rat.natCast_pos.mpr (positive p.2.1)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (hlo p.1.1) (one_div_nonneg hpos))
      (Rat.mul_le_mul_of_nonneg_left (hlo p.2.1) hq)
  have havoid : 0 < P.avoidance d.badEvent d.badPairs := by
    apply P.lovasz_local_lemma_symmetric_of_independent d.badEvent d.badPairs d.related
      (q * q) (10 * D * R) d.badPairs_nodup (numeric_criterion hL numeric)
      (fun p _ => d.related_le upper localBounds p) _ hmass
    intro p hp S _ hS hn hrel
    exact occurrence_factors_of_local_dependencies trial d.badEvent d.badPairs d.related d.support
      (fun p _ => d.eq_badEvent_of_eq_on_support p)
      (fun _ _ _ _ _ h => d.disjoint_of_unrelated h) p hp S hS hn hrel
  obtain ⟨row, _, hr⟩ := P.exists_of_mass_pos (avoids d.badEvent d.badPairs) havoid
  exact ⟨row.1, d.compatible_of_avoiding ((avoids_eq_true _ _ _).mp hr)⟩


/-- The numerical condition holds for the paper's reserve constants
R ≤ 10⁻⁴⁰ D and L ≥ 4·10⁻¹⁶ D above the displayed integer threshold. -/
theorem paper_numeric_criterion {L D R : Nat} (large : 10 ^ 40 ≤ D)
    (thin : R * 10 ^ 40 ≤ D) (many : D ≤ L * 2500000000000000) :
    4 * (10 * D * R + 1) ≤ L * L := by
  let A : Nat := 10 ^ 40
  let S : Nat := 2500000000000000
  have hA : 0 < A := by decide
  have hD : 0 < D := Nat.lt_of_lt_of_le hA large
  have hsquare : A ≤ D * D := Nat.le_trans large (by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left D (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hD)))
  apply Nat.le_of_mul_le_mul_right _ hA
  calc
    4 * (10 * D * R + 1) * A = 4 * (10 * D * (R * A) + A) := by
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc (10 * D)]
    _ ≤ 4 * (10 * D * D + A) :=
      Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_left (10 * D) thin) A)
    _ ≤ 4 * (10 * D * D + D * D) :=
      Nat.mul_le_mul_left 4 (Nat.add_le_add_left hsquare (10 * D * D))
    _ = 44 * (D * D) := by rw [Nat.mul_assoc 10]; omega
    _ ≤ 44 * ((L * S) * (L * S)) :=
      Nat.mul_le_mul_left 44 (Nat.mul_le_mul many many)
    _ = (L * L) * (44 * (S * S)) := by ac_rfl
    _ ≤ (L * L) * A := Nat.mul_le_mul_left (L * L) (by decide)

/-- Reserve compatibility with the manuscript's constants expressed by
integer inequalities. -/
theorem exists_compatible_paper_constants {L D R : Nat}
    (large : 10 ^ 40 ≤ D) (thin : R * 10 ^ 40 ≤ D)
    (many : D ≤ L * 2500000000000000)
    (lower : ∀ x, L ≤ d.count x) (upper : ∀ x, d.count x ≤ D)
    (localBounds : d.LocalBounds R) :
    ∃ ω : d.Outcome, d.Compatible ω := by
  have hL : 0 < L := by
    cases L with
    | zero => simp at many; omega
    | succ L => exact Nat.succ_pos L
  exact d.exists_compatible hL lower upper localBounds (paper_numeric_criterion large thin many)

end ReserveOptions

end WeakTotalColoring

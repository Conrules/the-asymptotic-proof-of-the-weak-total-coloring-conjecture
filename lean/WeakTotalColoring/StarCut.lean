import WeakTotalColoring.ColorCut
import WeakTotalColoring.Conditioning

namespace WeakTotalColoring
namespace StarCut

open FiniteProbability

universe v

variable {n : Nat}

private def literal (i : Fin n) (b : Bool) (bits : Fin n → Bool) : Bool :=
  bits i == b

private theorem literal_depends (i : Fin n) (b : Bool) :
    DependsOn (literal i b) (fun x => x = i) := by
  intro a a' he
  unfold literal
  rw [he i rfl]

private theorem literal_mass (i : Fin n) (b : Bool) :
    (RandomCut.law n).mass (literal i b) = 1 / 2 := by
  change (independentTrials (fun _ : Fin n => RandomCut.fairBit)).mass
    (fun v => v i == b) = _
  have eqMass := mass_coordinate (fun _ : Fin n => RandomCut.fairBit) i (fun v => v == b)
  refine eqMass.trans ?_
  have fair : RandomCut.fairBit.mass id = 1 / 2 := mass_bernoulli_true _ _ _
  cases b with
  | true =>
    have h : (fun v : Bool => v == true) = id := by funext v; cases v <;> rfl
    rw [h, fair]
  | false =>
    have h : (fun v : Bool => v == false) = (fun v => !id v) := by funext v; cases v <;> rfl
    rw [h, RandomCut.fairBit.mass_not, fair]
    grind [Rat.div_def]

private def literalPattern (specified : List (Fin n × Bool)) (bits : Fin n → Bool) : Bool :=
  specified.all (fun pair => literal pair.1 pair.2 bits)

private theorem literalPattern_depends (specified : List (Fin n × Bool)) :
    DependsOn (literalPattern specified) (fun i => i ∈ specified.map Prod.fst) := by
  intro a b he
  induction specified with
  | nil => rfl
  | cons p tail ih =>
    change (literal p.1 p.2 a && literalPattern tail a) =
      (literal p.1 p.2 b && literalPattern tail b)
    have h0 := literal_depends p.1 p.2 a b (fun x hx => by
      subst x
      exact he p.1 List.mem_cons_self)
    have hTail := ih (fun i hi => he i (List.mem_cons_of_mem _ hi))
    rw [h0, hTail]

private theorem literalPattern_mass (specified : List (Fin n × Bool))
    (distinct : (specified.map Prod.fst).Nodup) :
    (RandomCut.law n).mass (literalPattern specified) = ((1 : Rat) / 2) ^ specified.length := by
  induction specified with
  | nil =>
    change (RandomCut.law n).mass (fun _ => true) = ((1 : Rat) / 2) ^ 0
    simp [Rat.pow_zero]
  | cons p tail ih =>
    have hd := List.nodup_cons.mp distinct
    have hdisjoint : ∀ i, i = p.1 → i ∉ tail.map Prod.fst := by
      intro i h
      subst i
      exact hd.1
    have hm :
        (RandomCut.law n).mass (literalPattern (p::tail)) =
          (RandomCut.law n).mass (literal p.1 p.2) *
            (RandomCut.law n).mass (literalPattern tail) :=
      mass_and_of_disjoint_coordinates (fun _ : Fin n => RandomCut.fairBit)
        (literal p.1 p.2) (literalPattern tail) (fun x => x = p.1)
        (fun x => x ∈ tail.map Prod.fst) (literal_depends p.1 p.2)
        (literalPattern_depends tail) hdisjoint
    rw [hm, literal_mass, ih hd.2, List.length_cons, Rat.pow_succ, Rat.mul_comm]

/-- Whether the edge between the center and one head crosses the cut. -/
def crossing (center head : Fin n) (bits : Fin n → Bool) : Bool :=
  bits center != bits head

/-- The bits prescribed on a list of incident edges at one center. -/
def crossingPattern (center : Fin n) (specified : List (Fin n × Bool))
    (bits : Fin n → Bool) : Bool :=
  specified.all (fun p => crossing center p.1 bits == p.2)

/-- The central cut bit equals the specified value. -/
def centerEvent (center : Fin n) (value : Bool) : (Fin n → Bool) → Bool :=
  literal center value

theorem centerEvent_mass (center : Fin n) (value : Bool) :
    (RandomCut.law n).mass (centerEvent center value) = 1 / 2 :=
  literal_mass center value

theorem centerEvent_pos (center : Fin n) (value : Bool) :
    0 < (RandomCut.law n).mass (centerEvent center value) := by
  rw [centerEvent_mass]
  grind

private def headsOfPattern (value : Bool) (specified : List (Fin n × Bool)) :
    List (Fin n × Bool) :=
  specified.map (fun p => (p.1, value != p.2))

private theorem headsOfPattern_heads (value : Bool) (specified : List (Fin n × Bool)) :
    (headsOfPattern value specified).map Prod.fst = specified.map Prod.fst := by
  unfold headsOfPattern
  rw [List.map_map]
  rfl

private theorem desired_head (b h t : Bool) :
    ((b != h) == t) = (h == (b != t)) := by
  cases b <;> cases h <;> cases t <;> rfl

private theorem pattern_on_center {bits : Fin n → Bool} {center : Fin n} {value : Bool}
    (h : bits center = value) (specified : List (Fin n × Bool)) :
    crossingPattern center specified bits = literalPattern (headsOfPattern value specified) bits := by
  induction specified with
  | nil => rfl
  | cons p tail ih =>
    change ((crossing center p.1 bits == p.2) && crossingPattern center tail bits) =
      (literal p.1 (value != p.2) bits && literalPattern (headsOfPattern value tail) bits)
    rw [ih]
    unfold literal crossing
    rw [h, desired_head]

/-- Joint mass of the prescribed central bit and any crossing pattern
on distinct heads away from the center. -/
theorem joint_pattern_mass (center : Fin n) (value : Bool) (specified : List (Fin n × Bool))
    (distinct : (specified.map Prod.fst).Nodup) (away : center ∉ specified.map Prod.fst) :
    (RandomCut.law n).mass (fun ω => centerEvent center value ω &&
      crossingPattern center specified ω) = ((1 : Rat) / 2) ^ (specified.length + 1) := by
  have he :
      (fun ω => centerEvent center value ω && crossingPattern center specified ω) =
        literalPattern ((center,value) :: headsOfPattern value specified) := by
    funext ω
    change (literal center value ω && crossingPattern center specified ω) =
      (literal center value ω && literalPattern (headsOfPattern value specified) ω)
    cases hl : literal center value ω
    · rfl
    · have hv : ω center = value := by simpa [literal] using hl
      rw [pattern_on_center hv]
  rw [he, literalPattern_mass]
  · simp [headsOfPattern]
  · change (center :: (headsOfPattern value specified).map Prod.fst).Nodup
    rw [headsOfPattern_heads]
    exact List.nodup_cons.mpr ⟨away, distinct⟩

/-- Conditional on either central cut bit, distinct incident edges
have independent fair crossing bits. -/
theorem conditional_pattern_mass (center : Fin n) (value : Bool)
    (specified : List (Fin n × Bool)) (distinct : (specified.map Prod.fst).Nodup)
    (away : center ∉ specified.map Prod.fst) :
    ((RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)).mass
      (crossingPattern center specified) = ((1 : Rat) / 2) ^ specified.length := by
  rw [mass_condition, joint_pattern_mass center value specified distinct away, centerEvent_mass,
    Rat.pow_succ, Rat.mul_div_cancel]
  grind


variable {G : Graph (Fin n)} {C : Type v}

/-- A single tested site's missing color, queried at the fixed center.
The head exists only for the colors present at the center. -/
structure Request (old : EdgeColoring G C) (center : Fin n) where
  color : C
  head : Fin n
  cell : old.HeadCell center color head

variable {old : EdgeColoring G C} {center : Fin n}

namespace Request

theorem head_ne_center (r : Request old center) : r.head ≠ center :=
  (old.headCell_ne r.cell).symm

/-- Distinct colors at one center give distinct heads, and conversely. -/
theorem head_eq_iff_color_eq {a b : Request old center} :
    a.head = b.head ↔ a.color = b.color := by
  constructor
  · intro h
    exact old.headCell_unique_color a.cell (h.symm ▸ b.cell)
  · intro h
    exact old.headCell_unique_head a.cell (h.symm ▸ b.cell)

def eligible (r : Request old center) (bits : Fin n → Bool) : Bool :=
  crossing center r.head bits

end Request

/-- Group one missing-color row by the head of its requested color at the center. -/
def groupAt (row : List (Request old center)) (head : Fin n) : List (Request old center) :=
  row.filter (fun r => decide (r.head = head))

/-- The bound on the number of sites in the row sharing any missing color. -/
def ColorMultiplicity (row : List (Request old center)) (K : Nat) : Prop :=
  open Classical in ∀ c, (row.filter (fun r => decide (r.color = c))).length ≤ K

theorem groupAt_length_le (row : List (Request old center)) (K : Nat)
    (multiplicity : ColorMultiplicity row K) (head : Fin n) :
    (groupAt row head).length ≤ K := by
  classical
  cases hg : groupAt row head with
  | nil => simp
  | cons a tail =>
    have ha : a ∈ groupAt row head := by simp [hg]
    have hha : a.head = head := of_decide_eq_true (List.mem_filter.mp ha).2
    have hf : (fun b : Request old center => decide (b.head = head)) =
        (fun b => decide (b.color = a.color)) := by
      funext b
      have he : b.head = head ↔ b.color = a.color := by
        rw [← hha]
        exact Request.head_eq_iff_color_eq
      exact Bool.eq_iff_iff.mpr (by simpa using he)
    rw [← hg]
    change (row.filter (fun b => decide (b.head = head))).length ≤ K
    rw [hf]
    exact multiplicity a.color

def eligibleCount (row : List (Request old center)) (bits : Fin n → Bool) : Nat :=
  (row.filter (fun r => r.eligible bits)).length

/-- Each group contributes its full multiplicity precisely if its
head and center are on opposite sides of the cut. -/
theorem groupAt_eligible_eq (row : List (Request old center)) (head : Fin n)
    (bits : Fin n → Bool) :
    eligibleCount (groupAt row head) bits =
      if crossing center head bits then (groupAt row head).length else 0 := by
  have hCross (r : Request old center) (hr : r ∈ groupAt row head) :
      r.eligible bits = crossing center head bits := by
    have h : r.head = head := of_decide_eq_true (List.mem_filter.mp hr).2
    simp only [Request.eligible, h]
  unfold eligibleCount
  cases he : crossing center head bits
  · have h0 : (groupAt row head).filter (fun r => r.eligible bits) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      rw [hCross r hr, he]
      decide
    simp [h0]
  · apply List.length_filter_eq_length_iff.mpr
    intro r hr
    exact (hCross r hr).trans he

theorem eligibleCount_eq_sum_groups (row : List (Request old center)) (bits : Fin n → Bool) :
    eligibleCount row bits =
      ((List.finRange n).map (fun head =>
        if crossing center head bits then (groupAt row head).length else 0)).sum := by
  have hp := ColorCut.filter_partition_fin row Request.head (fun r => r.eligible bits)
  have hgroups : eligibleCount row bits =
      ((List.finRange n).map (fun head => eligibleCount (groupAt row head) bits)).sum := by
    unfold eligibleCount groupAt
    simp only [List.filter_filter]
    simpa only [Bool.and_comm] using hp
  rw [hgroups]
  apply congrArg List.sum
  exact List.map_congr_left (fun head _ => groupAt_eligible_eq row head bits)

/-- A pattern imposed on distinct missing-color groups has product
probability, conditional on the center bit. -/
theorem conditional_color_pattern_mass (value : Bool)
    (specified : List (Request old center × Bool))
    (distinct : (specified.map (fun p => p.1.color)).Nodup) :
    ((RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)).mass
      (crossingPattern center (specified.map (fun p => (p.1.head,p.2)))) =
        ((1 : Rat) / 2) ^ specified.length := by
  rw [← List.length_map (f := fun p : Request old center × Bool => (p.1.head,p.2))]
  apply conditional_pattern_mass
  · simp only [List.map_map]
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp distinct).imp
    intro a b h hHead
    exact h (Request.head_eq_iff_color_eq.mp hHead)
  · simp only [List.map_map]
    intro h
    obtain ⟨p, _, hp⟩ := List.mem_map.mp h
    exact p.1.head_ne_center hp

theorem crossing_mass_given_center (center head : Fin n) (value : Bool) (away : head ≠ center) :
    ((RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)).mass
      (crossing center head) = (1 : Rat) / 2 := by
  have hp := conditional_pattern_mass center value [(head,true)] (by simp) (by simp [away.symm])
  have hFun : crossingPattern center [(head,true)] = crossing center head := by
    funext ω
    change ((crossing center head ω == true) && true) = crossing center head ω
    cases crossing center head ω <;> rfl
  rw [hFun] at hp
  simpa only [List.length_cons, List.length_nil, Nat.zero_add, Rat.pow_one] using hp

/-- Given either center bit, the expected count is half the total
weight of the missing-color groups. -/
theorem expected_count_given_center (row : List (Request old center)) (value : Bool) :
    ((RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)).expectation
      (fun bits => (eligibleCount row bits : Rat)) = (row.length : Rat) / 2 := by
  let P := (RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)
  change P.expectation (fun bits => (eligibleCount row bits : Rat)) = (row.length : Rat) / 2
  induction row with
  | nil => simp [eligibleCount, expectation_const, Rat.div_def]
  | cons r row ih =>
    have expand : (fun bits => (eligibleCount (r::row) bits : Rat)) =
        (fun bits => (if r.eligible bits then (1 : Rat) else 0) +
          (eligibleCount row bits : Rat)) := by
      funext bits
      unfold eligibleCount
      cases h : r.eligible bits <;> simp [h, Rat.natCast_add, Rat.add_comm, Rat.zero_add]
    have hm : P.mass r.eligible = (1 : Rat) / 2 :=
      crossing_mass_given_center center r.head value r.head_ne_center
    rw [expand, expectation_add, expectation_indicator, hm, ih]
    simp only [List.length_cons, Rat.natCast_add]
    grind [Rat.div_def]

/-- After conditioning the center bit, changing one coordinate can
alter only the missing-color group of that coordinate. -/
theorem coordinate_oscillation (row : List (Request old center)) (K : Nat)
    (multiplicity : ColorMultiplicity row K) (key : Fin n) (bits bits' : Fin n → Bool)
    (fixedCenter : bits center = bits' center)
    (sameAway : ∀ x, x ≠ key → bits x = bits' x) :
    eligibleCount row bits ≤ eligibleCount row bits' + K ∧
      eligibleCount row bits' ≤ eligibleCount row bits + K := by
  have hstable (r : Request old center) (_ : r ∈ row)
      (h : decide (r.head = key) = false) : r.eligible bits = r.eligible bits' := by
    unfold Request.eligible crossing
    rw [fixedCenter, sameAway _ (of_decide_eq_false h)]
  have hL := ColorCut.filter_length_changes_at_most row (fun r => r.eligible bits)
    (fun r => r.eligible bits') (fun r => decide (r.head = key)) hstable
  have hR := ColorCut.filter_length_changes_at_most row (fun r => r.eligible bits')
    (fun r => r.eligible bits) (fun r => decide (r.head = key)) (fun r hr h => (hstable r hr h).symm)
  have hk := groupAt_length_le row K multiplicity key
  exact ⟨Nat.le_trans hL (Nat.add_le_add_left hk _), Nat.le_trans hR (Nat.add_le_add_left hk _)⟩


private noncomputable def requestAt (old : EdgeColoring G C) (center : Fin n) (c : C) :
    Option (Request old center) :=
  open Classical in
  if h : ColorCut.HasColor old c center then
    some ⟨c, Classical.choose h, Classical.choose_spec h⟩
  else none

/-- Build the missing-color test at the center from a vertex list.
A site contributes a request whenever its missing color is present at
the center. -/
noncomputable def missingRow (old : EdgeColoring G C) (center : Fin n)
    (missing : Fin n → C) (sites : List (Fin n)) : List (Request old center) :=
  sites.filterMap (fun s => requestAt old center (missing s))

theorem missingRow_colors (old : EdgeColoring G C) (center : Fin n)
    (missing : Fin n → C) (sites : List (Fin n)) :
    (missingRow old center missing sites).map Request.color =
      (open Classical in (sites.filter fun x => decide (ColorCut.HasColor old (missing x) center)).map missing) := by
  classical
  unfold missingRow
  induction sites with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : ColorCut.HasColor old (missing x) center <;> simp [requestAt, h] <;>
      simpa only [requestAt] using ih

/-- The multiplicity bound on missing colors of the tested sites
also bounds the weights of the retained row's groups. -/
theorem missingRow_multiplicity (old : EdgeColoring G C) (center : Fin n)
    (missing : Fin n → C) (sites : List (Fin n)) (K : Nat)
    (testBound : open Classical in ∀ c, (sites.filter (fun x => decide (missing x = c))).length ≤ K) :
    ColorMultiplicity (missingRow old center missing sites) K := by
  classical
  intro c
  let p : C → Bool := fun b => decide (b = c)
  let active := sites.filter (fun x => decide (ColorCut.HasColor old (missing x) center))
  have hmap := missingRow_colors old center missing sites
  have heq : ((missingRow old center missing sites).map Request.color).filter p =
      (active.map missing).filter p := congrArg (fun l => l.filter p) hmap
  have len := congrArg List.length heq
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map] at len
  change ((missingRow old center missing sites).filter (p ∘ Request.color)).length ≤ K
  rw [len]
  exact Nat.le_trans ((List.filter_sublist : active.Sublist sites).filter (p ∘ missing)).length_le
    (testBound c)

theorem expected_missingRow_given_center (old : EdgeColoring G C) (center : Fin n)
    (missing : Fin n → C) (sites : List (Fin n)) (value : Bool) :
    ((RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)).expectation
      (fun bits => (eligibleCount (missingRow old center missing sites) bits : Rat)) =
      (open Classical in
        ((sites.filter (fun x => decide (ColorCut.HasColor old (missing x) center))).length : Rat) / 2) := by
  classical
  rw [expected_count_given_center]
  have h := congrArg List.length (missingRow_colors old center missing sites)
  rw [List.length_map, List.length_map] at h
  rw [h]

/-- If the center misses a unique old color, its missing-color row
expectation differs from half the full test size by exactly half
the number of sites with that same missing color. -/
theorem expected_missingRow_add_half_shared_missing (old : EdgeColoring G C) (center : Fin n)
    (centerMissing : C) (unique : ∀ c, old.IsMissing center c ↔ c = centerMissing)
    (missing : Fin n → C) (sites : List (Fin n)) (value : Bool) :
    ((RandomCut.law n).condition (centerEvent center value) (centerEvent_pos center value)).expectation
      (fun bits => (eligibleCount (missingRow old center missing sites) bits : Rat)) +
      (open Classical in ((sites.filter (fun x => decide (missing x = centerMissing))).length : Rat) / 2) =
      (sites.length : Rat) / 2 := by
  classical
  rw [expected_missingRow_given_center]
  let present := fun x => decide (ColorCut.HasColor old (missing x) center)
  change ((sites.filter present).length : Rat) / 2 +
    ((sites.filter (fun x => decide (missing x = centerMissing))).length : Rat) / 2 =
    (sites.length : Rat) / 2
  have he : (fun x : Fin n => decide (missing x = centerMissing)) = (fun x => !(present x)) := by
    funext x
    by_cases h : missing x = centerMissing <;> simp [present, ColorCut.hasColor_iff_not_missing, unique, h]
  rw [he]
  have hlen := (List.filter_append_perm present sites).length_eq
  rw [List.length_append] at hlen
  have hrat : ((sites.filter present).length : Rat) +
      ((sites.filter (fun x => !(present x))).length : Rat) = (sites.length : Rat) :=
    (Rat.natCast_add _ _).symm.trans (congrArg (fun k : Nat => (k : Rat)) hlen)
  grind [Rat.div_def]

end StarCut
end WeakTotalColoring

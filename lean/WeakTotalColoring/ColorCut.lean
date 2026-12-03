import WeakTotalColoring.RandomCut
import WeakTotalColoring.Rainbow
import WeakTotalColoring.MissingColor

namespace WeakTotalColoring

universe u v

namespace EdgeColoring

variable {V : Type u} {G : Graph V} {C : Type v} (old : EdgeColoring G C)

theorem headCell_symm {x y : V} {c : C} (cell : old.HeadCell x c y) :
    old.HeadCell y c x := by
  obtain ⟨h, e⟩ := cell
  exact ⟨G.adj_symm h, (old.symm x y h).symm.trans e⟩

theorem headCell_ne {x y : V} {c : C} (cell : old.HeadCell x c y) : x ≠ y := by
  obtain ⟨h, _⟩ := cell
  exact G.adj_ne h

end EdgeColoring

namespace ColorCut

open FiniteProbability

variable {n : Nat} {G : Graph (Fin n)} {C : Type v}
    {old : EdgeColoring G C} {c : C}

/-- The endpoints of a fixed old-color edge, ordered by their finite indices. -/
structure ColorEdge (old : EdgeColoring G C) (c : C) where
  first : Fin n
  second : Fin n
  order : first < second
  cell : old.HeadCell first c second

namespace ColorEdge

def Support (e : ColorEdge old c) (x : Fin n) : Prop := x = e.first ∨ x = e.second

private theorem eq_of_endpoints {a b : ColorEdge old c} (h₁ : a.first = b.first)
    (h₂ : a.second = b.second) : a = b := by
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

/-- Old edges of one color that meet at a vertex have equal ordered endpoints. -/
theorem eq_of_meeting {a b : ColorEdge old c} {x : Fin n}
    (ha : a.Support x) (hb : b.Support x) : a = b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h₁ := ha.symm.trans hb
    have h₂ := old.headCell_unique_head a.cell (h₁.symm ▸ b.cell)
    exact eq_of_endpoints h₁ h₂
  · have h₁ := ha.symm.trans hb
    have h₂ := old.headCell_unique_head a.cell (h₁.symm ▸ old.headCell_symm b.cell)
    have hA := a.order
    have hB := b.order
    rw [h₁, h₂] at hA
    exact False.elim (Fin.lt_asymm hA hB)
  · have h₁ := ha.symm.trans hb
    have h₂ := old.headCell_unique_head (old.headCell_symm a.cell) (h₁.symm ▸ b.cell)
    have hA := a.order
    have hB := b.order
    rw [h₁, h₂] at hA
    exact False.elim (Fin.lt_asymm hA hB)
  · have h₂ := ha.symm.trans hb
    have h₁ := old.headCell_unique_row a.cell (h₂.symm ▸ b.cell)
    exact eq_of_endpoints h₁ h₂

def crosses (e : ColorEdge old c) (bits : Fin n → Bool) : Bool :=
  bits e.first != bits e.second

theorem crossing_mass (e : ColorEdge old c) :
    (RandomCut.law n).mass e.crosses = 1 / 2 :=
  RandomCut.opposite_mass (Fin.ne_of_lt e.order)

private def required (e : ColorEdge old c) (b : Bool) (bits : Fin n → Bool) : Bool :=
  e.crosses bits == b

private theorem required_depends (e : ColorEdge old c) (b : Bool) :
    DependsOn (e.required b) e.Support := by
  intro x y h
  unfold required crosses
  rw [h _ (.inl rfl), h _ (.inr rfl)]

private theorem required_mass (e : ColorEdge old c) (b : Bool) :
    (RandomCut.law n).mass (e.required b) = 1 / 2 := by
  cases b with
  | true =>
    have h : e.required true = e.crosses := by
      funext ω
      unfold required
      cases e.crosses ω <;> rfl
    rw [h, e.crossing_mass]
  | false =>
    have h : e.required false = (fun ω => !(e.crosses ω)) := by
      funext ω
      unfold required
      cases e.crosses ω <;> rfl
    rw [h, (RandomCut.law n).mass_not, e.crossing_mass]
    grind [Rat.div_def]

/-- An outcome has each of the specified crossing bits. -/
def pattern (specified : List (ColorEdge old c × Bool)) (bits : Fin n → Bool) : Bool :=
  specified.all (fun pair => pair.1.required pair.2 bits)

private theorem pattern_depends (specified : List (ColorEdge old c × Bool)) :
    DependsOn (pattern specified)
      (fun x => ∃ pair ∈ specified, pair.1.Support x) := by
  intro a b h
  induction specified with
  | nil => rfl
  | cons pair rest ih =>
    unfold pattern at *
    simp only [List.all_cons]
    rw [required_depends pair.1 pair.2 a b
      (fun x hx => h x ⟨pair, List.mem_cons_self,hx⟩)]
    have hRest := ih (fun x hx => by
      obtain ⟨p, hp, hs⟩ := hx
      exact h x ⟨p,List.mem_cons_of_mem pair hp,hs⟩)
    rw [hRest]

/-- Distinct edges of a fixed old color have mutually independent fair
crossing bits. The probability of any prescribed bit pattern is exact. -/
theorem pattern_mass (specified : List (ColorEdge old c × Bool))
    (different : (specified.map Prod.fst).Nodup) :
    (RandomCut.law n).mass (pattern specified) = ((1 : Rat) / 2) ^ specified.length := by
  induction specified with
  | nil =>
    change (RandomCut.law n).mass (fun _ => true) = ((1 : Rat) / 2) ^ 0
    simp [Rat.pow_zero]
  | cons pair rest ih =>
    have hnd := List.nodup_cons.mp different
    have disjoint : ∀ x, pair.1.Support x → ¬ (∃ q ∈ rest, q.1.Support x) := by
      rintro x hx ⟨q,hq,hqx⟩
      have same := eq_of_meeting hx hqx
      exact hnd.1 (List.mem_map.mpr ⟨q,hq,same.symm⟩)
    have hmass := mass_and_of_disjoint_coordinates
      (domain := fun _ : Fin n => Bool) (fun _ => RandomCut.fairBit)
      (pair.1.required pair.2) (pattern rest) pair.1.Support
      (fun x => ∃ q ∈ rest, q.1.Support x)
      (required_depends _ _) (pattern_depends rest) disjoint
    have hmass' :
        (RandomCut.law n).mass (pattern (pair :: rest)) =
          (RandomCut.law n).mass (pair.1.required pair.2) *
            (RandomCut.law n).mass (pattern rest) := hmass
    rw [hmass', required_mass, ih hnd.2, List.length_cons, Rat.pow_succ, Rat.mul_comm]

end ColorEdge

/-- A tested vertex at which the old color is present. -/
structure Site (old : EdgeColoring G C) (c : C) where
  vertex : Fin n
  head : Fin n
  cell : old.HeadCell vertex c head

namespace Site

def edge (s : Site old c) : ColorEdge old c :=
  if h : s.vertex < s.head then ⟨s.vertex,s.head,h,s.cell⟩
  else ⟨s.head,s.vertex,by
    have hn := old.headCell_ne s.cell
    omega, old.headCell_symm s.cell⟩

theorem in_edge (s : Site old c) : s.edge.Support s.vertex := by
  unfold edge
  split
  · exact .inl rfl
  · exact .inr rfl

def eligible (s : Site old c) (bits : Fin n → Bool) : Bool :=
  bits s.vertex != bits s.head

theorem eligible_eq_crosses (s : Site old c) (bits : Fin n → Bool) :
    s.eligible bits = s.edge.crosses bits := by
  unfold edge
  split
  · rfl
  · change (bits s.vertex != bits s.head) = (bits s.head != bits s.vertex)
    cases bits s.vertex <;> cases bits s.head <;> rfl

end Site

def eligibleCount (sites : List (Site old c)) (bits : Fin n → Bool) : Nat :=
  (sites.filter (fun s => s.eligible bits)).length

/-- The balanced-cut count has mean one half the number of tested sites
at which the old color is present. -/
theorem expected_eligibleCount (sites : List (Site old c)) :
    (RandomCut.law n).expectation (fun bits => (eligibleCount sites bits : Rat)) =
      (sites.length : Rat) / 2 := by
  induction sites with
  | nil => simp [eligibleCount, expectation_const, Rat.div_def]
  | cons s sites ih =>
    have expand :
        (fun bits => (eligibleCount (s :: sites) bits : Rat)) =
          (fun bits => (if s.eligible bits then (1 : Rat) else 0) +
            (eligibleCount sites bits : Rat)) := by
      funext ω
      unfold eligibleCount
      cases h : s.eligible ω <;> simp [h, Rat.natCast_add, Rat.add_comm, Rat.zero_add]
    have hMass : (RandomCut.law n).mass s.eligible = 1 / 2 :=
      RandomCut.opposite_mass (old.headCell_ne s.cell)
    rw [expand, expectation_add, expectation_indicator, hMass, ih]
    simp only [List.length_cons, Rat.natCast_add]
    grind [Rat.div_def]


/-- Partition tested sites by the smaller endpoint of their color edge. -/
def groupAt (sites : List (Site old c)) (key : Fin n) : List (Site old c) :=
  sites.filter (fun s => decide (s.edge.first = key))

theorem mem_groupAt {sites : List (Site old c)} {key : Fin n} {s : Site old c} :
    s ∈ groupAt sites key ↔ s ∈ sites ∧ s.edge.first = key := by
  simp [groupAt]

theorem same_group_edge {sites : List (Site old c)} {key : Fin n} {a b : Site old c}
    (ha : a ∈ groupAt sites key) (hb : b ∈ groupAt sites key) : a.edge = b.edge :=
  ColorEdge.eq_of_meeting (.inl (mem_groupAt.mp ha).2.symm) (.inl (mem_groupAt.mp hb).2.symm)

private theorem length_le_two_if_same_edge (sites : List (Site old c))
    (nodup : (sites.map Site.vertex).Nodup)
    (same : ∀ a ∈ sites, ∀ b ∈ sites, a.edge = b.edge) : sites.length ≤ 2 := by
  cases sites with
  | nil => simp
  | cons a tail =>
    have hsub : ((a :: tail).map Site.vertex) ⊆ [a.edge.first,a.edge.second] := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      have he := same s hs a List.mem_cons_self
      have hsite : a.edge.Support s.vertex := he ▸ s.in_edge
      rcases hsite with h | h <;> simp [h]
    simpa using nodup.length_le_of_subset hsub

/-- No active group contains more than the two endpoints of its old edge. -/
theorem groupAt_length_le_two (sites : List (Site old c)) (nodup : (sites.map Site.vertex).Nodup)
    (key : Fin n) : (groupAt sites key).length ≤ 2 := by
  apply length_le_two_if_same_edge
  · exact ((List.filter_sublist : (groupAt sites key).Sublist sites).map Site.vertex).nodup nodup
  · exact fun _ ha _ hb => same_group_edge ha hb

/-- A group's contribution equals its number of sites times the indicator
of its representative edge crossing the random cut. -/
theorem groupAt_eligible_eq (sites : List (Site old c)) (key : Fin n) (a : Site old c)
    (ha : a ∈ groupAt sites key) (bits : Fin n → Bool) :
    eligibleCount (groupAt sites key) bits =
      if a.edge.crosses bits then (groupAt sites key).length else 0 := by
  have hCross (b : Site old c) (hb : b ∈ groupAt sites key) :
      b.eligible bits = a.edge.crosses bits := by
    rw [Site.eligible_eq_crosses, same_group_edge hb ha]
  unfold eligibleCount
  cases h : a.edge.crosses bits
  · have hEmpty : (groupAt sites key).filter (fun s => s.eligible bits) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      rw [hCross s hs, h]
      decide
    simp [hEmpty]
  · apply List.length_filter_eq_length_iff.mpr
    intro b hb
    exact (hCross b hb).trans h

private theorem sum_add {A : Type _} (xs : List A) (f g : A → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem indicator_sum {A : Type _} (xs : List A) (p : A → Bool) :
    (xs.map fun x => if p x then 1 else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases hx : p x <;> simp <;> omega

private theorem indicator_fin (key : Fin n) (b : Bool) :
    ((List.finRange n).map (fun i => if decide (key = i) && b then 1 else 0)).sum =
      if b then 1 else 0 := by
  rw [indicator_sum]
  cases b with
  | false => simp
  | true =>
    let listed := (List.finRange n).filter (fun i => decide (key = i))
    have hp : listed.Perm [key] := by
      apply (List.perm_ext_iff_of_nodup
        (List.filter_sublist.nodup (List.nodup_finRange n)) (by simp)).mpr
      intro i
      simp [List.mem_finRange, eq_comm]
    simp only [Bool.and_true, if_true]
    exact hp.length_eq

/-- Counting a filtered list by its finite keys gives the same total. -/
theorem filter_partition_fin {A : Type _} (xs : List A) (key : A → Fin n)
    (p : A → Bool) :
    (xs.filter p).length =
      ((List.finRange n).map fun i =>
        (xs.filter (fun x => decide (key x = i) && p x)).length).sum := by
  induction xs with
  | nil =>
    change (0 : Nat) = (List.map (fun _ => 0) (List.finRange n)).sum
    generalize List.finRange n = ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih =>
    have hExpand : (fun i => (((x :: xs).filter fun a => decide (key a = i) && p a).length)) =
        (fun i => (if decide (key x = i) && p x then 1 else 0) +
          (xs.filter fun a => decide (key a = i) && p a).length) := by
      funext i
      cases hx : (decide (key x = i) && p x) <;> simp [hx, Nat.add_comm]
    rw [hExpand, sum_add, indicator_fin, ← ih]
    cases hx : p x <;> simp [hx, Nat.add_comm]

/-- The cut count is the exact sum of its group contributions. -/
theorem eligibleCount_eq_sum_groups (sites : List (Site old c)) (bits : Fin n → Bool) :
    eligibleCount sites bits =
      ((List.finRange n).map (fun key => eligibleCount (groupAt sites key) bits)).sum := by
  have h := filter_partition_fin sites (fun s => s.edge.first) (fun s => s.eligible bits)
  simp only [eligibleCount, groupAt, List.filter_filter] at *
  simpa only [Bool.and_comm] using h


/-- A vertex has the specified old color exactly when its head exists. -/
def HasColor (old : EdgeColoring G C) (c : C) (x : Fin n) : Prop :=
  ∃ y, old.HeadCell x c y

theorem hasColor_iff_not_missing (old : EdgeColoring G C) (c : C) (x : Fin n) :
    HasColor old c x ↔ ¬ old.IsMissing x c := by
  constructor
  · rintro ⟨y,h,e⟩ absent
    exact absent y h e
  · intro present
    obtain ⟨y,h,e,_⟩ := old.unique_neighbor_of_not_missing present
    exact ⟨y,h,e⟩

private noncomputable def siteAt (old : EdgeColoring G C) (c : C) (x : Fin n) :
    Option (Site old c) :=
  open Classical in
  if h : HasColor old c x then some ⟨x, Classical.choose h, Classical.choose_spec h⟩ else none

/-- Keep the vertices in the test at which the old color is available. -/
noncomputable def testedSites (old : EdgeColoring G C) (c : C) (vertices : List (Fin n)) :
    List (Site old c) :=
  vertices.filterMap (siteAt old c)

theorem testedSites_vertices (old : EdgeColoring G C) (c : C) (vertices : List (Fin n)) :
    (testedSites old c vertices).map Site.vertex =
      (open Classical in vertices.filter (fun x => decide (HasColor old c x))) := by
  classical
  unfold testedSites
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : HasColor old c x <;> simp [siteAt, h, ih]


/-- At a vertex, color eligibility is exactly the existence of its old edge
with endpoints on opposite sides of the cut. -/
def Eligible (old : EdgeColoring G C) (bits : Fin n → Bool) (x : Fin n) (c : C) : Prop :=
  ∃ y, old.HeadCell x c y ∧ bits x ≠ bits y

/-- Interpret the tested-site count as a filter on the underlying vertices. -/
theorem eligibleCount_testedSites_eq (old : EdgeColoring G C) (c : C) (vertices : List (Fin n))
    (bits : Fin n → Bool) :
    eligibleCount (testedSites old c vertices) bits =
      (open Classical in (vertices.filter (fun x => decide (Eligible old bits x c))).length) := by
  classical
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : HasColor old c x
    · have cell : old.HeadCell x c (Classical.choose hp) := Classical.choose_spec hp
      have eq : Eligible old bits x c ↔ bits x ≠ bits (Classical.choose hp) := by
        constructor
        · rintro ⟨y, h, different⟩
          rw [← old.headCell_unique_head h cell]
          exact different
        · intro h
          exact ⟨_, cell, h⟩
      have headEq : (bits x != bits (Classical.choose hp)) = decide (Eligible old bits x c) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [bne_iff_ne, decide_eq_true_eq] using eq.symm
      have tail : (List.filter (fun s : Site old c => bits s.vertex != bits s.head)
            (List.filterMap (siteAt old c) xs)).length =
          (xs.filter (fun x => decide (Eligible old bits x c))).length := ih
      unfold testedSites eligibleCount
      rw [List.filterMap_cons, siteAt, dif_pos hp]
      simp only [List.filter_cons, Site.eligible, headEq]
      cases decide (Eligible old bits x c) <;> simp [tail]
    · have hn : ¬ Eligible old bits x c := fun ⟨y, h, _⟩ => hp ⟨y, h⟩
      unfold testedSites eligibleCount
      rw [List.filterMap_cons, siteAt, dif_neg hp]
      simp [hn]
      exact ih

/-- The full vertex-set test has expected count equal to half the
number of vertices in the test that carry the old color. -/
theorem expected_testedSites (old : EdgeColoring G C) (c : C) (vertices : List (Fin n)) :
    (RandomCut.law n).expectation
      (fun bits => (eligibleCount (testedSites old c vertices) bits : Rat)) =
      (open Classical in ((vertices.filter (fun x => decide (HasColor old c x))).length : Rat) / 2) := by
  classical
  rw [expected_eligibleCount]
  have h := congrArg List.length (testedSites_vertices old c vertices)
  rw [List.length_map] at h
  rw [h]

/-- The difference from half the full test size is precisely half the
number of sites missing the color. -/
theorem expected_testedSites_add_half_missing (old : EdgeColoring G C) (c : C)
    (vertices : List (Fin n)) :
    (RandomCut.law n).expectation
      (fun bits => (eligibleCount (testedSites old c vertices) bits : Rat)) +
      (open Classical in ((vertices.filter (fun x => decide (old.IsMissing x c))).length : Rat) / 2) =
      (vertices.length : Rat) / 2 := by
  classical
  rw [expected_testedSites]
  let present := fun x => decide (HasColor old c x)
  change ((vertices.filter present).length : Rat) / 2 +
    ((vertices.filter (fun x => decide (old.IsMissing x c))).length : Rat) / 2 =
    (vertices.length : Rat) / 2
  have hf : (fun x => decide (old.IsMissing x c)) = (fun x => !(present x)) := by
    funext x
    by_cases h : old.IsMissing x c <;> simp [present, hasColor_iff_not_missing, h]
  rw [hf]
  have h := (List.filter_append_perm present vertices).length_eq
  rw [List.length_append] at h
  have hr : ((vertices.filter present).length : Rat) +
      ((vertices.filter (fun x => !(present x))).length : Rat) = (vertices.length : Rat) := by
    exact (Rat.natCast_add _ _).symm.trans (congrArg (fun k : Nat => (k : Rat)) h)
  grind [Rat.div_def]

/-- Changing the filter predicate on a specified sublist bounds the count change. -/
theorem filter_length_changes_at_most {A : Type _} (xs : List A)
    (p q affected : A → Bool)
    (stable : ∀ x ∈ xs, affected x = false → p x = q x) :
    (xs.filter p).length ≤ (xs.filter q).length + (xs.filter affected).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail := ih (fun y hy => stable y (List.mem_cons_of_mem _ hy))
    cases h : affected x
    · have heq := stable x List.mem_cons_self h
      cases hp : p x <;> have hq := heq.symm.trans hp <;> simp [h, hp, hq] <;> omega
    · cases hp : p x <;> cases hq : q x <;> simp [h, hp, hq] <;> omega

private noncomputable def touches (key : Fin n) (s : Site old c) : Bool :=
  open Classical in decide (s.edge.Support key)

private theorem touched_length_le_two (sites : List (Site old c))
    (nd : (sites.map Site.vertex).Nodup) (key : Fin n) :
    (sites.filter (touches key)).length ≤ 2 := by
  classical
  apply length_le_two_if_same_edge
  · exact ((List.filter_sublist : (sites.filter (touches key)).Sublist sites).map Site.vertex).nodup nd
  · intro a ha b hb
    have ha' : a.edge.Support key := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : b.edge.Support key := of_decide_eq_true (List.mem_filter.mp hb).2
    exact ColorEdge.eq_of_meeting ha' hb'

/-- A single bit can change at most the two tested endpoints of its
fixed-color edge. This is the coordinate oscillation bound for the
bounded-differences concentration step. -/
theorem eligibleCount_change_at_most_two (sites : List (Site old c))
    (nd : (sites.map Site.vertex).Nodup) (key : Fin n) (bits bits' : Fin n → Bool)
    (sameAway : ∀ x, x ≠ key → bits x = bits' x) :
    eligibleCount sites bits ≤ eligibleCount sites bits' + 2 ∧
      eligibleCount sites bits' ≤ eligibleCount sites bits + 2 := by
  classical
  have hstable (s : Site old c) (_ : s ∈ sites) (htouch : touches key s = false) :
      s.eligible bits = s.eligible bits' := by
    have hnot : ¬ s.edge.Support key := by
      exact of_decide_eq_false htouch
    rw [Site.eligible_eq_crosses, Site.eligible_eq_crosses]
    unfold ColorEdge.crosses
    rw [sameAway _ (fun h => hnot (.inl h.symm)),
      sameAway _ (fun h => hnot (.inr h.symm))]
  have hL := filter_length_changes_at_most sites (fun s => s.eligible bits)
    (fun s => s.eligible bits') (touches key) hstable
  have hR := filter_length_changes_at_most sites (fun s => s.eligible bits')
    (fun s => s.eligible bits) (touches key) (fun s h hs => (hstable s h hs).symm)
  exact ⟨Nat.le_trans hL (Nat.add_le_add_left (touched_length_le_two sites nd key) _),
    Nat.le_trans hR (Nat.add_le_add_left (touched_length_le_two sites nd key) _)⟩

end ColorCut

end WeakTotalColoring

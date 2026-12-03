import WeakTotalColoring.Basic

namespace WeakTotalColoring

namespace DenseBlocks

universe u

variable {V : Type u}

private def pairCount (p : V → V → Bool) (xs ys : List V) : Nat :=
  (xs.map fun x => ys.countP (p x)).sum

private theorem pairCount_append_left (p : V → V → Bool) (xs ys zs : List V) :
    pairCount p (xs ++ ys) zs = pairCount p xs zs + pairCount p ys zs := by
  simp [pairCount]

private theorem pairCount_append_right (p : V → V → Bool) (xs ys zs : List V) :
    pairCount p xs (ys ++ zs) = pairCount p xs ys + pairCount p xs zs := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    simp only [pairCount, List.map_cons, List.sum_cons, List.countP_append] at ih ⊢
    omega

private theorem pairCount_singleton_right (p : V → V → Bool) (xs : List V) (y : V) :
    pairCount p xs [y] = xs.countP (fun x => p x y) := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    simp only [pairCount, List.map_cons, List.sum_cons, List.countP_cons, List.countP_nil] at ih ⊢
    omega

private theorem pairCount_swap {p : V → V → Bool} (hp : ∀ x y, p x y = p y x) (xs ys : List V) :
    pairCount p xs ys = pairCount p ys xs := by
  induction xs with
  | nil =>
    simp [pairCount, List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    have hcons : x :: xs = [x] ++ xs := rfl
    rw [hcons, pairCount_append_left, pairCount_append_right, ih, pairCount_singleton_right]
    simp only [pairCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1
    exact List.countP_congr fun y _ => by rw [hp x y]

private theorem pairCount_even {p : V → V → Bool} (hsymm : ∀ x y, p x y = p y x)
    (hdiag : ∀ x, p x x = false) (xs : List V) : ∃ n, pairCount p xs xs = 2 * n := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨pairCount p [x] xs + n, ?_⟩
    change pairCount p ([x] ++ xs) ([x] ++ xs) = _
    rw [pairCount_append_left, pairCount_append_right, pairCount_append_right,
      pairCount_swap hsymm xs [x], hn]
    have hzero : pairCount p [x] [x] = 0 := by simp [pairCount, hdiag]
    omega

private theorem pairCount_perm_left (p : V → V → Bool) {xs ys : List V} (h : xs.Perm ys) (zs : List V) :
    pairCount p xs zs = pairCount p ys zs := by
  exact (h.map _).sum_nat

private theorem pairCount_perm_right {p : V → V → Bool} (hp : ∀ x y, p x y = p y x)
    {xs ys : List V} (h : xs.Perm ys) (zs : List V) : pairCount p zs xs = pairCount p zs ys := by
  rw [pairCount_swap hp zs xs, pairCount_swap hp zs ys, pairCount_perm_left p h]

private theorem pairCount_row_lower (p : V → V → Bool) (xs ys : List V) (k : Nat)
    (h : ∀ x ∈ xs, k ≤ ys.countP (p x)) : xs.length * k ≤ pairCount p xs ys := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [pairCount, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

private theorem pairCount_filtered_row_lower (p : V → V → Bool) (keep : V → Bool)
    (xs ys : List V) (k : Nat) (h : ∀ x ∈ xs, keep x = true → k ≤ ys.countP (p x)) :
    xs.countP keep * k ≤ pairCount p xs ys := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hx : keep x with
    | false =>
      simp [pairCount, hx] at hxs ⊢
      omega
    | true =>
      have hrow := h x List.mem_cons_self hx
      simp [pairCount, hx, Nat.add_mul] at hxs ⊢
      omega

private theorem pairCount_filter (p : V → V → Bool) (q r : V → Bool) (xs ys : List V) :
    pairCount p (xs.filter q) (ys.filter r) = pairCount (fun x y => q x && (p x y && r y)) xs ys := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    cases hq : q x <;> simp [pairCount, hq, List.countP_filter] at ih ⊢ <;> omega

private theorem pairCount_le_add {p q r s : V → V → Bool} (xs ys : List V)
    (h : ∀ x y, p x y = true → q x y = true ∨ r x y = true ∨ s x y = true) :
    pairCount p xs ys ≤ pairCount q xs ys + pairCount r xs ys + pairCount s xs ys := by
  have row (x : V) : ys.countP (p x) ≤ ys.countP (q x) + ys.countP (r x) + ys.countP (s x) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hc := h x y
      cases hp : p x y <;> cases hq : q x y <;> cases hr : r x y <;> cases hs : s x y <;>
        simp [hp, hq, hr, hs] at hc ⊢ <;> omega
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    have hr := row x
    simp only [pairCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem filter_perm_append {xs : List V} (hnd : xs.Nodup) (p q : V → Bool) :
    (xs.filter p).Perm ((xs.filter fun x => p x && q x) ++ (xs.filter fun x => p x && !q x)) := by
  apply (List.perm_ext_iff_of_nodup (hnd.filter _) ?_).mpr
  · intro x
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq]
  · apply List.nodup_append.mpr
    refine ⟨hnd.filter _, hnd.filter _, ?_⟩
    intro x hx y hy heq
    subst y
    have hp := (List.mem_filter.mp hx).2
    have hq := (List.mem_filter.mp hy).2
    cases h : q x <;> simp [h] at hp hq

private theorem filter_union_three {xs : List V} (hnd : xs.Nodup) (p q : V → Bool) :
    (xs.filter (fun x => p x || q x)).Perm
      (((xs.filter fun x => p x && q x) ++ (xs.filter fun x => p x && !q x)) ++
        (xs.filter fun x => q x && !p x)) := by
  apply (List.perm_ext_iff_of_nodup (hnd.filter _) ?_).mpr
  · intro x
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq]
  · apply List.nodup_append.mpr
    refine ⟨?_, hnd.filter _, ?_⟩
    · exact (filter_perm_append hnd p q).nodup (hnd.filter _)
    · intro x hx y hy heq
      subst y
      have hp := (List.mem_filter.mp ((filter_perm_append hnd p q).mem_iff.mpr hx)).2
      have hq := (List.mem_filter.mp hy).2
      simp [hp] at hq

private def missing [DecidableEq V] (G : Graph V) (x y : V) : Bool :=
  decide (x ≠ y) && !G.adj x y

private theorem missing_symm [DecidableEq V] (G : Graph V) (x y : V) :
    missing G x y = missing G y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp [missing, h, Ne.symm h, G.symm x y]

private theorem count_eq_one_of_mem_eq {xs : List V} [DecidableEq V] (hnd : xs.Nodup)
    (x : V) (hx : x ∈ xs) : xs.countP (fun y => decide (x = y)) = 1 := by
  letI : BEq V := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq V := { eq_of_beq := of_decide_eq_true, rfl := fun {a} => decide_eq_true (Eq.refl a) }
  have heq : xs.countP (fun y => decide (x = y)) = xs.count x := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro y _
    change (decide (x = y) = true ↔ decide (y = x) = true)
    simp [eq_comm]
  rw [heq]
  have hle := List.nodup_iff_count.mp hnd x
  have hpos := List.count_pos_iff.mpr hx
  omega

private theorem missing_row_partition [DecidableEq V] (G : Graph V) {xs : List V}
    (hnd : xs.Nodup) (x : V) (hx : x ∈ xs) :
    xs.length = xs.countP (G.adj x) + xs.countP (missing G x) + 1 := by
  have hpart : xs.length = xs.countP (G.adj x) + xs.countP (fun y => !G.adj x y) := by
    simpa using List.length_eq_countP_add_countP (G.adj x) (l := xs)
  have hindep : ∀ (ys : List V), ys.countP (fun y => !G.adj x y) =
      ys.countP (missing G x) + ys.countP (fun y => decide (x = y)) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      by_cases hxy : x = y
      · subst y
        simp [missing, G.loopless] at *
        omega
      · cases h : G.adj x y <;> simp [missing, hxy, h] at * <;> omega
  rw [hindep, count_eq_one_of_mem_eq hnd x hx] at hpart
  omega

private theorem missing_row_lower [DecidableEq V] (G : Graph V) {xs : List V}
    (hnd : xs.Nodup) (x : V) (hx : x ∈ xs) (D : Nat) (hd : G.degree x ≤ D) :
    xs.length - (D + 1) ≤ xs.countP (missing G x) := by
  have hadj : xs.countP (G.adj x) ≤ G.degree x := by
    rw [List.countP_eq_length_filter, Graph.degree]
    apply List.Nodup.length_le_of_subset (hnd.filter _)
    intro y hy
    exact List.mem_filter.mpr ⟨G.mem_vertices y, (List.mem_filter.mp hy).2⟩
  have hpart := missing_row_partition G hnd x hx
  omega

private theorem pairCount_congr_on_left (p q : V → V → Bool) (xs ys zs : List V)
    (h : ∀ x ∈ xs, ys.countP (p x) = zs.countP (q x)) :
    pairCount p xs ys = pairCount q xs zs := by
  unfold pairCount
  congr 1
  exact List.map_congr_left h

end DenseBlocks

namespace Graph

open DenseBlocks

variable {V : Type u} [DecidableEq V] (G : Graph V)

/-- The membership predicate of a closed neighborhood. -/
def closed (x y : V) : Bool := decide (x = y) || G.adj x y

def closedNeighbors (x : V) : List V := G.vertices.filter (closed G x)

def closedIntersection (x y : V) : List V := G.vertices.filter (fun z => closed G x z && closed G y z)

/-- Ordered nonedges in a closed neighborhood. Each unordered nonedge is counted twice. -/
def closedNonedgeCount (x : V) : Nat := pairCount (missing G) (closedNeighbors G x) (closedNeighbors G x)

/-- A dense vertex has at most the specified budget of unordered nonedges in its closed neighborhood. -/
def DenseAt (budget : Nat) (x : V) : Prop := closedNonedgeCount G x ≤ 2 * budget

theorem length_closedNeighbors (x : V) : (closedNeighbors G x).length = G.degree x + 1 := by
  unfold closedNeighbors
  rw [← List.countP_eq_length_filter, Graph.degree, ← List.countP_eq_length_filter]
  have h : ∀ (xs : List V), xs.countP (closed G x) =
      xs.countP (G.adj x) + xs.countP (fun y => decide (x = y)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      by_cases hxy : x = y
      · subst y
        simp [closed, G.loopless] at *
        omega
      · simp [List.countP_cons, closed, hxy, ih]
        omega
  rw [h, count_eq_one_of_mem_eq G.vertices_nodup x (G.mem_vertices x)]

/-- Edges crossing a cut, counted by their endpoint on the selected side. -/
def boundarySize (S : V → Bool) : Nat :=
  pairCount G.adj (G.vertices.filter S) (G.vertices.filter fun z => !S z)

/-- The boundary of a closed neighborhood in a regular graph has twice as many edges as
    the number of unordered nonedges inside that neighborhood. -/
theorem boundary_closed_eq_nonedge_count {D : Nat} (hregular : G.Regular D) (v : V) :
    G.boundarySize (G.closed v) = G.closedNonedgeCount v := by
  let T := G.closedNeighbors v
  let O := G.vertices.filter (fun z => !G.closed v z)
  change pairCount G.adj T O = pairCount (missing G) T T
  have hpart : G.vertices.Perm (T ++ O) := by
    have hfilter : (G.vertices.filter fun _ => true) = G.vertices := List.filter_eq_self.mpr (by simp)
    simpa [T, O, closedNeighbors, hfilter] using
      filter_perm_append G.vertices_nodup (fun _ => true) (G.closed v)
  have ht : T.length = D + 1 := by simp only [T, length_closedNeighbors, hregular v]
  have hTnd : T.Nodup := G.vertices_nodup.filter _
  apply pairCount_congr_on_left
  intro x hx
  have hrows := missing_row_partition G hTnd x hx
  have hcount := hpart.countP_eq (G.adj x)
  simp only [List.countP_append] at hcount
  have hdegree : G.vertices.countP (G.adj x) = D := by
    rw [List.countP_eq_length_filter, ← Graph.degree, hregular x]
  omega

/-- The overlap count for two closed neighborhoods, before using either density budget. -/
theorem closedIntersection_product_le_nonedge_sum {D : Nat} (hregular : G.Regular D) (x y : V) :
    2 * (G.closedIntersection x y).length * (D + 1 - (G.closedIntersection x y).length) ≤
      G.closedNonedgeCount x + G.closedNonedgeCount y := by
  let I := G.closedIntersection x y
  let A := G.vertices.filter (fun z => G.closed x z && !G.closed y z)
  let B := G.vertices.filter (fun z => G.closed y z && !G.closed x z)
  let U := G.vertices.filter (fun z => G.closed x z || G.closed y z)
  let T := G.closedNeighbors x
  let T' := G.closedNeighbors y
  let p := missing G
  have hT : T.Perm (I ++ A) := filter_perm_append G.vertices_nodup _ _
  have hT' : T'.Perm (I ++ B) := by
    have hI : (G.vertices.filter fun z => G.closed y z && G.closed x z) = I := by
      unfold I closedIntersection
      congr 1
      funext z
      exact Bool.and_comm _ _
    rw [← hI]
    exact filter_perm_append G.vertices_nodup (G.closed y) (G.closed x)
  have hU : U.Perm ((I ++ A) ++ B) := filter_union_three G.vertices_nodup _ _
  have hlenT : T.length = D + 1 := by simp only [T, length_closedNeighbors, hregular x]
  have hlenT' : T'.length = D + 1 := by simp only [T', length_closedNeighbors, hregular y]
  have hTsum := hT.length_eq
  have hT'sum := hT'.length_eq
  have hUsum := hU.length_eq
  simp only [List.length_append] at hTsum hT'sum hUsum
  have hUsize : U.length - (D + 1) = D + 1 - I.length := by omega
  have hlower : I.length * (D + 1 - I.length) ≤ pairCount p I U := by
    apply pairCount_row_lower
    intro z hz
    have hmem : z ∈ U := by
      obtain ⟨hzmem, hzclosed⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨hzmem, Bool.or_eq_true_iff.mpr
        (Or.inl (Bool.and_eq_true_iff.mp hzclosed).1)⟩
    rw [← hUsize]
    exact missing_row_lower G (G.vertices_nodup.filter _) z hmem D (by simp [hregular z])
  have hp : ∀ z w, p z w = p w z := missing_symm G
  have hUpper : 2 * pairCount p I U ≤ pairCount p T T + pairCount p T' T' := by
    rw [pairCount_perm_right hp hU I, pairCount_perm_left _ hT T,
      pairCount_perm_right hp hT (I ++ A), pairCount_perm_left _ hT' T',
      pairCount_perm_right hp hT' (I ++ B)]
    simp only [pairCount_append_left, pairCount_append_right, pairCount_swap hp A I,
      pairCount_swap hp B I]
    omega
  change 2 * I.length * (D + 1 - I.length) ≤ pairCount p T T + pairCount p T' T'
  rw [Nat.mul_assoc]
  omega

/-- If both closed neighborhoods have at most `budget` nonedges, their intersection size `t`
    satisfies `t * (D + 1 - t) ≤ 2 * budget`. -/
theorem dense_intersection_product {D budget : Nat} (hregular : G.Regular D) {x y : V}
    (hx : G.DenseAt budget x) (hy : G.DenseAt budget y) :
    (G.closedIntersection x y).length * (D + 1 - (G.closedIntersection x y).length) ≤ 2 * budget := by
  have h := G.closedIntersection_product_le_nonedge_sum hregular x y
  unfold DenseAt at hx hy
  rw [Nat.mul_assoc] at h
  omega

private theorem length_closedIntersection_le (x y : V) :
    (G.closedIntersection x y).length ≤ (G.closedNeighbors x).length := by
  unfold closedIntersection closedNeighbors
  simp only [← List.countP_eq_length_filter]
  exact List.countP_mono_left fun z _ h => (Bool.and_eq_true_iff.mp h).1

/-- When the overlap threshold has `4 * budget < k * (D + 1)`, dense closed neighborhoods
    meet in fewer than `k` vertices or differ in fewer than `k` vertices on either side. -/
theorem dense_intersection_dichotomy {D budget k : Nat} (hregular : G.Regular D)
    (hthreshold : 4 * budget < k * (D + 1)) {x y : V}
    (hx : G.DenseAt budget x) (hy : G.DenseAt budget y) :
    (G.closedIntersection x y).length < k ∨ D + 1 - (G.closedIntersection x y).length < k := by
  let t := (G.closedIntersection x y).length
  let m := D + 1
  let d := m - t
  change t < k ∨ d < k
  have hprod : t * d ≤ 2 * budget := G.dense_intersection_product hregular hx hy
  have htm : t ≤ m := by
    simpa only [t, m, length_closedNeighbors, hregular x] using G.length_closedIntersection_le x y
  have hm : m = t + d := by omega
  change 4 * budget < k * m at hthreshold
  by_cases ht : t < k
  · exact Or.inl ht
  · by_cases hd : d < k
    · exact Or.inr hd
    · exfalso
      have htd : k * t ≤ t * d := by
        rw [Nat.mul_comm k t]
        exact Nat.mul_le_mul_left t (Nat.le_of_not_gt hd)
      have hdt : k * d ≤ t * d := Nat.mul_le_mul_right d (Nat.le_of_not_gt ht)
      rw [hm, Nat.mul_add] at hthreshold
      omega

private theorem closedIntersection_triangle (x y z : V) :
    (G.closedIntersection x y).length + (G.closedIntersection y z).length ≤
      (G.closedNeighbors y).length + (G.closedIntersection x z).length := by
  unfold closedIntersection closedNeighbors
  simp only [← List.countP_eq_length_filter]
  generalize G.vertices = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
      cases hx : G.closed x a <;> cases hy : G.closed y a <;> cases hz : G.closed z a <;>
        simp [hx, hy, hz] <;> omega

/-- Closed neighborhoods are in the same class when the number of vertices missing from their
    intersection, relative to `D + 1`, is strictly below the threshold `k`. -/
def SameDenseClass (D k : Nat) (x y : V) : Prop :=
  D + 1 - (G.closedIntersection x y).length < k

/-- The large-intersection relation is an equivalence on the dense vertices. -/
theorem dense_class_equivalence {D budget k : Nat} (hregular : G.Regular D)
    (hthreshold : 4 * budget < k * (D + 1)) (hsmall : 3 * k ≤ D + 1) :
    Equivalence (fun x y : {v // G.DenseAt budget v} => G.SameDenseClass D k x.val y.val) := by
  constructor
  · intro x
    have hk : 0 < k := by
      cases k with
      | zero => simp at hthreshold
      | succ => omega
    have h : (G.closedIntersection x.val x.val).length = D + 1 := by
      simpa [closedIntersection, closedNeighbors, hregular x.val] using G.length_closedNeighbors x.val
    simpa [SameDenseClass, h] using hk
  · intro x y hxy
    unfold SameDenseClass at hxy ⊢
    simpa only [closedIntersection, Bool.and_comm] using hxy
  · intro x y z hxy hyz
    unfold SameDenseClass at hxy hyz ⊢
    have hcard := G.closedIntersection_triangle x.val y.val z.val
    rw [G.length_closedNeighbors, hregular y.val] at hcard
    rcases G.dense_intersection_dichotomy hregular hthreshold x.property z.property with h | h
    · omega
    · exact h

/-- Degree into a duplicate-free list representing a set of vertices. -/
def degreeWithin (xs : List V) (x : V) : Nat := xs.countP (G.adj x)

/-- Sum of exterior-to-block degrees equals the edge boundary size. -/
theorem boundary_eq_sum_exterior_degrees (S : List V) (nodup : S.Nodup) :
    G.boundarySize (fun x => decide (x ∈ S)) =
      ((G.vertices.filter fun x => decide (x ∉ S)).map (G.degreeWithin S)).sum := by
  let inside := G.vertices.filter (fun x => decide (x ∈ S))
  let outside := G.vertices.filter (fun x => !decide (x ∈ S))
  have perm : inside.Perm S :=
    (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup G.vertices_nodup) nodup).mpr
      (fun x => by simp [G.mem_vertices])
  change pairCount G.adj inside outside = _
  rw [pairCount_swap G.symm inside outside, pairCount_perm_right G.symm perm outside]
  have eq : outside = G.vertices.filter (fun x => decide (x ∉ S)) := by
    unfold outside
    apply List.filter_congr
    intro x _
    by_cases member : x ∈ S <;> simp [member]
  rw [eq]
  rfl

/-- A sequence of deletions of vertices with fewer than `3D/4` current neighbors. -/
inductive BlockPruning (D : Nat) : List V → List V → Prop where
  | done (xs : List V) : BlockPruning D xs xs
  | step {xs ys : List V} (x : V) (mem : x ∈ xs) (low : 4 * G.degreeWithin xs x < 3 * D) :
      BlockPruning D (xs.eraseP (fun z => decide (x = z))) ys → BlockPruning D xs ys

/-- A sequence of additions of exterior vertices with more than `3D/4` current neighbors. -/
inductive BlockGrowth (D : Nat) : List V → List V → Prop where
  | done (xs : List V) : BlockGrowth D xs xs
  | step {xs ys : List V} (x : V) (outside : x ∉ xs) (high : 3 * D < 4 * G.degreeWithin xs x) :
      BlockGrowth D (x :: xs) ys → BlockGrowth D xs ys

theorem exists_block_pruning (D : Nat) (start : List V) :
    ∃ finish, G.BlockPruning D start finish ∧ ∀ x ∈ finish, 3 * D ≤ 4 * G.degreeWithin finish x := by
  by_cases h : ∃ x ∈ start, 4 * G.degreeWithin start x < 3 * D
  · obtain ⟨x, hx, hlow⟩ := h
    obtain ⟨ys, hprune, hmin⟩ := exists_block_pruning D (start.eraseP (fun z => decide (x = z)))
    exact ⟨ys, .step x hx hlow hprune, hmin⟩
  · exact ⟨start, .done _, fun x hx => Nat.le_of_not_gt fun hlow => h ⟨x, hx, hlow⟩⟩
termination_by start.length
decreasing_by
  rw [List.length_eraseP_of_mem hx (by simp)]
  have hp := List.length_pos_of_mem hx
  omega

omit [DecidableEq V] in
theorem exists_block_growth (D : Nat) (start : List V) (hnd : start.Nodup) :
    ∃ finish, G.BlockGrowth D start finish ∧ finish.Nodup ∧
      ∀ x ∉ finish, 4 * G.degreeWithin finish x ≤ 3 * D := by
  by_cases h : ∃ x ∉ start, 3 * D < 4 * G.degreeWithin start x
  · obtain ⟨x, hx, hhigh⟩ := h
    have hnext := List.nodup_cons.mpr ⟨hx, hnd⟩
    obtain ⟨ys, hgrow, hynd, hmax⟩ := exists_block_growth D (x :: start) hnext
    exact ⟨ys, .step x hx hhigh hgrow, hynd, hmax⟩
  · exact ⟨start, .done _, hnd, fun x hx => Nat.le_of_not_gt fun hhigh => h ⟨x, hx, hhigh⟩⟩
termination_by G.vertices.length - start.length
decreasing_by
  have hle := List.Nodup.length_le_of_subset hnext (fun y _ => G.mem_vertices y)
  simp only [List.length_cons] at hle ⊢
  omega

theorem BlockPruning.nodup {D : Nat} {start finish : List V} (h : G.BlockPruning D start finish)
    (hnd : start.Nodup) : finish.Nodup := by
  induction h with
  | done => exact hnd
  | step _ _ _ _ ih => exact ih (hnd.sublist List.eraseP_sublist)

omit [DecidableEq V] in
theorem BlockGrowth.min_degree {D : Nat} {start finish : List V} (h : G.BlockGrowth D start finish)
    (hmin : ∀ x ∈ start, 3 * D ≤ 4 * G.degreeWithin start x) :
    ∀ x ∈ finish, 3 * D ≤ 4 * G.degreeWithin finish x := by
  induction h with
  | done => exact hmin
  | @step xs ys y _ hhigh _ ih =>
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with hxy | hx
    · subst x
      simpa [degreeWithin, G.loopless] using Nat.le_of_lt hhigh
    · have hstart := hmin x hx
      unfold degreeWithin at hstart ⊢
      rw [List.countP_cons]
      omega

/-- The deletion and addition phases produce a set meeting both `3D/4` degree bounds. -/
theorem exists_stable_block (D : Nat) (start : List V) (hnd : start.Nodup) :
    ∃ pruned finish, G.BlockPruning D start pruned ∧ G.BlockGrowth D pruned finish ∧ finish.Nodup ∧
      (∀ x ∈ finish, 3 * D ≤ 4 * G.degreeWithin finish x) ∧
      (∀ x ∉ finish, 4 * G.degreeWithin finish x ≤ 3 * D) := by
  obtain ⟨xs, hprune, hmin⟩ := G.exists_block_pruning D start
  obtain ⟨ys, hgrow, hynd, hmax⟩ := G.exists_block_growth D xs (BlockPruning.nodup G hprune hnd)
  exact ⟨xs, ys, hprune, hgrow, hynd, BlockGrowth.min_degree G hgrow hmin, hmax⟩

/-- Number of vertices of a block outside its representative's closed neighborhood. -/
def blockAdditions (representative : V) (block : List V) : Nat :=
  G.vertices.countP (fun z => decide (z ∈ block) && !G.closed representative z)

private theorem degreeWithin_eq_countP (xs : List V) (hnd : xs.Nodup) (x : V) :
    G.degreeWithin xs x = G.vertices.countP (fun z => decide (z ∈ xs) && G.adj x z) := by
  have hp : xs.Perm (G.vertices.filter (fun z => decide (z ∈ xs))) := by
    apply (List.perm_ext_iff_of_nodup hnd (G.vertices_nodup.filter _)).mpr
    intro z
    simp [G.mem_vertices z]
  rw [degreeWithin, hp.countP_eq, List.countP_filter]
  exact List.countP_congr (by intro z _; simp [Bool.and_comm])

private theorem degreeWithin_sum_le (x : V) {S T : List V} (hS : S.Nodup) (hT : T.Nodup) :
    G.degreeWithin S x + G.degreeWithin T x ≤ G.degree x +
      G.vertices.countP (fun z => decide (z ∈ S) && decide (z ∈ T)) := by
  rw [G.degreeWithin_eq_countP S hS, G.degreeWithin_eq_countP T hT, Graph.degree,
    ← List.countP_eq_length_filter]
  generalize G.vertices = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    by_cases hs : z ∈ S <;> by_cases ht : z ∈ T <;> cases h : G.adj x z <;>
      simp [hs, ht, h] <;> omega

private theorem intersection_count_le_with_additions (a b : V) (S T : List V) :
    G.vertices.countP (fun z => decide (z ∈ S) && decide (z ∈ T)) ≤
      (G.closedIntersection a b).length + G.blockAdditions a S + G.blockAdditions b T := by
  unfold closedIntersection blockAdditions
  rw [← List.countP_eq_length_filter]
  generalize G.vertices = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    by_cases hs : z ∈ S <;> by_cases ht : z ∈ T <;>
      cases ha : G.closed a z <;> cases hb : G.closed b z <;>
      simp [hs, ht, ha, hb] <;> omega

/-- Two sets of minimum degree at least `3D/4` are disjoint when their representatives'
    closed-neighborhood overlap together with both added parts has size below `D/2`. -/
theorem blocks_disjoint_of_small_overlap {D : Nat} (hregular : G.Regular D) (a b : V)
    {S T : List V} (hS : S.Nodup) (hT : T.Nodup)
    (hminS : ∀ x ∈ S, 3 * D ≤ 4 * G.degreeWithin S x)
    (hminT : ∀ x ∈ T, 3 * D ≤ 4 * G.degreeWithin T x)
    (hsmall : 2 * ((G.closedIntersection a b).length + G.blockAdditions a S + G.blockAdditions b T) < D) :
    ∀ x ∈ S, x ∉ T := by
  intro x hxS hxT
  have hsum := G.degreeWithin_sum_le x hS hT
  rw [hregular x] at hsum
  have hcount := G.intersection_count_le_with_additions a b S T
  have hdegS := hminS x hxS
  have hdegT := hminT x hxT
  omega

/-- Ordered nonedges in the open neighborhood of a vertex. -/
def openNonedgeCount (v : V) : Nat :=
  let neighbors := G.vertices.filter (G.adj v)
  pairCount (missing G) neighbors neighbors

theorem openNonedgeCount_eq_rows (v : V) :
    G.openNonedgeCount v =
      ((G.vertices.filter (G.adj v)).map (fun x =>
        (G.vertices.filter (G.adj v)).countP (fun y => decide (x ≠ y) && !G.adj x y))).sum := rfl

/-- Passing from an open neighborhood to a closed neighborhood adds no missing pairs. -/
theorem closedNonedgeCount_eq_open (v : V) : G.closedNonedgeCount v = G.openNonedgeCount v := by
  let T := G.closedNeighbors v
  let O := G.vertices.filter (G.adj v)
  let p := missing G
  have hp : ∀ x y, p x y = p y x := missing_symm G
  have hperm : T.Perm (v :: O) := by
    apply (List.perm_ext_iff_of_nodup (G.vertices_nodup.filter _) ?_).mpr
    · intro z
      simp only [O, closed, List.mem_filter, List.mem_cons, G.mem_vertices z,
        true_and, Bool.or_eq_true_iff, decide_eq_true_iff]
      exact or_congr eq_comm Iff.rfl
    · apply List.nodup_cons.mpr
      exact ⟨by simp [O, G.loopless v], G.vertices_nodup.filter _⟩
  have hrow : pairCount p [v] O = 0 := by
    simp only [pairCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    apply List.countP_eq_zero.mpr
    intro y hy
    have hadj := (List.mem_filter.mp hy).2
    simp [p, missing, hadj]
  have hdiag : pairCount p [v] [v] = 0 := by simp [p, pairCount, missing]
  change pairCount p T T = pairCount p O O
  rw [pairCount_perm_left _ hperm T, pairCount_perm_right hp hperm (v :: O)]
  change pairCount p ([v] ++ O) ([v] ++ O) = pairCount p O O
  rw [pairCount_append_left, pairCount_append_right, pairCount_append_right,
    pairCount_swap hp O [v], hrow, hdiag]
  omega

/-- The number of unordered nonedges in the closed neighborhood. -/
def closedMissingPairs (v : V) : Nat := G.closedNonedgeCount v / 2

/-- The number of unordered nonedges in the open neighborhood. -/
def openMissingPairs (v : V) : Nat := G.openNonedgeCount v / 2

theorem closedNonedgeCount_eq_twice (v : V) :
    G.closedNonedgeCount v = 2 * G.closedMissingPairs v := by
  obtain ⟨n, hn⟩ := pairCount_even (missing_symm G) (fun x => by simp [missing]) (G.closedNeighbors v)
  change G.closedNonedgeCount v = 2 * n at hn
  unfold closedMissingPairs
  omega

theorem openNonedgeCount_eq_twice (v : V) :
    G.openNonedgeCount v = 2 * G.openMissingPairs v := by
  unfold openMissingPairs
  rw [← G.closedNonedgeCount_eq_open]
  exact G.closedNonedgeCount_eq_twice v

/-- If each addition provides at least `d` boundary edges into the old neighborhood, the
    number of additions times `d` is bounded by the old boundary size. -/
theorem block_additions_mul_le_boundary (a : V) (S : List V) (d : Nat)
    (h : ∀ x ∈ S, G.closed a x = false → d ≤ G.degreeWithin (G.closedNeighbors a) x) :
    G.blockAdditions a S * d ≤ G.boundarySize (G.closed a) := by
  let O := G.vertices.filter (fun z => !G.closed a z)
  have hcnt : G.blockAdditions a S = O.countP (fun z => decide (z ∈ S)) := by
    simp only [blockAdditions, O, List.countP_filter]
  change G.blockAdditions a S * d ≤ pairCount G.adj (G.closedNeighbors a) O
  rw [hcnt, pairCount_swap G.symm (G.closedNeighbors a) O]
  apply pairCount_filtered_row_lower
  intro x hx hsel
  have hnot := (List.mem_filter.mp hx).2
  have hfalse : G.closed a x = false := by
    cases hval : G.closed a x <;> simp [hval] at hnot ⊢
  exact h x (of_decide_eq_true hsel) hfalse

private theorem degreeWithin_rep_le_of_class_outside {D k : Nat} (a x : V)
    (hcls : G.SameDenseClass D k a x) (houtside : G.closed a x = false) :
    D + 1 - k ≤ G.degreeWithin (G.closedNeighbors a) x := by
  have hsubset : (G.closedIntersection a x).length ≤ G.degreeWithin (G.closedNeighbors a) x := by
    unfold closedIntersection closedNeighbors degreeWithin
    rw [← List.countP_eq_length_filter, List.countP_filter]
    apply List.countP_mono_left
    intro z _ h
    obtain ⟨ha, hx⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨?_, ha⟩
    rcases Bool.or_eq_true_iff.mp (show (decide (x = z) || G.adj x z) = true from hx) with heq | hAdj
    · have heq' : x = z := of_decide_eq_true heq
      subst z
      simp [houtside] at ha
    · exact hAdj
  unfold SameDenseClass at hcls
  omega

/-- The initial insertion of all members of one dense class has the budget asserted in
    the proof of Lemma 4.1, with the threshold stated in integer form. -/
theorem dense_class_additions_bound {D budget k : Nat} (hregular : G.Regular D) (a : V)
    (hdense : G.DenseAt budget a) (S : List V) (hcls : ∀ x ∈ S, G.SameDenseClass D k a x) :
    G.blockAdditions a S * (D + 1 - k) ≤ 2 * budget := by
  have h := G.block_additions_mul_le_boundary a S (D + 1 - k) (fun x hx houtside =>
    G.degreeWithin_rep_le_of_class_outside a x (hcls x hx) houtside)
  rw [G.boundary_closed_eq_nonedge_count hregular a] at h
  exact Nat.le_trans h hdense

/-- Number of original closed-neighborhood vertices absent from the current block. -/
def blockDeletions (a : V) (S : List V) : Nat :=
  (G.closedNeighbors a).countP (fun z => !decide (z ∈ S))

private theorem degreeWithin_le_rep_additions (a x : V) (S : List V) (hnd : S.Nodup) :
    G.degreeWithin S x ≤ G.degreeWithin (G.closedNeighbors a) x + G.blockAdditions a S := by
  rw [G.degreeWithin_eq_countP S hnd]
  unfold degreeWithin closedNeighbors blockAdditions
  rw [List.countP_filter]
  generalize G.vertices = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    by_cases hmem : z ∈ S <;> cases hclosed : G.closed a z <;> cases hadj : G.adj x z <;>
      simp [hmem, hclosed, hadj] <;> omega

private theorem degreeWithin_rep_le_deletions (a x : V) (S : List V) (hnd : S.Nodup) :
    G.degreeWithin (G.closedNeighbors a) x ≤ G.degreeWithin S x + G.blockDeletions a S := by
  rw [G.degreeWithin_eq_countP S hnd]
  unfold degreeWithin blockDeletions closedNeighbors
  rw [List.countP_filter, List.countP_filter]
  generalize G.vertices = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    by_cases hmem : z ∈ S <;> cases hclosed : G.closed a z <;> cases hadj : G.adj x z <;>
      simp [hmem, hclosed, hadj] <;> omega

private theorem degreeWithin_rep_le_of_class {D k : Nat} (a x : V)
    (hcls : G.SameDenseClass D k a x) : D - k ≤ G.degreeWithin (G.closedNeighbors a) x := by
  have hcount : (G.closedIntersection a x).length =
      (G.closedNeighbors a).countP (G.closed x) := by
    simp only [closedIntersection, closedNeighbors, ← List.countP_eq_length_filter, List.countP_filter]
    exact List.countP_congr (fun z _ => by rw [Bool.and_comm])
  have hrows : ∀ T : List V, T.countP (G.closed x) = G.degreeWithin T x +
      T.countP (fun z => decide (x = z)) := by
    intro T
    induction T with
    | nil => simp [degreeWithin]
    | cons y ys ih =>
      by_cases heq : x = y
      · subst y
        simp [G.loopless, closed, degreeWithin] at ih ⊢
        omega
      · simp [List.countP_cons, heq, closed, degreeWithin] at ih ⊢
        omega
  have hone : (G.closedNeighbors a).countP (fun z => decide (x = z)) ≤ 1 := by
    by_cases hx : x ∈ G.closedNeighbors a
    · simp only [count_eq_one_of_mem_eq (xs := G.closedNeighbors a) (G.vertices_nodup.filter _) x hx,
        Nat.le_refl]
    · have hzero : (G.closedNeighbors a).countP (fun z => decide (x = z)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy heq
        have heqy : x = y := of_decide_eq_true heq
        exact hx (heqy ▸ hy)
      omega
  unfold SameDenseClass at hcls
  rw [hcount, hrows] at hcls
  omega

private theorem count_le_of_mul_lt_succ (c m L : Nat) (h : c * m < (L + 1) * m) : c ≤ L := by
  by_cases hc : c ≤ L
  · exact hc
  · have hle := Nat.mul_le_mul_right m (show L + 1 ≤ c by omega)
    omega

/-- During block growth, every exterior vertex keeps a lower bound on its number of neighbors
    in the representative neighborhood. Its cut budget bounds the number of new vertices. -/
theorem BlockGrowth.additions_bound {D : Nat} {start finish : List V} (trace : G.BlockGrowth D start finish)
    (a : V) (m L : Nat) (boundary : G.boundarySize (G.closed a) < (L + 1) * m)
    (slack : 4 * (m + L) ≤ 3 * D) (hnd : start.Nodup)
    (startQuality : ∀ x ∈ start, G.closed a x = false → m ≤ G.degreeWithin (G.closedNeighbors a) x) :
    G.blockAdditions a finish ≤ L := by
  induction trace with
  | done xs =>
    exact count_le_of_mul_lt_succ _ _ _
      (Nat.lt_of_le_of_lt (G.block_additions_mul_le_boundary a xs m startQuality) boundary)
  | @step xs ys x hout hhigh _ ih =>
    apply ih (List.nodup_cons.mpr ⟨hout, hnd⟩)
    intro y hymem hyclosed
    rcases List.mem_cons.mp hymem with heq | hmem
    · subst y
      have ha := count_le_of_mul_lt_succ _ _ _
        (Nat.lt_of_le_of_lt (G.block_additions_mul_le_boundary a xs m startQuality) boundary)
      have hd := G.degreeWithin_le_rep_additions a x xs hnd
      omega
    · exact startQuality y hmem hyclosed

private theorem block_deletions_mul_le_nonedge_count (a : V) (S : List V) (m : Nat)
    (h : ∀ x ∈ G.closedNeighbors a, x ∉ S → m ≤ (G.closedNeighbors a).countP (missing G x)) :
    G.blockDeletions a S * m ≤ G.closedNonedgeCount a := by
  apply pairCount_filtered_row_lower
  intro x hx hsel
  exact h x hx (by simpa using hsel)

/-- During pruning, a budget on missing pairs bounds the number of deleted vertices, and
    every vertex required to remain in the block remains. -/
theorem BlockPruning.deletions_bound {D k : Nat} {start finish : List V}
    (trace : G.BlockPruning D start finish) (hregular : G.Regular D)
    (a : V) (m L : Nat) (required : V → Prop)
    (budget : G.closedNonedgeCount a < (L + 1) * m)
    (margin : 4 * (m + L) ≤ D) (classMargin : 4 * (k + L) ≤ D)
    (hnd : start.Nodup)
    (belongs : ∀ x ∈ start, x ∈ G.closedNeighbors a ∨ required x)
    (classClose : ∀ x, required x → G.SameDenseClass D k a x)
    (classKeep : ∀ x, required x → x ∈ start)
    (quality : ∀ x ∈ G.closedNeighbors a, x ∉ start → m ≤ (G.closedNeighbors a).countP (missing G x)) :
    G.blockDeletions a finish ≤ L ∧ ∀ x, required x → x ∈ finish := by
  induction trace with
  | done xs =>
    exact ⟨count_le_of_mul_lt_succ _ _ _ (Nat.lt_of_le_of_lt
      (G.block_deletions_mul_le_nonedge_count a xs m quality) budget), classKeep⟩
  | @step xs ys x hx hlow _ ih =>
    let after := xs.eraseP (fun z => decide (x = z))
    have hdeleted := count_le_of_mul_lt_succ _ _ _ (Nat.lt_of_le_of_lt
      (G.block_deletions_mul_le_nonedge_count a xs m quality) budget)
    have hsub : after ⊆ xs := List.eraseP_subset
    have hxnot : ¬required x := by
      intro hreq
      have h1 := G.degreeWithin_rep_le_of_class a x (classClose x hreq)
      have h2 := G.degreeWithin_rep_le_deletions a x xs hnd
      omega
    have hxT : x ∈ G.closedNeighbors a := (belongs x hx).resolve_right hxnot
    have hxmiss : m ≤ (G.closedNeighbors a).countP (missing G x) := by
      have hclose := G.length_closedNeighbors a
      rw [hregular a] at hclose
      have hrow := missing_row_partition G (xs := G.closedNeighbors a) (G.vertices_nodup.filter _) x hxT
      have hdeg := G.degreeWithin_rep_le_deletions a x xs hnd
      unfold degreeWithin at hdeg
      change 4 * xs.countP (G.adj x) < 3 * D at hlow
      omega
    apply ih (hnd.sublist List.eraseP_sublist) (fun y hy => belongs y (hsub hy))
    · intro y hy
      have hne : x ≠ y := fun heq => hxnot (heq ▸ hy)
      exact (List.mem_eraseP_of_neg (l := xs) (p := fun z => decide (x = z)) (by simp [hne])).mpr
        (classKeep y hy)
    · intro y hyT hya
      by_cases heq : x = y
      · subst y
        exact hxmiss
      · apply quality y hyT
        intro hy
        apply hya
        exact (List.mem_eraseP_of_neg (l := xs) (p := fun z => decide (x = z)) (by simp [heq])).mpr hy

private theorem block_card_accounting {D : Nat} (hregular : G.Regular D) (a : V)
    (S : List V) (hnd : S.Nodup) : S.length + G.blockDeletions a S = D + 1 + G.blockAdditions a S := by
  have hp : S.Perm (G.vertices.filter (fun z => decide (z ∈ S))) := by
    apply (List.perm_ext_iff_of_nodup hnd (G.vertices_nodup.filter _)).mpr
    intro z
    simp [G.mem_vertices z]
  rw [hp.length_eq, ← hregular a, ← G.length_closedNeighbors a]
  unfold blockDeletions closedNeighbors blockAdditions
  rw [List.countP_filter]
  simp only [← List.countP_eq_length_filter]
  generalize G.vertices = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    by_cases hz : z ∈ S <;> cases hclose : G.closed a z <;>
      simp [hz, hclose] <;> omega

omit [DecidableEq V] in
private theorem pairCount_degree_rows {D : Nat} (hregular : G.Regular D) (xs : List V) :
    pairCount G.adj xs G.vertices = xs.length * D := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    have hd : G.vertices.countP (G.adj x) = D := by
      rw [List.countP_eq_length_filter, ← Graph.degree, hregular x]
    simp only [pairCount, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

private theorem boundary_le_of_edits {D : Nat} (hregular : G.Regular D) (a : V) (S : List V) :
    G.boundarySize (fun z => decide (z ∈ S)) ≤
      G.boundarySize (G.closed a) + G.blockAdditions a S * D + G.blockDeletions a S * D := by
  let keep := fun z => decide (z ∈ S)
  let T := G.closed a
  let added := fun z => keep z && !T z
  let removed := fun z => !keep z && T z
  let xs := G.vertices
  have h := pairCount_le_add (p := fun x y => keep x && (G.adj x y && !keep y))
    (q := fun x y => T x && (G.adj x y && !T y))
    (r := fun x y => added x && (G.adj x y && true))
    (s := fun x y => true && (G.adj x y && removed y)) xs xs (by
      intro x y hxy
      cases hx : keep x <;> cases hy : keep y <;> cases hax : T x <;> cases hay : T y <;>
        simp [added, removed, hx, hy, hax, hay] at hxy ⊢ <;> simp_all)
  rw [← pairCount_filter, ← pairCount_filter, ← pairCount_filter, ← pairCount_filter] at h
  have htrue : (xs.filter fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
  rw [htrue, pairCount_swap G.symm xs (xs.filter removed), G.pairCount_degree_rows hregular,
    G.pairCount_degree_rows hregular] at h
  have hadd : (xs.filter added).length = G.blockAdditions a S := by
    rw [← List.countP_eq_length_filter]
    rfl
  have hrem : (xs.filter removed).length = G.blockDeletions a S := by
    unfold blockDeletions closedNeighbors
    rw [← List.countP_eq_length_filter, List.countP_filter]
  rw [hadd, hrem] at h
  simpa only [boundarySize, keep, T, xs] using h

private theorem BlockPruning.subset {D : Nat} {S T : List V} (h : G.BlockPruning D S T) : T ⊆ S := by
  induction h with
  | done => exact fun _ hx => hx
  | step _ _ _ _ ih => exact fun _ hx => List.eraseP_subset (ih hx)

omit [DecidableEq V] in
private theorem BlockGrowth.superset {D : Nat} {S T : List V} (h : G.BlockGrowth D S T) : S ⊆ T := by
  induction h with
  | done => exact fun _ hx => hx
  | step _ _ _ _ ih => exact fun _ hx => ih (List.mem_cons_of_mem _ hx)

private theorem blockDeletions_le_of_subset (a : V) {S T : List V} (h : S ⊆ T) :
    G.blockDeletions a T ≤ G.blockDeletions a S := by
  apply List.countP_mono_left
  intro x _ hx
  have hx' : x ∉ T := by simpa using hx
  show (!decide (x ∈ S)) = true
  simpa using (show x ∉ S from fun hs => hx' (h hs))

/-- Quantitative conclusions for a single dense block. -/
structure DenseBlock (D r : Nat) (representative : V) (vertices : List V) : Prop where
  nodup : vertices.Nodup
  additions : G.blockAdditions representative vertices ≤ 32 * r
  deletions : G.blockDeletions representative vertices ≤ 32 * r
  size_lower : D + 1 ≤ vertices.length + 32 * r
  size_upper : vertices.length ≤ D + 1 + 32 * r
  internal_degree : ∀ x ∈ vertices, 3 * D ≤ 4 * G.degreeWithin vertices x
  exterior_degree : ∀ x ∉ vertices, 4 * G.degreeWithin vertices x ≤ 3 * D
  boundary : G.boundarySize (fun z => decide (z ∈ vertices)) ≤ 66 * r * D

private theorem exists_dense_class_block {D budget r : Nat} (hregular : G.Regular D)
    (hr : 0 < r) (hlarge : 1024 * r ≤ D) (hbudget : budget ≤ r * D)
    (a : V) (hdense : G.DenseAt budget a) (required : V → Prop)
    (hclose : ∀ x, required x → G.SameDenseClass D (8 * r) a x) :
    ∃ S, G.DenseBlock D r a S ∧ ∀ x, required x → x ∈ S := by
  classical
  let m := D / 8
  let L := 32 * r
  let K := 8 * r
  have hm : 0 < m := by omega
  have hD : D ≤ 16 * m := by omega
  have hprod := Nat.mul_le_mul_left (2 * r) hD
  have hbud := Nat.mul_le_mul_left 2 hbudget
  have hprod' : 2 * (r * D) ≤ L * m := by
    calc
      2 * (r * D) = (2 * r) * D := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2 * r) * (16 * m) := hprod
      _ = (2 * 16) * r * m := by ac_rfl
      _ = L * m := rfl
  have hnear : G.closedNonedgeCount a < (L + 1) * m := by
    unfold DenseAt at hdense
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hmargin : 4 * (m + L) ≤ D := by omega
  have hclassmargin : 4 * (K + L) ≤ D := by omega
  let start := G.vertices.filter (fun x => G.closed a x || decide (required x))
  have startNodup : start.Nodup := G.vertices_nodup.filter _
  have startInside : ∀ x ∈ G.closedNeighbors a, x ∈ start := by
    intro x hx
    have hx' := (List.mem_filter.mp hx).2
    exact List.mem_filter.mpr ⟨G.mem_vertices x, Bool.or_eq_true_iff.mpr (Or.inl hx')⟩
  have startRequired : ∀ x, required x → x ∈ start := by
    intro x hx
    exact List.mem_filter.mpr ⟨G.mem_vertices x, Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hx))⟩
  have startBelongs : ∀ x ∈ start, x ∈ G.closedNeighbors a ∨ required x := by
    intro x hx
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hx).2 with hc | hr
    · exact Or.inl (List.mem_filter.mpr ⟨G.mem_vertices x, hc⟩)
    · exact Or.inr (of_decide_eq_true hr)
  obtain ⟨pruned, S, prune, grow, hnd, hmin, hmax⟩ := G.exists_stable_block D start startNodup
  have hpruned := BlockPruning.deletions_bound G prune hregular a m L required hnear hmargin
    hclassmargin startNodup startBelongs hclose startRequired
    (fun x hx hn => False.elim (hn (startInside x hx)))
  have hpruneSub := BlockPruning.subset G prune
  have hgrowSup := BlockGrowth.superset G grow
  have hGrows : G.blockAdditions a S ≤ L := by
    apply BlockGrowth.additions_bound G grow a m L
    · rwa [G.boundary_closed_eq_nonedge_count hregular a]
    · omega
    · exact BlockPruning.nodup G prune startNodup
    · intro x hx houtside
      have hreq : required x := (startBelongs x (hpruneSub hx)).resolve_left (by
        intro hT
        have hpos := (List.mem_filter.mp hT).2
        simp [houtside] at hpos)
      have hdeg := G.degreeWithin_rep_le_of_class_outside a x (hclose x hreq) houtside
      omega
  have hDels : G.blockDeletions a S ≤ L := Nat.le_trans (G.blockDeletions_le_of_subset a hgrowSup) hpruned.1
  have hcard := G.block_card_accounting hregular a S hnd
  have hcut := G.boundary_le_of_edits hregular a S
  have hcutA := Nat.mul_le_mul_right D hGrows
  have hcutD := Nat.mul_le_mul_right D hDels
  have h66 : 2 * (r * D) + L * D + L * D = 66 * r * D := by
    simp only [L, Nat.mul_assoc]
    omega
  rw [G.boundary_closed_eq_nonedge_count hregular a] at hcut
  have hcutBound : G.boundarySize (fun z => decide (z ∈ S)) ≤ 66 * r * D := by
    refine Nat.le_trans hcut ?_
    rw [← h66]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans hdense hbud) hcutA) hcutD
  refine ⟨S, ⟨hnd, hGrows, hDels, by omega, by omega, hmin, hmax, hcutBound⟩,
    fun x hx => hgrowSup (hpruned.2 x hx)⟩

/-- Quantitative integer form of Lemma 4.1. A dense vertex has at most `budget` unordered
    nonedges in its closed neighborhood. If `budget ≤ r * D` and `r ≤ D/1024`, disjoint
    blocks cover all dense vertices. Their size differs from `D + 1` by at most `32r`
    and their boundary has size at most `66rD`. -/
theorem exists_dense_block_decomposition {D budget r : Nat} (hregular : G.Regular D)
    (hr : 0 < r) (hlarge : 1024 * r ≤ D) (hbudget : budget ≤ r * D) :
    ∃ (I : Type u) (indices : List I) (representative : I → V) (blocks : I → List V),
      (∀ i, i ∈ indices) ∧
      (∀ i, G.DenseAt budget (representative i) ∧ G.DenseBlock D r (representative i) (blocks i)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j) ∧
      (∀ x, G.DenseAt budget x → ∃ i, x ∈ blocks i) ∧
      ∀ x, (∀ i, x ∉ blocks i) → 2 * budget < G.openNonedgeCount x := by
  classical
  have hmul : 4 * budget < (8 * r) * (D + 1) := by
    have h := Nat.mul_le_mul_left 4 hbudget
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  have hsmall : 3 * (8 * r) ≤ D + 1 := by omega
  let Dense := {x : V // G.DenseAt budget x}
  let relation : Setoid Dense := ⟨fun x y => G.SameDenseClass D (8 * r) x.val y.val,
    G.dense_class_equivalence hregular hmul hsmall⟩
  let I := Quotient relation
  let denseClass (x : Dense) : I := Quotient.mk relation x
  have rep_exists (i : I) : ∃ x : Dense, denseClass x = i := Quotient.exists_rep i
  let rep (i : I) : Dense := Classical.choose (rep_exists i)
  have rep_spec (i : I) : denseClass (rep i) = i := Classical.choose_spec (rep_exists i)
  let representative (i : I) : V := (rep i).val
  let indices : List I := G.vertices.filterMap fun x =>
    if hx : G.DenseAt budget x then some (denseClass ⟨x, hx⟩) else none
  have hindices : ∀ i, i ∈ indices := by
    intro i
    apply List.mem_filterMap.mpr
    refine ⟨(rep i).val, G.mem_vertices _, ?_⟩
    rw [dif_pos (rep i).property, rep_spec i]
  let required (i : I) (x : V) : Prop := ∃ hx : G.DenseAt budget x, denseClass ⟨x, hx⟩ = i
  have hclose (i : I) : ∀ x, required i x → G.SameDenseClass D (8 * r) (representative i) x := by
    rintro x ⟨hx, hi⟩
    exact Quotient.exact ((rep_spec i).trans hi.symm)
  have block_exists (i : I) : ∃ S, G.DenseBlock D r (representative i) S ∧
      ∀ x, required i x → x ∈ S :=
    G.exists_dense_class_block hregular hr hlarge hbudget (representative i) (rep i).property (required i) (hclose i)
  let blocks (i : I) : List V := Classical.choose (block_exists i)
  have hblock (i : I) : G.DenseBlock D r (representative i) (blocks i) ∧
      ∀ x, required i x → x ∈ blocks i := Classical.choose_spec (block_exists i)
  have hcover : ∀ x, G.DenseAt budget x → ∃ i, x ∈ blocks i := by
    intro x hx
    let i := denseClass ⟨x, hx⟩
    exact ⟨i, (hblock i).2 x ⟨hx, rfl⟩⟩
  refine ⟨I, indices, representative, blocks, hindices, fun i => ⟨(rep i).property, (hblock i).1⟩,
    ?_, hcover, ?_⟩
  · intro i j hne
    have hdiff : ¬G.SameDenseClass D (8 * r) (representative i) (representative j) := by
      intro hij
      have heq : denseClass (rep i) = denseClass (rep j) := Quotient.sound (s := relation) hij
      exact hne ((rep_spec i).symm.trans (heq.trans (rep_spec j)))
    have hoverlap := (G.dense_intersection_dichotomy hregular hmul (rep i).property (rep j).property).resolve_right hdiff
    have hI := (hblock i).1
    have hJ := (hblock j).1
    apply G.blocks_disjoint_of_small_overlap hregular (representative i) (representative j)
      hI.nodup hJ.nodup hI.internal_degree hJ.internal_degree
    have hia := hI.additions
    have hja := hJ.additions
    change (G.closedIntersection (representative i) (representative j)).length < 8 * r at hoverlap
    omega
  · intro x hx
    rw [← G.closedNonedgeCount_eq_open]
    exact Nat.lt_of_not_ge fun hd =>
      Exists.elim (hcover x hd) (fun i hi => hx i hi)

private theorem nat_le_floor_toNat_iff (n : Nat) (x : Rat) (hx : 0 ≤ x) :
    n ≤ x.floor.toNat ↔ (n : Rat) ≤ x := by
  have hfloor : (0 : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  calc
    n ≤ x.floor.toNat ↔ (n : Int) ≤ (x.floor.toNat : Int) := Int.ofNat_le.symm
    _ ↔ (n : Int) ≤ x.floor := by rw [Int.toNat_of_nonneg hfloor]
    _ ↔ (n : Rat) ≤ x := by
      simpa only [Rat.intCast_natCast] using (Rat.le_floor_iff (x := (n : Int)) (a := x))

/-- Rational-parameter version of Lemma 4.1. The integer parameters are
    `budget = floor (ε D²)` and `r = ceil (ε D)`.
    The hypotheses `1 ≤ ε D` and `1024(ε D + 1) ≤ D` ensure `r ≤ 2 ε D` and allow the
    integer decomposition to be applied. -/
theorem exists_dense_block_decomposition_rational {D : Nat} (hregular : G.Regular D)
    (ε : Rat) (hlower : 1 ≤ ε * (D : Rat)) (hupper : 1024 * (ε * (D : Rat) + 1) ≤ (D : Rat)) :
    ∃ (r : Nat) (I : Type u) (indices : List I) (representative : I → V) (blocks : I → List V),
      (r : Rat) ≤ 2 * (ε * (D : Rat)) ∧ (∀ i, i ∈ indices) ∧
      (∀ i, (G.closedMissingPairs (representative i) : Rat) ≤ (ε * (D : Rat)) * (D : Rat) ∧
        G.DenseBlock D r (representative i) (blocks i)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j) ∧
      (∀ x, (G.closedMissingPairs x : Rat) ≤ (ε * (D : Rat)) * (D : Rat) → ∃ i, x ∈ blocks i) ∧
      ∀ x, (∀ i, x ∉ blocks i) → (ε * (D : Rat)) * (D : Rat) < (G.openMissingPairs x : Rat) := by
  let e := ε * (D : Rat)
  let E := e * (D : Rat)
  let budget := E.floor.toNat
  let r := e.ceil.toNat
  have eNonneg : 0 ≤ e := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hlower
  have ENonneg : 0 ≤ E := Rat.mul_nonneg eNonneg Rat.natCast_nonneg
  have ePos : 0 < e := Rat.not_le.mp fun h => (by decide : ¬ (1 : Rat) ≤ 0) (Rat.le_trans hlower h)
  have ceilPos : (0 : Int) < e.ceil := Rat.lt_ceil_iff.mpr (by simpa using ePos)
  have rPos : 0 < r := by
    dsimp only [r]
    omega
  have castRound : (r : Rat) = (e.ceil : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt ceilPos)]
  have eLeRound : e ≤ (r : Rat) := by rw [castRound]; exact Rat.le_ceil
  have roundLe : (r : Rat) ≤ e + 1 := by
    rw [castRound]
    exact Rat.le_of_lt Rat.ceil_lt
  have rUpper : 1024 * r ≤ D := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left roundLe (by decide : (0 : Rat) ≤ 1024)) hupper
  have numericBudget : budget ≤ r * D := by
    have hb : (budget : Rat) ≤ E := (nat_le_floor_toNat_iff budget E ENonneg).mp (Nat.le_refl _)
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right eLeRound Rat.natCast_nonneg)
  have rWindow : (r : Rat) ≤ 2 * e := by
    have hstep : e + 1 ≤ e + e := Rat.add_le_add_left.mpr hlower
    have htwo : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
    have hdoubled := Rat.add_mul (1 : Rat) 1 e
    rw [htwo, Rat.one_mul] at hdoubled
    rw [hdoubled]
    exact Rat.le_trans roundLe hstep
  have dense_iff (x : V) : G.DenseAt budget x ↔ (G.closedMissingPairs x : Rat) ≤ E := by
    unfold DenseAt
    rw [G.closedNonedgeCount_eq_twice]
    exact (show 2 * G.closedMissingPairs x ≤ 2 * budget ↔ G.closedMissingPairs x ≤ budget by omega).trans
      (nat_le_floor_toNat_iff _ _ ENonneg)
  obtain ⟨I, indices, rep, blocks, complete, quality, disjoint, cover, sparse⟩ :=
    G.exists_dense_block_decomposition hregular rPos rUpper numericBudget
  refine ⟨r, I, indices, rep, blocks, rWindow, complete,
    fun i => ⟨(dense_iff (rep i)).mp (quality i).1, (quality i).2⟩, disjoint,
    fun x hx => cover x ((dense_iff x).mpr hx), ?_⟩
  intro x hx
  have h := sparse x hx
  rw [G.openNonedgeCount_eq_twice] at h
  apply Rat.not_le.mp
  intro hbad
  have hbudget := (nat_le_floor_toNat_iff _ _ ENonneg).mpr hbad
  omega

end Graph

end WeakTotalColoring

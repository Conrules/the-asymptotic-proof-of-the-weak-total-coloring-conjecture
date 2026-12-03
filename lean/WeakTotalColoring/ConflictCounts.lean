import WeakTotalColoring.ConflictCleanup
import WeakTotalColoring.HeavyItems

namespace WeakTotalColoring

universe u v w z

/-- The label assumptions used in Lemma 13.1. Conflicting items have
same-colored labels at adjacent vertices, and each label identifies its item. -/
structure LabelledConflictHost {V : Type w} (G : Graph V)
    {S : Type u} {I : Type v} (H : MultiHypergraph S I) (C : Type z) where
  conflict : ItemConflicts I
  labels : I → List (V × C)
  unique_label : ∀ {a b : I} {p}, p ∈ labels a → p ∈ labels b → a = b
  conflict_label : ∀ {a b : I}, conflict.adjacent a b = true →
    ∃ x y c, (x,c) ∈ labels a ∧ (y,c) ∈ labels b ∧ G.Adj x y

namespace LabelledConflictHost

variable {V : Type w} {S : Type u} {I : Type v} {C : Type z}
variable {G : Graph V} {H : MultiHypergraph S I} (d : LabelledConflictHost G H C)

private noncomputable def owner (label : V × C) : Option I :=
  open Classical in
  if h : ∃ i, label ∈ d.labels i then some (Classical.choose h) else none

private theorem owner_eq {label : V × C} {i : I} (h : label ∈ d.labels i) :
    d.owner label = some i := by
  have hex : ∃ j, label ∈ d.labels j := ⟨i, h⟩
  unfold owner
  rw [dif_pos hex, d.unique_label (Classical.choose_spec hex) h]

private def possibleLabels (i : I) : List (V × C) :=
  (d.labels i).flatMap fun label =>
    (G.vertices.filter (G.adj label.1)).map (fun y => (y, label.2))

private theorem possibleLabels_length_le {D : Nat} (degrees : ∀ v, G.degree v ≤ D)
    (i : I) : (d.possibleLabels i).length ≤ (d.labels i).length * D := by
  unfold possibleLabels
  induction d.labels i with
  | nil => simp
  | cons label labels ih =>
    have hdeg : (G.vertices.filter (G.adj label.1)).length ≤ D := degrees label.1
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
    omega

/-- The labelled conflict graph has conflict degree at most bD.
The labelling need only witness conflicts, so the same bound applies
to an arbitrary subgraph of the labelled conflict graph. -/
theorem conflictDegree_le {b D : Nat} (labels_per_item : ∀ i, (d.labels i).length ≤ b)
    (degrees : ∀ v, G.degree v ≤ D) (i : I) :
    (H.items.filter (d.conflict.adjacent i)).length ≤ b * D := by
  have hsub : H.items.filter (d.conflict.adjacent i) ⊆ (d.possibleLabels i).filterMap d.owner := by
    intro j hj
    obtain ⟨x,y,c,hx,hy,hxy⟩ := d.conflict_label (List.mem_filter.mp hj).2
    apply List.mem_filterMap.mpr
    refine ⟨(y,c), ?_, d.owner_eq hy⟩
    exact List.mem_flatMap.mpr ⟨(x,c), hx, List.mem_map.mpr
      ⟨y, List.mem_filter.mpr ⟨G.mem_vertices y, hxy⟩, rfl⟩⟩
  calc
    _ ≤ ((d.possibleLabels i).filterMap d.owner).length :=
      (List.filter_sublist.nodup H.items_nodup).length_le_of_subset hsub
    _ ≤ (d.possibleLabels i).length := List.length_filterMap_le _ _
    _ ≤ (d.labels i).length * D := d.possibleLabels_length_le degrees i
    _ ≤ b * D := Nat.mul_le_mul_right D (labels_per_item i)

end LabelledConflictHost

namespace ConflictCleanup

variable {S : Type u} {I : Type v} {H : MultiHypergraph S I} (d : ConflictCleanup H)

private def indicator (b : Bool) : Nat := if b then 1 else 0

private theorem indicator_sum {A : Type _} (l : List A) (p : A → Bool) :
    (l.map (fun x => indicator (p x))).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases hx : p x <;> simp [indicator] <;> omega

private theorem plus_sum {A : Type _} (l : List A) (p q : A → Nat) :
    (l.map (fun x => p x + q x)).sum = (l.map p).sum + (l.map q).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_sum_commute {A : Type _} {B : Type _} (rows : List A) (columns : List B)
    (f : A → B → Nat) :
    (rows.map (fun r => (columns.map (f r)).sum)).sum =
      (columns.map (fun c => (rows.map (fun r => f r c)).sum)).sum := by
  induction rows with
  | nil =>
    change 0 = (columns.map (fun _ => 0)).sum
    induction columns with
    | nil => rfl
    | cons c columns ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (plus_sum columns (f r) (fun c => (rows.map (fun r => f r c)).sum)).symm

private theorem filter_mul_le_sum {A : Type _} (l : List A) (p : A → Bool) (f : A → Nat)
    (threshold : Nat) (localBound : ∀ a ∈ l, p a = true → threshold ≤ f a) :
    (l.filter p).length * threshold ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    specialize ih (fun a ha => localBound a (List.mem_cons_of_mem _ ha))
    cases hx : p x
    · simp [hx]; omega
    · have hb := localBound x List.mem_cons_self hx
      simp [hx, Nat.succ_mul]; omega

/-- Count the slots for which one item is heavy by counting all
incidences of its conflicting items. For a k-uniform host the right
side is k times its unsampled conflict degree. -/
theorem heavy_slots_count_le {k : Nat} (uniform : H.IsUniform k) (i : I) :
    let heavySlots := H.slots.filter (fun s => open Classical in decide (d.HeavyFor i s))
    heavySlots.length * (d.heavyLimit + 1) ≤
      (H.items.filter (d.conflict.adjacent i)).length * k := by
  classical
  let row := H.items.filter (d.conflict.adjacent i)
  let coldeg := fun s => (row.filter fun j => H.contains j s).length
  have hdeg (s : S) : coldeg s = d.conflictThrough (fun _ => true) i s := by
    change ((H.items.filter (d.conflict.adjacent i)).filter (fun j => H.contains j s)).length =
      d.conflictThrough (fun _ => true) i s
    rw [List.filter_filter]
    change (H.items.filter (fun j => H.contains j s && d.conflict.adjacent i j)).length =
      (H.items.filter (fun j => true && (d.conflict.adjacent i j && H.contains j s))).length
    simp only [Bool.true_and]
    simp [Bool.and_comm]
  have hlo := filter_mul_le_sum H.slots (fun s => decide (d.HeavyFor i s)) coldeg
    (d.heavyLimit + 1) (by
      intro s _ hs
      have hh : d.HeavyFor i s := of_decide_eq_true hs
      rw [hdeg]
      exact hh)
  have htotal := sum_sum_commute H.slots row (fun s j => indicator (H.contains j s))
  simp only [indicator_sum] at htotal
  have hUniform : (fun c : I => (H.slots.filter (H.contains c)).length) = fun _ => k :=
    funext uniform
  have hConst : (row.map (fun _ => k)).sum = row.length * k := by
    induction row with
    | nil => simp
    | cons hd tl ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [hUniform, hConst] at htotal
  exact Nat.le_trans hlo (Nat.le_of_eq htotal)

end ConflictCleanup


namespace HeavyItems

open ConflictCleanup

private theorem sum_upper {A : Type _} (l : List A) (f : A → Nat)
    (B : Nat) (bound : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := bound x List.mem_cons_self
    have ht := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem sum_lower {A : Type _} (l : List A) (f : A → Nat)
    (B : Nat) (bound : ∀ a ∈ l, B ≤ f a) :
    l.length * B ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := bound x List.mem_cons_self
    have ht := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem pair_moment_le {A : Type _} (rows : List A) (nodup : rows.Nodup)
    (f : A → A → Nat) (B : Nat) (bound : ∀ {a b}, a ≠ b → f a b ≤ B) :
    (rows.map (fun a => (rows.map (f a)).sum)).sum ≤
      (rows.map (fun a => f a a)).sum + rows.length * (rows.length - 1) * B := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨notin, tail⟩ := List.nodup_cons.mp nodup
    have hCross1 := sum_upper xs (f x) B (fun a ha => bound (fun h => notin (h.symm ▸ ha)))
    have hCross2 := sum_upper xs (fun a => f a x) B (fun a ha => bound (fun h => notin (h ▸ ha)))
    have hTail := ih tail
    have hstep : (xs.length+1) * (xs.length+1-1) * B =
        xs.length * (xs.length-1) * B + 2 * (xs.length * B) := by
      cases hl : xs.length with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; grind
    change (f x x + (xs.map (f x)).sum) +
      (xs.map (fun a => f a x + (xs.map (f a)).sum)).sum ≤
      (f x x + (xs.map (fun a => f a a)).sum) + (xs.length+1) * (xs.length+1-1) * B
    rw [plus_sum, hstep]
    omega

private theorem sum_mul {A : Type _} (l : List A) (f : A → Nat) (k : Nat) :
    (l.map (fun a => k * f a)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem indicator_and (a b : Bool) : indicator (a && b) = indicator a * indicator b := by
  cases a <;> cases b <;> decide

private theorem sum_of_casts (l : List Nat) :
    (l.map (fun x : Nat => (x : Int))).sum = (l.sum : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]

private theorem squares_after_cast (l : List Nat) :
    ((l.map (fun x : Nat => (x : Int))).map (fun x => x * x)).sum =
      (((l.map (fun x : Nat => x * x)).sum : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add, Int.natCast_mul]

private theorem square_sum_nat (l : List Nat) :
    l.sum * l.sum ≤ l.length * (l.map (fun x => x*x)).sum := by
  have h := square_sum_le (l.map (fun x : Nat => (x : Int)))
  rw [List.length_map, sum_of_casts, squares_after_cast] at h
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul] using h)

variable {V : Type w} (G : Graph V)

def degreeInto (columns : List V) (x : V) : Nat :=
  (columns.filter (G.adj x)).length

def codegreeInto (columns : List V) (x y : V) : Nat :=
  (columns.filter (fun c => G.adj x c && G.adj y c)).length

def totalIncidences (rows columns : List V) : Nat :=
  (rows.map ((degreeInto G) columns)).sum

/-- The sum of squares of the column degrees is the total incidence
count plus the ordered-pair contribution from distinct rows. -/
theorem columnMoment_le (rows columns : List V) (rowNodup : rows.Nodup)
    (colNodup : columns.Nodup) (B : Nat)
    (codegreeBound : ∀ {x y}, x ≠ y → G.codegree x y ≤ B) :
    (columns.map (fun y => ((degreeInto G) rows y) * ((degreeInto G) rows y))).sum ≤
      (totalIncidences G) rows columns + rows.length * (rows.length-1) * B := by
  let f : V → V → V → Nat := fun y x x' => indicator (G.adj x y && G.adj x' y)
  have hcol (y : V) :
      ((degreeInto G) rows y) * ((degreeInto G) rows y) =
        (rows.map (fun x => (rows.map (f y x)).sum)).sum := by
    have orient : (fun x => G.adj x y) = G.adj y :=
      funext (fun x => G.symm x y)
    have hinner (x : V) : (rows.map (f y x)).sum =
        indicator (G.adj x y) * (degreeInto G) rows y := by
      change (rows.map (fun x' => indicator (G.adj x y && G.adj x' y))).sum = _
      simp only [indicator_and]
      rw [sum_mul, indicator_sum, orient]
      rfl
    rw [show (fun x => (rows.map (f y x)).sum) =
        (fun x => indicator (G.adj x y) * (degreeInto G) rows y) from funext hinner]
    simp only [Nat.mul_comm _ ((degreeInto G) rows y)]
    rw [sum_mul, indicator_sum, orient]
    rfl
  have hreorder := sum_sum_commute columns rows (fun y x => (rows.map (f y x)).sum)
  have hswap (x : V) := sum_sum_commute columns rows (fun y x' => f y x x')
  rw [show (fun x => (columns.map (fun y => (rows.map (f y x)).sum)).sum) =
      (fun x => (rows.map (fun x' => (columns.map (fun y => f y x x')).sum)).sum)
        from funext hswap] at hreorder
  have hpair (x x' : V) :
      (columns.map (fun y => f y x x')).sum = (codegreeInto G) columns x x' :=
    indicator_sum _ _
  have hPairEq : (fun x => (rows.map (fun x' => (columns.map (fun y => f y x x')).sum)).sum) =
      (fun x => (rows.map ((codegreeInto G) columns x)).sum) := by
    funext x
    rw [show (fun x' => (columns.map (fun y => f y x x')).sum) =
      (codegreeInto G) columns x from funext (hpair x)]
  rw [hPairEq] at hreorder
  have hbound {x y : V} (hne : x ≠ y) : (codegreeInto G) columns x y ≤ B := by
    apply Nat.le_trans _ (codegreeBound hne)
    apply (List.filter_sublist.nodup colNodup).length_le_of_subset
    intro c hc
    exact List.mem_filter.mpr ⟨G.mem_vertices c, (List.mem_filter.mp hc).2⟩
  have hMoment := pair_moment_le rows rowNodup ((codegreeInto G) columns) B @hbound
  have hdiag : (fun x => (codegreeInto G) columns x x) = (degreeInto G) columns := by
    funext x
    simp [codegreeInto, degreeInto]
  rw [hdiag] at hMoment
  rw [show (fun y => (degreeInto G) rows y * (degreeInto G) rows y) =
      (fun y => (rows.map (fun x => (rows.map (f y x)).sum)).sum) from funext hcol,
      hreorder]
  exact hMoment

/-- A fixed color can have only a bounded number of vertices with
large incidence into its row of labels. This is the low-codegree
heavy-vertex estimate in the proof of Lemma 13.1. -/
theorem heavy_graph_rows_bound (rows columns : List V) (rowNodup : rows.Nodup)
    (colNodup : columns.Nodup) (threshold B : Nat)
    (codegreeBound : ∀ {x y}, x ≠ y → G.codegree x y ≤ B)
    (allHeavy : ∀ x ∈ rows, threshold < (degreeInto G) columns x)
    (small : 2 * columns.length * B ≤ threshold * threshold) :
    rows.length * threshold ≤ 2 * columns.length := by
  have hEq : (totalIncidences G) rows columns = (columns.map ((degreeInto G) rows)).sum := by
    unfold totalIncidences
    have hSum := sum_sum_commute rows columns (fun x y => indicator (G.adj x y))
    simp only [indicator_sum] at hSum
    have hf : (fun y => (rows.filter (fun x => G.adj x y)).length) = (degreeInto G) rows := by
      funext y
      have hOrient : (fun x => G.adj x y) = G.adj y := funext (fun x => G.symm x y)
      rw [hOrient]
      rfl
    rw [hf] at hSum
    exact hSum
  have hCS := square_sum_nat (columns.map ((degreeInto G) rows))
  rw [List.length_map, ← hEq] at hCS
  have hCS' : (totalIncidences G) rows columns * (totalIncidences G) rows columns ≤
      columns.length * (columns.map (fun y => (degreeInto G) rows y * (degreeInto G) rows y)).sum := by
    rw [List.map_map] at hCS
    exact hCS
  have hMoment := (columnMoment_le G) rows columns rowNodup colNodup B @codegreeBound
  have hInc : (totalIncidences G) rows columns * (totalIncidences G) rows columns ≤
      columns.length * ((totalIncidences G) rows columns + rows.length * (rows.length-1) * B) :=
    Nat.le_trans hCS' (Nat.mul_le_mul_left _ hMoment)
  cases rows with
  | nil => simp
  | cons x xs =>
    have hx := allHeavy x List.mem_cons_self
    have ht := sum_lower xs ((degreeInto G) columns) threshold
      (fun a ha => Nat.le_of_lt (allHeavy a (List.mem_cons_of_mem _ ha)))
    have hLower : (x :: xs).length * threshold < (totalIncidences G) (x :: xs) columns := by
      simp only [List.length_cons, Nat.succ_mul, totalIncidences, List.map_cons, List.sum_cons]
      omega
    have hu := heavy_incidence_bound (x::xs).length columns.length threshold B
      ((totalIncidences G) (x::xs) columns) hLower hInc small
    omega

end HeavyItems


namespace LabelledConflictHost

open ConflictCleanup HeavyItems

variable {V : Type w} {S : Type u} {I : Type v} {C : Type z}
variable {G : Graph V} {H : MultiHypergraph S I} (d : LabelledConflictHost G H C)

private theorem eraseDups_nodup {A : Type _} [BEq A] [LawfulBEq A] (l : List A) :
    l.eraseDups.Nodup := by
  suffices ∀ n, ∀ l : List A, l.length = n → l.eraseDups.Nodup from this l.length l rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hlen
    cases l with
    | nil => simp
    | cons x tail =>
      rw [List.eraseDups_cons, List.nodup_cons]
      constructor
      · rw [List.mem_eraseDups]
        intro hx
        have hf := (List.mem_filter.mp hx).2
        simp at hf
      · apply ih _ _ _ rfl
        exact Nat.lt_of_le_of_lt (List.length_filter_le _ _)
          (by rw [← hlen]; simp)

private theorem sums_mono {A : Type _} (l : List A) (f g : A → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x tail ih =>
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

private def rowLabels (row : List I) : List (V × C) := row.flatMap d.labels

private noncomputable def rowColors (row : List I) : List C :=
  open Classical in (d.rowLabels row).map Prod.snd |>.eraseDups

private noncomputable def rawColorRestrict (row : List I) (color : C) : List (V × C) :=
  open Classical in (d.rowLabels row).filter (fun p => decide (p.2 = color))

private noncomputable def verticesOfColor (row : List I) (color : C) : List V :=
  open Classical in ((d.rawColorRestrict row color).map Prod.fst).eraseDups

private theorem mem_verticesOfColor (row : List I) (label : V × C)
    (h : label ∈ d.rowLabels row) : label.1 ∈ d.verticesOfColor row label.2 := by
  classical
  unfold verticesOfColor
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨label, List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

private theorem color_present (row : List I) (color : C)
    (h : (d.verticesOfColor row color).length ≠ 0) : color ∈ d.rowColors row := by
  classical
  have hex : ∃ v, v ∈ d.verticesOfColor row color := by
    cases hl : d.verticesOfColor row color with
    | nil => simp [hl] at h
    | cons v vs => exact ⟨v, by simp⟩
  obtain ⟨v, hv⟩ := hex
  unfold verticesOfColor at hv
  rw [List.mem_eraseDups] at hv
  obtain ⟨p, hp, _⟩ := List.mem_map.mp hv
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hp
  unfold rowColors
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨p, hm, of_decide_eq_true hc⟩

private theorem total_color_columns_le (row : List I) :
    ((d.rowColors row).map (fun c => (d.verticesOfColor row c).length)).sum ≤
      (d.rowLabels row).length := by
  classical
  let colors := d.rowColors row
  let allLabels := d.rowLabels row
  have colorNodup : colors.Nodup := eraseDups_nodup _
  have hvisit (p : V × C) (hp : p ∈ allLabels) :
      (colors.filter (fun c => decide (p.2 = c))).length = 1 := by
    have hpColor : p.2 ∈ colors := by
      unfold colors rowColors
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hPerm : (colors.filter (fun c => decide (p.2 = c))).Perm [p.2] := by
      apply (List.perm_ext_iff_of_nodup
        (List.filter_sublist.nodup colorNodup) (by simp)).mpr
      intro c
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨hpColor, rfl⟩
    exact hPerm.length_eq
  have hswap := sum_sum_commute colors allLabels (fun c p => indicator (decide (p.2 = c)))
  simp only [indicator_sum] at hswap
  have hsum : (allLabels.map (fun p => (colors.filter (fun c => decide (p.2 = c))).length)).sum =
      allLabels.length := by
    rw [List.map_congr_left (fun a ha => hvisit a ha)]
    induction allLabels with
    | nil => rfl
    | cons p ps ih => simp [ih, Nat.add_comm]
  rw [hsum] at hswap
  have hCount (c : C) :
      (d.verticesOfColor row c).length ≤ (allLabels.filter fun p => decide (p.2 = c)).length := by
    apply Nat.le_trans ((eraseDups_nodup _).length_le_of_subset
      (fun _ ha => List.mem_eraseDups.mp ha))
    simp [rawColorRestrict, allLabels]
  apply Nat.le_trans _ (Nat.le_of_eq hswap)
  exact sums_mono colors _ _ (fun c _ => hCount c)

/-- The number of a given item's conflict neighbors in a specified row. -/
def rowConflictDegree (row : List I) (i : I) : Nat :=
  (row.filter (d.conflict.adjacent i)).length

private theorem some_heavy_label {row : List I} (nodup : row.Nodup)
    {b T : Nat} (labelBound : ∀ i, (d.labels i).length ≤ b)
    {i : I} (heavy : b * T < d.rowConflictDegree row i) :
    ∃ p ∈ d.labels i, T < degreeInto G (d.verticesOfColor row p.2) p.1 := by
  classical
  by_cases hex : ∃ p ∈ d.labels i, T < degreeInto G (d.verticesOfColor row p.2) p.1
  · exact hex
  · let candidate := (d.labels i).flatMap fun p =>
      ((d.verticesOfColor row p.2).filter (G.adj p.1)).map (fun x => (x,p.2))
    have hsub : row.filter (d.conflict.adjacent i) ⊆ candidate.filterMap d.owner := by
      intro j hj
      obtain ⟨hRow, hj⟩ := List.mem_filter.mp hj
      obtain ⟨x,y,c,hx,hy,hxy⟩ := d.conflict_label hj
      apply List.mem_filterMap.mpr
      refine ⟨(y,c), List.mem_flatMap.mpr ⟨(x,c), hx, ?_⟩, d.owner_eq hy⟩
      apply List.mem_map.mpr
      exact ⟨y, List.mem_filter.mpr ⟨d.mem_verticesOfColor row (y,c)
        (List.mem_flatMap.mpr ⟨j, hRow, hy⟩), hxy⟩, rfl⟩
    have hCount : candidate.length ≤ (d.labels i).length * T := by
      rw [show candidate.length =
        ((d.labels i).map (fun p => degreeInto G (d.verticesOfColor row p.2) p.1)).sum by
          simp only [candidate, List.length_flatMap, List.length_map, degreeInto]]
      exact sum_upper _ _ T (fun p hp => Nat.le_of_not_gt (fun h => hex ⟨p,hp,h⟩))
    have hBound : d.rowConflictDegree row i ≤ b * T := by
      apply Nat.le_trans ((List.filter_sublist.nodup nodup).length_le_of_subset hsub)
      apply Nat.le_trans (List.length_filterMap_le _ _)
      exact Nat.le_trans hCount (Nat.mul_le_mul_right _ (labelBound i))
    exact False.elim (Nat.not_lt_of_ge hBound heavy)


/-- The heavy-item estimate for an arbitrary row of items. A slot row
and a row of conflict neighbors are the two instances in Section 13.
The small-codegree hypothesis is stated with natural-number cutoffs. -/
theorem heavy_items_row_bound (row : List I) (nodup : row.Nodup) {b T B : Nat}
    (labelBound : ∀ i, (d.labels i).length ≤ b)
    (codegreeBound : ∀ {x y}, x ≠ y → G.codegree x y ≤ B)
    (small : 2 * (row.length * b) * B ≤ T * T) :
    let heavy := H.items.filter (fun i => decide (b * T < d.rowConflictDegree row i))
    heavy.length * T ≤ 2 * (row.length * b) := by
  classical
  let heavy := H.items.filter (fun i => decide (b * T < d.rowConflictDegree row i))
  let colors := d.rowColors row
  let high := fun c => G.vertices.filter
    (fun x => decide (T < degreeInto G (d.verticesOfColor row c) x))
  let labels := colors.flatMap (fun c => (high c).map (fun x => (x,c)))
  have hRaw : (d.rowLabels row).length ≤ row.length * b := by
    rw [rowLabels, List.length_flatMap]
    exact sum_upper row _ b (fun i _ => labelBound i)
  have hColumns (c : C) : (d.verticesOfColor row c).length ≤ row.length * b := by
    have hn : (d.verticesOfColor row c).Nodup := eraseDups_nodup _
    have hsub : d.verticesOfColor row c ⊆ (d.rawColorRestrict row c).map Prod.fst :=
      fun _ hv => List.mem_eraseDups.mp hv
    apply Nat.le_trans (hn.length_le_of_subset hsub)
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hRaw
  have hHigh (c : C) : (high c).length * T ≤ 2 * (d.verticesOfColor row c).length := by
    have hs := Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 (hColumns c))) small
    apply heavy_graph_rows_bound G (high c) (d.verticesOfColor row c)
      (List.filter_sublist.nodup G.vertices_nodup) (eraseDups_nodup _) T B @codegreeBound _ hs
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hsum : labels.length * T ≤ 2 * (d.rowLabels row).length := by
    have hw := sums_mono colors (fun c => (high c).length * T)
      (fun c => 2 * (d.verticesOfColor row c).length) (fun c _ => hHigh c)
    have hleft : (colors.map (fun c => (high c).length * T)).sum = labels.length * T := by
      rw [show (fun c => (high c).length * T) = fun c => T * (high c).length
         from funext (fun c => Nat.mul_comm _ _), sum_mul]
      have heq : labels.length = (colors.map (fun c => (high c).length)).sum := by
        simp only [labels, List.length_flatMap, List.length_map]
      rw [heq, Nat.mul_comm]
    rw [hleft, sum_mul] at hw
    exact Nat.le_trans hw (Nat.mul_le_mul_left 2 (d.total_color_columns_le row))
  have hsub : heavy ⊆ labels.filterMap d.owner := by
    intro i hi
    have hgt := of_decide_eq_true (List.mem_filter.mp hi).2
    obtain ⟨p, hp, hhigh⟩ := d.some_heavy_label nodup labelBound hgt
    have hlen : (d.verticesOfColor row p.2).length ≠ 0 := by
      intro h
      have hd := List.length_filter_le (G.adj p.1) (d.verticesOfColor row p.2)
      change (degreeInto G (d.verticesOfColor row p.2) p.1) ≤ _ at hd
      omega
    refine List.mem_filterMap.mpr ⟨p, List.mem_flatMap.mpr ⟨p.2, d.color_present row p.2 hlen, ?_⟩,
      d.owner_eq hp⟩
    exact List.mem_map.mpr ⟨p.1, List.mem_filter.mpr ⟨G.mem_vertices p.1, decide_eq_true hhigh⟩, rfl⟩
  have hcount : heavy.length ≤ labels.length :=
    Nat.le_trans ((List.filter_sublist.nodup H.items_nodup).length_le_of_subset hsub)
      (List.length_filterMap_le _ _)
  exact Nat.le_trans (Nat.mul_le_mul_right T hcount)
    (Nat.le_trans hsum (Nat.mul_le_mul_left 2 hRaw))

end LabelledConflictHost

end WeakTotalColoring

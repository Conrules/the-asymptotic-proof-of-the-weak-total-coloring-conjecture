import WeakTotalColoring.RainbowCut

namespace WeakTotalColoring.Rainbow

universe u v w

abbrev sideCount {A : Type u} (xs : List A) (bit : A → Bool) (side : Bool) : Nat :=
  xs.countP (fun x => decide (bit x = side))

abbrev changedCount {A : Type u} (xs : List A) (a b : A → Bool) : Nat :=
  xs.countP (fun x => decide (a x ≠ b x))

theorem sideCount_add_other {A : Type u} (xs : List A) (bit : A → Bool) (side : Bool) :
    sideCount xs bit side + sideCount xs bit (!side) = xs.length := by
  have complement : (fun x => decide (bit x = !side)) =
      (fun x => decide (¬ decide (bit x = side) = true)) := by
    funext x
    cases side <;> cases bit x <;> rfl
  unfold sideCount
  rw [complement]
  exact (List.length_eq_countP_add_countP (fun x => decide (bit x = side))).symm

private theorem countP_mem_eq_length {A : Type u} [DecidableEq A] {xs ys : List A}
    (xsNd : xs.Nodup) (ysNd : ys.Nodup) (subset : ys ⊆ xs) :
    xs.countP (fun x => decide (x ∈ ys)) = ys.length := by
  rw [List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (xsNd.filter _)
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · apply List.Nodup.length_le_of_subset ysNd
    intro x hx
    exact List.mem_filter.mpr ⟨subset hx, decide_eq_true hx⟩

private theorem countP_join {A : Type u} (xs : List A) (p q : A → Bool)
    (exclusive : ∀ x ∈ xs, p x = true → q x = false) :
    xs.countP (fun x => p x || q x) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => exclusive y (List.mem_cons_of_mem _ hy))
    have head := exclusive x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, tail] at * <;> omega

private theorem exists_increasing_sideCount {A : Type u} (xs : List A) (nd : xs.Nodup) (bit : A → Bool)
    (side : Bool) (amount : Nat) (enough : sideCount xs bit side + amount ≤ xs.length) :
    ∃ out : A → Bool, sideCount xs out side = sideCount xs bit side + amount ∧
      changedCount xs bit out = amount := by
  classical
  let others := xs.filter (fun x => decide (bit x = !side))
  have enoughOthers : amount ≤ others.length := by
    have h := sideCount_add_other xs bit side
    change amount ≤ (xs.filter (fun x => decide (bit x = !side))).length
    rw [← List.countP_eq_length_filter]
    change amount ≤ sideCount xs bit (!side)
    omega
  let changes := others.take amount
  have changesLength : changes.length = amount := List.length_take_of_le enoughOthers
  have belongs (x : A) (hx : x ∈ changes) : x ∈ xs ∧ bit x = !side := by
    obtain ⟨inXs, opposite⟩ := List.mem_filter.mp (List.take_subset amount others hx)
    exact ⟨inXs, of_decide_eq_true opposite⟩
  have changesNd : changes.Nodup := (nd.filter _).sublist (List.take_sublist _ _)
  let out (x : A) := if x ∈ changes then side else bit x
  have equalChanged : changedCount xs bit out = xs.countP (fun x => decide (x ∈ changes)) := by
    apply congrArg (fun p => xs.countP p)
    funext x
    by_cases inside : x ∈ changes
    · have different : bit x ≠ side := by rw [(belongs x inside).2]; cases side <;> decide
      simp [out, inside, different]
    · simp [out, inside]
  have counts := countP_mem_eq_length nd changesNd (fun _ hx => (belongs _ hx).1)
  have eqJoined : sideCount xs out side = xs.countP (fun x => decide (bit x = side) || decide (x ∈ changes)) := by
    apply congrArg (fun p => xs.countP p)
    funext x
    by_cases inside : x ∈ changes <;> simp [out, inside]
  have exclusive : ∀ x ∈ xs, decide (bit x = side) = true → decide (x ∈ changes) = false := by
    intro x _ bySide
    apply decide_eq_false
    intro inside
    have bad := (of_decide_eq_true bySide).symm.trans (belongs x inside).2
    cases side <;> contradiction
  exact ⟨out, by rw [eqJoined, countP_join xs _ _ exclusive, counts, changesLength],
    equalChanged.trans (counts.trans changesLength)⟩

/-- Balance by changing exactly the difference between the two true
part sizes. No row or head bit is changed. -/
theorem exists_balanced_color_bits {Row : Type u} {Color : Type v}
    (shape : Shape Row Color) (balanced : shape.rows.length = shape.colors.length)
    (rowBit : Row → Bool) (before : Color → Bool) :
    ∃ after : Color → Bool,
      (∀ b, (shape.onSide rowBit after b).rows.length = (shape.onSide rowBit after b).colors.length) ∧
      changedCount shape.colors before after =
        (sideCount shape.rows rowBit true - sideCount shape.colors before true) +
        (sideCount shape.colors before true - sideCount shape.rows rowBit true) := by
  let R := sideCount shape.rows rowBit true
  let C := sideCount shape.colors before true
  have R_sum := sideCount_add_other shape.rows rowBit true
  have C_sum := sideCount_add_other shape.colors before true
  by_cases enough : C ≤ R
  · obtain ⟨after, increased, exactCount⟩ := exists_increasing_sideCount shape.colors shape.colors_nodup before
      true (R - C) (by change C + (R - C) ≤ shape.colors.length; omega)
    have both (b : Bool) : sideCount shape.rows rowBit b = sideCount shape.colors after b := by
      have sum := sideCount_add_other shape.colors after true
      change sideCount shape.colors after true = C + (R - C) at increased
      cases b <;> simp only [Bool.not_true] at * <;> omega
    refine ⟨after, fun b => ?_, ?_⟩
    · rw [Shape.onSide_rows_length, Shape.onSide_colors_length]
      exact both b
    · change changedCount shape.colors before after = (R - C) + (C - R)
      omega
  · obtain ⟨after, increased, exactCount⟩ := exists_increasing_sideCount shape.colors shape.colors_nodup before
      false (C - R) (by simp only [Bool.not_true] at C_sum R_sum; omega)
    have both (b : Bool) : sideCount shape.rows rowBit b = sideCount shape.colors after b := by
      have sum := sideCount_add_other shape.colors after true
      cases b <;> simp only [Bool.not_true] at * <;> omega
    refine ⟨after, fun b => ?_, ?_⟩
    · rw [Shape.onSide_rows_length, Shape.onSide_colors_length]
      exact both b
    · change changedCount shape.colors before after = (R - C) + (C - R)
      omega

theorem countP_le_of_changes {A : Type u} (xs : List A) (left right changed : A → Bool)
    (same : ∀ x, changed x = false → left x = right x) :
    xs.countP left ≤ xs.countP right + xs.countP changed := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hc : changed x
    · have agree := same x hc
      cases h : right x <;> simp [hc, agree, h] <;> omega
    · cases h : left x <;> cases k : right x <;> simp [hc, h, k] <;> omega

/-- A row statistic filtered by a palette side changes by at most
one for each changed color bit. -/
theorem side_count_change {A : Type u} (xs : List A) (before after : A → Bool) (side : Bool)
    (eligible : A → Bool) :
    let earlier := xs.countP (fun x => decide (before x = side) && eligible x)
    let later := xs.countP (fun x => decide (after x = side) && eligible x)
    earlier ≤ later + changedCount xs before after ∧ later ≤ earlier + changedCount xs before after := by
  constructor <;> apply countP_le_of_changes
  · intro x h
    have equal : before x = after x := by
      cases a : before x <;> cases b : after x <;> simp_all
    rw [equal]
  · intro x h
    have equal : before x = after x := by
      cases a : before x <;> cases b : after x <;> simp_all
    rw [equal]

end WeakTotalColoring.Rainbow

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import WeakTotalColoringMathlib.RainbowCutMoments

namespace WeakTotalColoring.Rainbow.CutSampling

open scoped BigOperators

universe u v w a
variable {n : Nat}

/-- Each role names one coordinate in a term, with distinct terms
reading distinct coordinates in that role. -/
structure ReadRole (A : Type u) (n : Nat) where
  coordinate : A → Option (Fin n)
  injective : ∀ {x y i}, coordinate x = some i → coordinate y = some i → x = y

namespace ReadRole

variable {A : Type u}

def empty : ReadRole A n :=
  ⟨fun _ => none, fun h _ => by contradiction⟩

def ofInjective (f : A → Fin n) (inj : Function.Injective f) : ReadRole A n :=
  ⟨fun x => some (f x), fun h k => inj ((Option.some.inj h).trans (Option.some.inj k).symm)⟩

def used (R : ReadRole A n) (js : Fin n → Bool) (x : A) : Bool :=
  (R.coordinate x).any js

def count (R : ReadRole A n) (xs : List A) (js : Fin n → Bool) : Nat :=
  xs.countP (R.used js)

private theorem used_iff (R : ReadRole A n) (js : Fin n → Bool) (x : A) :
    R.used js x = true ↔ ∃ i, R.coordinate x = some i ∧ js i = true := by
  cases h : R.coordinate x <;> simp [used, h]

theorem count_le_selected (R : ReadRole A n) {xs : List A} (nd : xs.Nodup) (js : Fin n → Bool) :
    R.count xs js ≤ (Finset.univ.filter (fun i => js i = true)).card := by
  classical
  let selected := Finset.univ.filter (fun i : Fin n => js i = true)
  let used := xs.filter (R.used js)
  have chooseCoordinate (x : A) (hx : x ∈ used) :
      ∃ i, R.coordinate x = some i ∧ js i = true :=
    (R.used_iff js x).mp (List.mem_filter.mp hx).2
  let target := selected.image some
  have move : Set.MapsTo R.coordinate (used.toFinset : Set A) (target : Set (Option (Fin n))) := by
    intro x hx
    obtain ⟨i, hi, hsel⟩ := chooseCoordinate x (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsel⟩, hi.symm⟩
  have inj : Set.InjOn R.coordinate (used.toFinset : Set A) := by
    intro x hx y hy eq
    obtain ⟨i, hi, _⟩ := chooseCoordinate x (List.mem_toFinset.mp hx)
    exact R.injective hi (eq.symm.trans hi)
  rw [count, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
  exact (Finset.card_le_card_of_injOn R.coordinate move inj).trans Finset.card_image_le

theorem sum_count_at_most_length (R : ReadRole A n) (xs : List A) :
    (∑ i, R.count xs (fun j => decide (j = i))) ≤ xs.length := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have split (i : Fin n) : R.count (x :: xs) (fun j => decide (j = i)) =
        R.count xs (fun j => decide (j = i)) +
        if R.used (fun j => decide (j = i)) x then 1 else 0 := by
      simp [count, List.countP_cons]
    simp only [split, Finset.sum_add_distrib, List.length_cons]
    have extra : (∑ i : Fin n, if R.used (fun j => decide (j = i)) x then 1 else 0) ≤ 1 := by
      cases h : R.coordinate x with
      | none => simp [used, h]
      | some j => simp [used, h, eq_comm]
    omega

end ReadRole

/-- A finite test with at most three reads per term. Injectivity in
each role gives a uniform three-term change bound for a single bit. -/
structure CountTest (A : Type u) (n : Nat) where
  terms : List A
  nodup : terms.Nodup
  hit : A → (Fin n → Bool) → Bool
  first : ReadRole A n
  second : ReadRole A n
  third : ReadRole A n
  term_eq : ∀ x bits bits',
    (∀ i, first.coordinate x = some i → bits i = bits' i) →
    (∀ i, second.coordinate x = some i → bits i = bits' i) →
    (∀ i, third.coordinate x = some i → bits i = bits' i) →
    hit x bits = hit x bits'

namespace CountTest

variable {A : Type u} (T : CountTest A n)

def evaluate (T : CountTest A n) (bits : Fin n → Bool) : Nat :=
  T.terms.countP (fun x => T.hit x bits)

def touches (T : CountTest A n) (select : Fin n → Bool) (x : A) : Bool :=
  T.first.used select x || (T.second.used select x || T.third.used select x)

def reads (T : CountTest A n) (select : Fin n → Bool) : Nat :=
  T.first.count T.terms select + T.second.count T.terms select + T.third.count T.terms select

def oscillation (T : CountTest A n) (i : Fin n) : Nat :=
  T.reads (fun j => decide (j = i))

theorem reads_le_selected (select : Fin n → Bool) :
    T.reads select ≤ 3 * (Finset.univ.filter (fun i => select i = true)).card := by
  unfold reads
  have a := T.first.count_le_selected T.nodup select
  have b := T.second.count_le_selected T.nodup select
  have c := T.third.count_le_selected T.nodup select
  omega

private theorem countP_or_le {A : Type u} (xs : List A) (p q : A → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

theorem count_touches_le_reads (select : Fin n → Bool) :
    T.terms.countP (T.touches select) ≤ T.reads select := by
  have a := countP_or_le T.terms (T.first.used select)
    (fun x => T.second.used select x || T.third.used select x)
  have b := countP_or_le T.terms (T.second.used select) (T.third.used select)
  unfold touches reads ReadRole.count
  omega

theorem change_le_reads (select : Fin n → Bool) (x y : Fin n → Bool)
    (agrees : ∀ i, select i = false → x i = y i) :
    T.evaluate x ≤ T.evaluate y + T.reads select := by
  have hterm (site : A) (untouched : T.touches select site = false) : T.hit site x = T.hit site y := by
    apply T.term_eq
    · intro i hi
      apply agrees i
      unfold touches ReadRole.used at untouched
      simpa [hi] using (Bool.or_eq_false_iff.mp untouched).1
    · intro i hi
      apply agrees i
      unfold touches ReadRole.used at untouched
      simpa [hi] using (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp untouched).2).1
    · intro i hi
      apply agrees i
      unfold touches ReadRole.used at untouched
      simpa [hi] using (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp untouched).2).2
  have count (ys : List A) :
      ys.countP (fun site => T.hit site x) ≤ ys.countP (fun site => T.hit site y) +
        ys.countP (T.touches select) := by
    induction ys with
    | nil => simp
    | cons site ys ih =>
      cases hs : T.touches select site
      · rw [List.countP_cons, List.countP_cons, List.countP_cons, hs, hterm site hs]
        cases T.hit site y <;> simp <;> omega
      · cases hx : T.hit site x <;> cases hy : T.hit site y <;> simp [hs, hx, hy] <;> omega
  exact (count T.terms).trans (Nat.add_le_add_left (T.count_touches_le_reads select) _)

theorem change_le_oscillation (i : Fin n) (x y : Fin n → Bool)
    (agrees : ∀ j ≠ i, x j = y j) :
    T.evaluate x ≤ T.evaluate y + T.oscillation i :=
  T.change_le_reads _ _ _ (fun j hj => agrees j (of_decide_eq_false hj))

theorem oscillation_le_three (i : Fin n) : T.oscillation i ≤ 3 := by
  have selected : (Finset.univ.filter (fun j : Fin n => decide (j = i) = true)) = {i} := by
    ext j
    simp
  have le := T.reads_le_selected (fun j => decide (j = i))
  rw [selected] at le
  simpa [oscillation] using le

theorem sum_oscillation_le_length : ∑ i, T.oscillation i ≤ 3 * T.terms.length := by
  have a := T.first.sum_count_at_most_length T.terms
  have b := T.second.sum_count_at_most_length T.terms
  have c := T.third.sum_count_at_most_length T.terms
  simp only [oscillation, reads, Finset.sum_add_distrib]
  omega

end CountTest

section MatrixTests

variable {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (layout : Layout V Color n)

def colorRead : ReadRole Color n :=
  ReadRole.ofInjective layout.color layout.color_injective

def rowRead : ReadRole Row n :=
  ReadRole.ofInjective (fun r => layout.vertex (P.vertex r)) (layout.vertex_injective.comp P.vertex_injective)

private theorem headFromMap (cell : Option V) {i : Fin n} (h : cell.map layout.vertex = some i) :
    ∃ x, cell = some x ∧ layout.vertex x = i := by
  cases cell <;> simp_all

def headAcrossRow (r : Row) : ReadRole Color n where
  coordinate c := (M r c).map layout.vertex
  injective := by
    intro c d i hc hd
    obtain ⟨h, ha, heq⟩ := headFromMap layout (M r c) hc
    obtain ⟨k, ka, keq⟩ := headFromMap layout (M r d) hd
    obtain rfl := layout.vertex_injective (heq.trans keq.symm)
    exact P.proper.1 r c d h ha ka

def headAcrossColumn (c : Color) : ReadRole Row n where
  coordinate r := (M r c).map layout.vertex
  injective := by
    intro r s i hr hs
    obtain ⟨h, ha, heq⟩ := headFromMap layout (M r c) hr
    obtain ⟨k, ka, keq⟩ := headFromMap layout (M s c) hs
    obtain rfl := layout.vertex_injective (heq.trans keq.symm)
    exact P.proper.2 r s c h ha ka

private theorem sameAcross (r : Row) (c : Color) (side : Bool) (bits bits' : Fin n → Bool)
    (agree : ∀ i, (M r c).map layout.vertex = some i → bits i = bits' i) :
    M.pointsAcross (fun h => bits (layout.vertex h)) side r c =
      M.pointsAcross (fun h => bits' (layout.vertex h)) side r c := by
  unfold Matrix.pointsAcross
  cases h : M r c with
  | none => rfl
  | some x =>
    simp only [Option.any_some]
    exact congrArg (fun b => decide (b ≠ side)) (agree (layout.vertex x) (by simp [h]))

def rowSizeTest (shape : Shape Row Color) (side : Bool) : CountTest Row n where
  terms := shape.rows
  nodup := shape.rows_nodup
  hit r bits := decide (bits (layout.vertex (P.vertex r)) = side)
  first := rowRead P layout
  second := ReadRole.empty
  third := ReadRole.empty
  term_eq _ _ _ h _ _ := congrArg (fun bit => decide (bit = side)) (h _ rfl)

def colorSizeTest (shape : Shape Row Color) (side : Bool) : CountTest Color n where
  terms := shape.colors
  nodup := shape.colors_nodup
  hit c bits := decide (bits (layout.color c) = side)
  first := colorRead layout
  second := ReadRole.empty
  third := ReadRole.empty
  term_eq _ _ _ h _ _ := congrArg (fun bit => decide (bit = side)) (h _ rfl)

def rowTest (shape : Shape Row Color) (r : Row) (side : Bool) : CountTest Color n where
  terms := shape.colors
  nodup := shape.colors_nodup
  hit c := rowHit M layout r c side
  first := colorRead layout
  second := headAcrossRow P layout r
  third := ReadRole.empty
  term_eq c x y hc hh _ := by
    unfold rowHit
    rw [hc _ rfl, sameAcross layout r c side x y hh]

def columnTest (shape : Shape Row Color) (c : Color) (side : Bool) : CountTest Row n where
  terms := shape.rows
  nodup := shape.rows_nodup
  hit r := columnHit P layout r c side
  first := rowRead P layout
  second := headAcrossColumn P layout c
  third := ReadRole.empty
  term_eq r x y hr hh _ := by
    unfold columnHit
    rw [hr _ rfl, sameAcross layout r c side x y hh]

def rowPairTest (shape : Shape Row Color) (r s : Row) (side : Bool) : CountTest Color n where
  terms := shape.colors
  nodup := shape.colors_nodup
  hit c := rowPairHit M layout r s c side
  first := colorRead layout
  second := headAcrossRow P layout r
  third := headAcrossRow P layout s
  term_eq c x y hc hr hs := by
    unfold rowPairHit
    rw [hc _ rfl, sameAcross layout r c side x y hr, sameAcross layout s c side x y hs]

def columnPairTest (shape : Shape Row Color) (c d : Color) (side : Bool) : CountTest Row n where
  terms := shape.rows
  nodup := shape.rows_nodup
  hit r := columnPairHit P layout r c d side
  first := rowRead P layout
  second := headAcrossColumn P layout c
  third := headAcrossColumn P layout d
  term_eq r x y hr hc hd := by
    unfold columnPairHit
    rw [hr _ rfl, sameAcross layout r c side x y hc, sameAcross layout r d side x y hd]

end MatrixTests

end WeakTotalColoring.Rainbow.CutSampling

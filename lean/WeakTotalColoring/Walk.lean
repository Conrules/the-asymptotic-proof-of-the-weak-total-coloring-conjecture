import WeakTotalColoring.Basic

namespace WeakTotalColoring

universe u

/-- A walk with specified endpoints and length in a relation `R`. -/
inductive Walk {V : Type u} (R : V → V → Prop) : V → V → Nat → Type u
  | nil (x : V) : Walk R x x 0
  | cons {x y z : V} {n : Nat} : R x y → Walk R y z n → Walk R x z (n + 1)

namespace Walk

variable {V : Type u} {R : V → V → Prop} {x y z : V} {m n : Nat}

/-- The list of vertices of a walk, with the final vertex omitted. -/
def vertices : {a b : V} → {k : Nat} → Walk R a b k → List V
  | _, _, _, .nil _ => []
  | a, _, _, .cons _ w => a :: vertices w

def append : {a b c : V} → {i j : Nat} → Walk R a b i → Walk R b c j → Walk R a c (j + i)
  | _, _, _, _, _, .nil _, w => w
  | _, _, _, _, _, .cons h p, w => .cons h (append p w)

def single (h : R x y) : Walk R x y 1 := .cons h (.nil y)

def reverse (symm : ∀ a b, R a b → R b a) : {a b : V} → {k : Nat} → Walk R a b k → Walk R b a k
  | _, _, _, .nil x => .nil x
  | _, _, _, .cons h w => by
    simpa only [Nat.add_comm 1] using (reverse symm w).append (single (symm _ _ h))

def IsCycle (w : Walk R x x n) : Prop := 3 ≤ n ∧ w.vertices.Nodup

private theorem splitAtVertex (w : Walk R x y n) (hz : z ∈ w.vertices) :
    ∃ i j, i + j = n ∧ 0 < j ∧ Nonempty (Walk R x z i) ∧ Nonempty (Walk R z y j) := by
  induction w with
  | nil x => simp [vertices] at hz
  | @cons x a y n h tail ih =>
    rcases List.mem_cons.mp hz with hzx | hz
    · subst z
      exact ⟨0, n + 1, by simp, by omega, ⟨.nil _⟩, ⟨.cons h tail⟩⟩
    · obtain ⟨i, j, hlen, hj, ⟨left⟩, right⟩ := ih hz
      exact ⟨i + 1, j, by omega, hj, ⟨.cons h left⟩, right⟩

private theorem splitRepeated (w : Walk R x y n) (repeatVertex : ¬ w.vertices.Nodup) :
    ∃ (a : V) (i j : Nat), i + j = n ∧ 0 < i ∧ 0 < j ∧
      Nonempty (Walk R a a i) ∧ Nonempty (Walk R x y j) := by
  classical
  induction w with
  | nil x => simp [vertices] at repeatVertex
  | @cons x a y n h tail ih =>
    by_cases hmem : x ∈ tail.vertices
    · obtain ⟨i, j, hlen, hj, ⟨left⟩, right⟩ := splitAtVertex tail hmem
      exact ⟨x, i + 1, j, by omega, by omega, hj, ⟨.cons h left⟩, right⟩
    · have hn : ¬ tail.vertices.Nodup := by
        intro hn
        exact repeatVertex (List.nodup_cons.mpr ⟨hmem, hn⟩)
      obtain ⟨b, i, j, hlen, hi, hj, closed, ⟨right⟩⟩ := ih hn
      exact ⟨b, i, j + 1, by omega, hi, by omega, closed, ⟨.cons h right⟩⟩

private theorem noOneLoop (irr : ∀ a, ¬ R a a) (w : Walk R x x 1) : False := by
  cases w with
  | cons h tail =>
    cases tail
    exact irr _ h

theorem no_odd_closed_walk_of_no_odd_cycle (irr : ∀ a, ¬ R a a)
    (noOddCycle : ∀ (a : V) (k : Nat) (w : Walk R a a k), w.IsCycle → k % 2 = 0) :
    ∀ (k : Nat) (a : V), Walk R a a k → k % 2 = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a w
    by_cases hOdd : k % 2 = 0
    · exact hOdd
    exfalso
    by_cases hLen : 3 ≤ k
    · by_cases hDistinct : w.vertices.Nodup
      · exact hOdd (noOddCycle a k w ⟨hLen, hDistinct⟩)
      · obtain ⟨b, i, j, hlen, hi, hj, ⟨p⟩, ⟨q⟩⟩ := splitRepeated w hDistinct
        have ep := ih i (by omega) b p
        have eq := ih j (by omega) a q
        omega
    · have hk : k = 1 := by omega
      subst k
      exact noOneLoop irr w

def Reachable (R : V → V → Prop) (x y : V) : Prop := ∃ k, Nonempty (Walk R x y k)

private noncomputable def root? (R : V → V → Prop) (vs : List V) (x : V) : Option V := by
  classical
  exact vs.find? (fun r => decide (Reachable R r x))

private theorem root_exists (vs : List V) (complete : ∀ a, a ∈ vs) (x : V) :
    ∃ r, root? R vs x = some r ∧ Reachable R r x := by
  classical
  cases found : root? R vs x with
  | none =>
    unfold root? at found
    have excluded := List.find?_eq_none.mp found x (complete x)
    exact False.elim (excluded (decide_eq_true ⟨0, ⟨.nil x⟩⟩))
  | some r =>
    unfold root? at found
    have hit : decide (Reachable R r x) = true :=
      List.find?_some (p := fun (a : V) => decide (Reachable R a x)) found
    exact ⟨r, rfl, of_decide_eq_true hit⟩

private theorem root_eq (vs : List V) (symm : ∀ a b, R a b → R b a) (h : R x y) :
    root? R vs x = root? R vs y := by
  classical
  have reaches : (fun r => Reachable R r x) = (fun r => Reachable R r y) := by
    funext r
    apply propext
    constructor
    · rintro ⟨k, ⟨w⟩⟩
      exact ⟨1 + k, ⟨w.append (single h)⟩⟩
    · rintro ⟨k, ⟨w⟩⟩
      exact ⟨1 + k, ⟨w.append (single (symm _ _ h))⟩⟩
  unfold root?
  exact congrArg (fun p : V → Prop => vs.find? (fun r => decide (p r))) reaches

private def EvenFromRoot (R : V → V → Prop) (vs : List V) (x : V) : Prop :=
  ∃ r, root? R vs x = some r ∧ ∃ k, k % 2 = 0 ∧ Nonempty (Walk R r x k)

/-- The no-odd-cycle hypothesis gives a vertex two-coloring. -/
theorem exists_bit_coloring_of_no_odd_cycle (R : V → V → Prop) (vs : List V)
    (complete : ∀ a, a ∈ vs) (symm : ∀ a b, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (noOddCycle : ∀ (a : V) (k : Nat) (w : Walk R a a k), w.IsCycle → k % 2 = 0) :
    ∃ bit : V → Bool, ∀ x y, R x y → bit x ≠ bit y := by
  classical
  refine ⟨fun x => decide (EvenFromRoot R vs x), ?_⟩
  intro x y h
  have sameRoot := root_eq vs symm h
  by_cases evenX : EvenFromRoot R vs x
  · have notEvenY : ¬ EvenFromRoot R vs y := by
      rintro ⟨ry, rootY, j, hj, ⟨wy⟩⟩
      obtain ⟨rx, rootX, i, hi, ⟨wx⟩⟩ := evenX
      have eq : rx = ry := Option.some.inj (rootX.symm.trans (sameRoot.trans rootY))
      subst ry
      have closed := (wx.append (single h)).append (wy.reverse symm)
      have heven := no_odd_closed_walk_of_no_odd_cycle irr noOddCycle _ rx closed
      omega
    simp [evenX, notEvenY]
  · obtain ⟨r, found, i, ⟨w⟩⟩ := root_exists (R := R) vs complete x
    have oddI : i % 2 ≠ 0 := fun hi => evenX ⟨r, found, i, hi, ⟨w⟩⟩
    have evenY : EvenFromRoot R vs y :=
      ⟨r, sameRoot.symm.trans found, 1 + i, by omega, ⟨w.append (single h)⟩⟩
    simp [evenX, evenY]

end Walk
end WeakTotalColoring

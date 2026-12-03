import WeakTotalColoring.BinaryCoordinateMixing
import WeakTotalColoring.RainbowCut

namespace WeakTotalColoring.Rainbow.CutSampling

open FiniteProbability BinaryCoordinateMixing

universe u v w a
variable {n : Nat}

abbrev Requirement (n : Nat) := Fin n × Bool

def require (wanted : List (Requirement n)) (bits : Fin n → Bool) : Bool :=
  wanted.all fun p => decide (bits p.1 = p.2)

def bitTrial (prescribed : Option Bool) : FiniteProbability Bool :=
  match prescribed with
  | none => RandomCut.fairBit
  | some b => FiniteProbability.point b

def law (prescribed : Fin n → Option Bool) : FiniteProbability (Fin n → Bool) :=
  independentTrials (fun i => bitTrial (prescribed i))

private def requirementMass (draw : Fin n → FiniteProbability Bool) : List (Requirement n) → Rat
  | [] => 1
  | (i, b) :: rest => (draw i).mass (fun x => decide (x = b)) * requirementMass draw rest

private theorem require_depends (wanted : List (Requirement n)) :
    DependsOn (require wanted) (fun i => ∃ p ∈ wanted, p.1 = i) := by
  intro a b agree
  apply Bool.eq_iff_iff.mpr
  simp only [require, List.all_eq_true, decide_eq_true_eq]
  have equal (p : Requirement n) (hp : p ∈ wanted) : a p.1 = b p.1 := agree p.1 ⟨p, hp, rfl⟩
  exact ⟨fun ha p hp => (equal p hp).symm.trans (ha p hp), fun hb p hp => (equal p hp).trans (hb p hp)⟩

private theorem mass_require_distinct (draw : Fin n → FiniteProbability Bool) (wanted : List (Requirement n))
    (distinct : (wanted.map Prod.fst).Nodup) : (independentTrials draw).mass (require wanted) =
      requirementMass draw wanted := by
  induction wanted with
  | nil =>
    change (independentTrials draw).mass (fun _ => true) = 1
    exact mass_const _ true
  | cons next rest ih =>
    obtain ⟨i, v⟩ := next
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.mp distinct
    change (independentTrials draw).mass (fun bits => decide (bits i = v) && require rest bits) = _
    rw [mass_and_of_disjoint_coordinates draw _ _ (· = i) (fun k => ∃ p ∈ rest, p.1 = k)]
    · rw [mass_coordinate (domain := fun _ => Bool) draw i (fun x => decide (x = v)), ih nodup]
      rfl
    · intro a b agree
      exact congrArg (fun b : Bool => decide (b = v)) (agree i rfl)
    · exact require_depends rest
    · intro k hk ⟨p, present, equal⟩
      exact notIn (List.mem_map.mpr ⟨p, present, equal.trans hk⟩)

/-- Unprescribed, distinct required bits realize one exact pattern
with probability `2^(-number of requirements)`. -/
theorem mass_require_free (prescribed : Fin n → Option Bool) (wanted : List (Requirement n))
    (distinct : (wanted.map Prod.fst).Nodup) (free : ∀ p ∈ wanted, prescribed p.1 = none) :
    (law prescribed).mass (require wanted) = remainingWeight wanted.length := by
  unfold law
  rw [mass_require_distinct _ _ distinct]
  induction wanted with
  | nil => exact remainingWeight_zero.symm
  | cons next rest ih =>
    obtain ⟨i, v⟩ := next
    obtain ⟨_, nd⟩ := List.nodup_cons.mp distinct
    have here : prescribed i = none := free (i, v) List.mem_cons_self
    have later := ih nd (fun p hp => free p (List.mem_cons_of_mem _ hp))
    change (bitTrial (prescribed i)).mass (fun x => decide (x = v)) *
      requirementMass (fun j => bitTrial (prescribed j)) rest = remainingWeight (rest.length + 1)
    rw [here, show bitTrial none = RandomCut.fairBit from rfl, fairBit_eq_mass, later, remainingWeight_succ]
    simp [Rat.div_def, Rat.mul_comm]

/-- Vertex bits and palette-column bits are different coordinates. -/
structure Layout (V : Type u) (Color : Type v) (n : Nat) where
  index : V ⊕ Color → Fin n
  injective : Function.Injective index

namespace Layout

variable {V : Type u} {Color : Type v} (layout : Layout V Color n)

abbrev vertex (v : V) := layout.index (.inl v)
abbrev color (c : Color) := layout.index (.inr c)

theorem vertex_injective : Function.Injective layout.vertex :=
  fun _ _ h => Sum.inl.inj (layout.injective h)

theorem color_injective : Function.Injective layout.color :=
  fun _ _ h => Sum.inr.inj (layout.injective h)

theorem vertex_ne_color (v : V) (c : Color) : layout.vertex v ≠ layout.color c := by
  intro eq
  have bad := layout.injective eq
  cases bad

end Layout

variable {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (layout : Layout V Color n) (prescribed : Fin n → Option Bool)

/-- The conditional row degree tests the column bit and the head bit. -/
def rowHit (M : Matrix Row Color V) (layout : Layout V Color n) (r : Row) (c : Color)
    (side : Bool) (bits : Fin n → Bool) : Bool :=
  decide (bits (layout.color c) = side) && M.pointsAcross (fun h => bits (layout.vertex h)) side r c

/-- The column test is independent of the column's own bit, so it
remains valid when that bit is changed to balance the cut. -/
def columnHit (r : Row) (c : Color) (side : Bool) (bits : Fin n → Bool) : Bool :=
  decide (bits (layout.vertex (P.vertex r)) = side) && M.pointsAcross (fun h => bits (layout.vertex h)) side r c

def rowPairHit (M : Matrix Row Color V) (layout : Layout V Color n) (r s : Row) (c : Color)
    (side : Bool) (bits : Fin n → Bool) : Bool :=
  decide (bits (layout.color c) = side) && (M.pointsAcross (fun h => bits (layout.vertex h)) side r c &&
    M.pointsAcross (fun h => bits (layout.vertex h)) side s c)

def columnPairHit (r : Row) (c d : Color) (side : Bool) (bits : Fin n → Bool) : Bool :=
  decide (bits (layout.vertex (P.vertex r)) = side) && (M.pointsAcross (fun h => bits (layout.vertex h)) side r c &&
    M.pointsAcross (fun h => bits (layout.vertex h)) side r d)

private theorem bool_ne_iff_neg_eq (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

theorem rowHit_mass_of_free {r : Row} {c : Color} {h : V} (cell : M.Cell r c h) (side : Bool)
    (freeColor : prescribed (layout.color c) = none) (freeHead : prescribed (layout.vertex h) = none) :
    (law prescribed).mass (rowHit M layout r c side) = remainingWeight 2 := by
  let demands := [(layout.color c, side), (layout.vertex h, !side)]
  have eq : rowHit M layout r c side = require demands := by
    funext bits
    unfold rowHit Matrix.pointsAcross
    rw [show M r c = some h from cell]
    simp [require, demands, bool_ne_iff_neg_eq]
  rw [eq]
  exact mass_require_free prescribed demands (by simp [demands, Ne.symm (layout.vertex_ne_color h c)])
    (by intro x hx; simp [demands] at hx; rcases hx with rfl | rfl <;> assumption)

theorem columnHit_mass_of_free {r : Row} {c : Color} {h : V} (cell : M.Cell r c h) (side : Bool)
    (freeRow : prescribed (layout.vertex (P.vertex r)) = none) (freeHead : prescribed (layout.vertex h) = none) :
    (law prescribed).mass (columnHit P layout r c side) = remainingWeight 2 := by
  let demands := [(layout.vertex (P.vertex r), side), (layout.vertex h, !side)]
  have different : layout.vertex (P.vertex r) ≠ layout.vertex h :=
    fun eq => P.head_ne_row cell (layout.vertex_injective eq).symm
  have eq : columnHit P layout r c side = require demands := by
    funext bits
    unfold columnHit Matrix.pointsAcross
    rw [show M r c = some h from cell]
    simp [require, demands, bool_ne_iff_neg_eq]
  rw [eq]
  exact mass_require_free prescribed demands (by simp [demands, different])
    (by intro x hx; simp [demands] at hx; rcases hx with rfl | rfl <;> assumption)

include P in
theorem rowPairHit_mass_of_free {r s : Row} {c : Color} {h k : V} (different : r ≠ s)
    (first : M.Cell r c h) (second : M.Cell s c k) (side : Bool)
    (freeColor : prescribed (layout.color c) = none)
    (freeHeads : prescribed (layout.vertex h) = none ∧ prescribed (layout.vertex k) = none) :
    (law prescribed).mass (rowPairHit M layout r s c side) = remainingWeight 3 := by
  let demands := [(layout.color c, side), (layout.vertex h, !side), (layout.vertex k, !side)]
  have heads : layout.vertex h ≠ layout.vertex k := fun eq => P.row_pair_heads_distinct different first second (layout.vertex_injective eq)
  have eq : rowPairHit M layout r s c side = require demands := by
    funext bits
    unfold rowPairHit Matrix.pointsAcross
    rw [show M r c = some h from first, show M s c = some k from second]
    simp [require, demands, bool_ne_iff_neg_eq]
  rw [eq]
  exact mass_require_free prescribed demands
    (by simp [demands, heads, Ne.symm (layout.vertex_ne_color h c), Ne.symm (layout.vertex_ne_color k c)])
    (by intro x hx; simp [demands] at hx; rcases hx with rfl | rfl | rfl; exact freeColor; exact freeHeads.1; exact freeHeads.2)

theorem columnPairHit_mass_of_free {r : Row} {c d : Color} {h k : V} (different : c ≠ d)
    (first : M.Cell r c h) (second : M.Cell r d k) (side : Bool)
    (freeRow : prescribed (layout.vertex (P.vertex r)) = none)
    (freeHeads : prescribed (layout.vertex h) = none ∧ prescribed (layout.vertex k) = none) :
    (law prescribed).mass (columnPairHit P layout r c d side) = remainingWeight 3 := by
  let demands := [(layout.vertex (P.vertex r), side), (layout.vertex h, !side), (layout.vertex k, !side)]
  have heads : layout.vertex h ≠ layout.vertex k := fun eq => P.column_pair_heads_distinct different first second (layout.vertex_injective eq)
  have rowFirst : layout.vertex (P.vertex r) ≠ layout.vertex h := fun eq => P.head_ne_row first (layout.vertex_injective eq).symm
  have rowSecond : layout.vertex (P.vertex r) ≠ layout.vertex k := fun eq => P.head_ne_row second (layout.vertex_injective eq).symm
  have eq : columnPairHit P layout r c d side = require demands := by
    funext bits
    unfold columnPairHit Matrix.pointsAcross
    rw [show M r c = some h from first, show M r d = some k from second]
    simp [require, demands, bool_ne_iff_neg_eq]
  rw [eq]
  exact mass_require_free prescribed demands (by simp [demands, heads, rowFirst, rowSecond])
    (by intro x hx; simp [demands] at hx; rcases hx with rfl | rfl | rfl; exact freeRow; exact freeHeads.1; exact freeHeads.2)

end WeakTotalColoring.Rainbow.CutSampling

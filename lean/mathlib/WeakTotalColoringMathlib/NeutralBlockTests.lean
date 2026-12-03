import WeakTotalColoringMathlib.NeutralConcentration
import WeakTotalColoringMathlib.NeutralTerminalCounts
import Mathlib.Data.Fintype.Option

namespace WeakTotalColoring.NeutralSelection

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The balanced residual rows and columns, and the tests at the
remaining old heads of a single dense block. -/
structure BlockData (V : Type u) (C : Type v) where
  rows : Finset V
  colors : Finset C
  heads : Finset V
  allowed : V → C → Prop
  balanced : colors.card = rows.card

variable {G : Graph V} (old : EdgeColoring G C)
variable (missing : V → C) (block : V → B) (eligible : Finset V)
variable (data : B → BlockData V C)

abbrev TestKey (B : Type w) (V : Type u) := B × Option V

def statistic (t : TestKey B V) (bits : Bits V) : ℝ :=
  match t.2 with
  | none => (keptRows G missing block eligible (data t.1).rows bits).card
  | some z =>
    let head := headMatching G old (data t.1).rows (data t.1).colors z (data t.1).allowed
    head.survivors (kept G missing block eligible) (selectedColor G missing block eligible (data t.1).rows) bits

theorem statistic_local (t : TestKey B V) (a b : Bits V)
    (agree : ∀ y ∈ reads G missing block eligible (data t.1).rows, a (index V y) = b (index V y)) :
    statistic old missing block eligible data t a = statistic old missing block eligible data t b := by
  have sameRows := agree_in_rows G missing block eligible (data t.1).rows a b agree
  have sameColors (c : C) : selectedColor G missing block eligible (data t.1).rows c a =
      selectedColor G missing block eligible (data t.1).rows c b := by
    apply any_eq_of_agrees
    intro x hx
    exact sameRows x (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
  rcases t with ⟨t, z⟩
  cases z with
  | none =>
    change ((keptRows G missing block eligible (data t).rows a).card:ℝ) =
      ((keptRows G missing block eligible (data t).rows b).card:ℝ)
    congr 2
    apply Finset.filter_congr
    intro x hx
    rw [sameRows x hx]
  | some z =>
    let head := headMatching G old (data t).rows (data t).colors z (data t).allowed
    let rows := kept G missing block eligible
    let colors := selectedColor G missing block eligible (data t).rows
    change (head.survivors rows colors a:ℝ) = (head.survivors rows colors b:ℝ)
    unfold HeadMatching.survivors
    congr 2
    apply Finset.filter_congr
    intro e inside
    have hx := (Finset.mem_product.mp (head.inside inside)).1
    rw [show rows e.1 a = rows e.1 b from sameRows e.1 hx, show colors e.2 a = colors e.2 b from sameColors e.2]

theorem statistic_oscillation (t : TestKey B V) (a b : Bits V) (i : Fin (Fintype.card V)) (K : Nat)
    (crowd : ∀ y, (competitors G missing block eligible y).card ≤ 2*K)
    (agree : ∀ j, j ≠ i → a j = b j) :
    |statistic old missing block eligible data t a - statistic old missing block eligible data t b| ≤
      (2*(2*K+1) : Nat) := by
  let y := (index V).symm i
  have atY : ∀ j, j ≠ index V y → a j = b j := by
    simpa only [y, Equiv.apply_symm_apply] using agree
  rcases t with ⟨t, z⟩
  cases z with
  | none =>
    have bound := keptRows_oscillation G missing block eligible (data t).rows a b y K (crowd y) atY
    exact bound.trans (by exact_mod_cast (show 2*K+1 ≤ 2*(2*K+1) by omega))
  | some z =>
    have bound := survivors_oscillation G missing block eligible
      (headMatching G old (data t).rows (data t).colors z (data t).allowed) a b y K (crowd y) atY
    simpa only [statistic, Nat.cast_mul, Nat.cast_ofNat] using bound

def testOptions (t : B) : Finset (Option V) :=
  insert none ((data t).heads.image some)

variable [DecidableEq B] [Fintype B]

def testKeys : Finset (TestKey B V) :=
  Finset.univ.biUnion (fun t => (testOptions data t).image (Prod.mk t))

omit [Fintype V] [DecidableEq C] in
theorem tests_none_mem (t : B) : (t,none) ∈ testKeys data :=
  Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩

omit [Fintype V] [DecidableEq C] in
theorem tests_head_mem (t : B) {z : V} (inside : z ∈ (data t).heads) : (t,some z) ∈ testKeys data :=
  Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ inside))⟩

def testScope (t : TestKey B V) : Finset (Fin (Fintype.card V)) :=
  (reads G missing block eligible (data t.1).rows).image (index V)

omit [DecidableEq C] [DecidableEq B] [Fintype B] in
theorem mem_testScope (t : TestKey B V) (i : Fin (Fintype.card V)) :
    i ∈ testScope (G := G) missing block eligible data t ↔
      (index V).symm i ∈ reads G missing block eligible (data t.1).rows := by
  constructor
  · intro there
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp there
    rwa [Equiv.symm_apply_apply]
  · intro there
    exact Finset.mem_image.mpr ⟨(index V).symm i,there,(index V).apply_symm_apply i⟩

omit [DecidableEq C] [DecidableEq B] [Fintype B] in
theorem testScope_card_le (t : TestKey B V) (K R : Nat) (rowCap : ∀ t, (data t).rows.card ≤ R)
    (crowd : ∀ y, (competitors G missing block eligible y).card ≤ 2*K) :
    (testScope (G := G) missing block eligible data t).card ≤ R*(2*K+1) :=
  Finset.card_image_le.trans ((reads_card_le G missing block eligible (data t.1).rows K
    (fun y _ => crowd y)).trans (Nat.mul_le_mul_right _ (rowCap t.1)))

omit [DecidableEq C] in
theorem testScope_columns_le (i : Fin (Fintype.card V)) (D H : Nat)
    (degree : ∀ x, G.degree x ≤ D) (headCap : ∀ b, (data b).heads.card ≤ H)
    (within : ∀ b x, x ∈ (data b).rows → block x = b) :
    ((testKeys data).filter (fun t => i ∈ testScope (G := G) missing block eligible data t)).card ≤
      (D+1)*(H+1) := by
  let y := (index V).symm i
  let near := insert (block y) ((neighbors G y).image block)
  let bound := near.biUnion (fun t => (testOptions data t).image (Prod.mk t))
  have subset : (testKeys data).filter (fun t => i ∈ testScope (G := G) missing block eligible data t) ⊆ bound := by
    intro t ht
    obtain ⟨test, hs⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,hx,nearX⟩ := Finset.mem_biUnion.mp ((mem_testScope missing block eligible data t i).mp hs)
    have tag : block x = t.1 := within t.1 x hx
    have nearBlock : t.1 ∈ near := by
      rcases Finset.mem_insert.mp nearX with same | other
      · exact Finset.mem_insert.mpr (.inl (tag.symm.trans (congrArg block same).symm))
      · rcases competitor_near G missing block eligible other with edge | same
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,
            (mem_neighbors G y x).mpr (G.adj_symm edge),tag⟩)
        · exact Finset.mem_insert.mpr (.inl (tag.symm.trans same.symm))
    obtain ⟨j, _, inTests⟩ := Finset.mem_biUnion.mp test
    obtain ⟨option, appears, exactTest⟩ := Finset.mem_image.mp inTests
    have self : j = t.1 := congrArg Prod.fst exactTest
    subst j
    exact Finset.mem_biUnion.mpr ⟨t.1,nearBlock,Finset.mem_image.mpr ⟨option,appears,exactTest⟩⟩
  have nNear : near.card ≤ D+1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by rw [neighbors_card]; exact degree y)) _)
  calc
    _ ≤ bound.card := Finset.card_le_card subset
    _ ≤ ∑ t ∈ near, ((testOptions data t).image (Prod.mk t)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ near, (H+1) := by
      apply Finset.sum_le_sum
      intro t _
      unfold testOptions
      exact Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (headCap t)) _))
    _ = near.card*(H+1) := by simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right (H+1) nNear

end
end WeakTotalColoring.NeutralSelection

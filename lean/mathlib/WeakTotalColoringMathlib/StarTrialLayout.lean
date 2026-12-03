import Mathlib.Logic.Equiv.Fin.Basic
import WeakTotalColoring.RandomCut
import WeakTotalColoringMathlib.CandidatePaperBounds

namespace WeakTotalColoring

universe u

noncomputable section
open scoped Classical

namespace Graph

variable {V : Type u} (G : Graph V)

@[instance_reducible] def vertexFintype : Fintype V := ⟨G.vertices.toFinset, fun x => List.mem_toFinset.mpr (G.mem_vertices x)⟩

def vertexIndex : V ≃ Fin G.vertices.length := by
  letI := G.vertexFintype
  have h : Fintype.card V = G.vertices.length := List.toFinset_card_of_nodup G.vertices_nodup
  exact (Fintype.equivFin V).trans (finCongr h)

end Graph

namespace StarTrialLayout

def size (m : ℕ) : ℕ := m + (m + m * m)

abbrev Bits (m : ℕ) := Fin (size m) → Bool

def role (m : ℕ) (v : Fin m) : Fin (size m) := Fin.castAdd (m + m * m) v

def mark (m : ℕ) (v : Fin m) : Fin (size m) := Fin.natAdd m (Fin.castAdd (m * m) v)

def edge (m : ℕ) (e : Fin (m * m)) : Fin (size m) := Fin.natAdd m (Fin.natAdd m e)

def edgePair {m : ℕ} (x y : Fin m) : Fin (m * m) := finProdFinEquiv (min x y, max x y)

def direction {m : ℕ} (x y : Fin m) : Bool := decide (x < y)

def orientation {m : ℕ} (x y : Fin m) : Fin (size m) := edge m (edgePair x y)

theorem role_injective (m : ℕ) : Function.Injective (role m) := by
  intro x y h
  exact Fin.ext (congrArg (fun z : Fin (size m) => z.val) h)

theorem mark_injective (m : ℕ) : Function.Injective (mark m) := by
  intro x y h
  have eq := congrArg Fin.val h
  change m + x.val = m + y.val at eq
  exact Fin.ext (by omega)

theorem edge_injective (m : ℕ) : Function.Injective (edge m) := by
  intro x y h
  have eq := congrArg Fin.val h
  change m + (m + x.val) = m + (m + y.val) at eq
  exact Fin.ext (by omega)

theorem role_ne_mark {m : ℕ} (x y : Fin m) : role m x ≠ mark m y := by
  intro h
  have hv := congrArg Fin.val h
  change x.val = m + y.val at hv
  have hx := x.isLt
  omega

theorem role_ne_edge {m : ℕ} (x : Fin m) (y : Fin (m * m)) : role m x ≠ edge m y := by
  intro h
  have hv := congrArg Fin.val h
  change x.val = m + (m + y.val) at hv
  have hx := x.isLt
  omega

theorem mark_ne_edge {m : ℕ} (x : Fin m) (y : Fin (m * m)) : mark m x ≠ edge m y := by
  intro h
  have hv := congrArg Fin.val h
  change m + x.val = m + (m + y.val) at hv
  have hx := x.isLt
  omega

theorem edgePair_swap {m : ℕ} (x y : Fin m) : edgePair x y = edgePair y x := by
  simp [edgePair, min_comm, max_comm]

theorem edgePair_eq_of_same {m : ℕ} {x y u v : Fin m} (h : edgePair x y = edgePair u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hp : (min x y, max x y) = (min u v, max u v) := finProdFinEquiv.injective h
  rcases le_total x y with hxy | hyx <;> rcases le_total u v with huv | hvu
  · exact Or.inl (by simpa only [min_eq_left hxy, max_eq_right hxy, min_eq_left huv, max_eq_right huv, Prod.mk.injEq]
      using hp)
  · exact Or.inr (by simpa only [min_eq_left hxy, max_eq_right hxy, min_eq_right hvu, max_eq_left hvu, Prod.mk.injEq]
      using hp)
  · have h' : y = u ∧ x = v := by
      simpa only [min_eq_right hyx, max_eq_left hyx, min_eq_left huv, max_eq_right huv, Prod.mk.injEq] using hp
    exact Or.inr ⟨h'.2, h'.1⟩
  · have h' : y = v ∧ x = u := by
      simpa only [min_eq_right hyx, max_eq_left hyx, min_eq_right hvu, max_eq_left hvu, Prod.mk.injEq] using hp
    exact Or.inl ⟨h'.2, h'.1⟩

theorem orientation_swap {m : ℕ} (x y : Fin m) : orientation x y = orientation y x :=
  congrArg (edge m) (edgePair_swap x y)

theorem direction_swap_of_ne {m : ℕ} (x y : Fin m) (ne : x ≠ y) :
    direction y x = !direction x y := by
  rcases lt_or_gt_of_ne ne with hx | hy
  · simp [direction, hx, not_lt_of_ge hx.le]
  · simp [direction, hy, not_lt_of_ge hy.le]

/-- Independent roles, marks, and fair orientations. Nonedge coordinates in the edge
block are unused by every permission test. -/
def draws {m : ℕ} (p : Fin m → Rat) (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1)
    (r : Rat) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : Fin (size m) → FiniteProbability Bool :=
  Fin.addCases (fun i => FiniteProbability.bernoulli (p i) (h₀ i) (h₁ i))
    (Fin.addCases (fun _ => FiniteProbability.bernoulli r hr₀ hr₁) (fun _ => RandomCut.fairBit))

@[simp] theorem draws_role {m : ℕ} (p : Fin m → Rat) (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1)
    (r : Rat) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (x : Fin m) :
    draws p h₀ h₁ r hr₀ hr₁ (role m x) = FiniteProbability.bernoulli (p x) (h₀ x) (h₁ x) := by
  simp [draws, role]

@[simp] theorem draws_mark {m : ℕ} (p : Fin m → Rat) (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1)
    (r : Rat) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (x : Fin m) :
    draws p h₀ h₁ r hr₀ hr₁ (mark m x) = FiniteProbability.bernoulli r hr₀ hr₁ := by
  simp [draws, mark]

@[simp] theorem draws_edge {m : ℕ} (p : Fin m → Rat) (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1)
    (r : Rat) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (e : Fin (m * m)) :
    draws p h₀ h₁ r hr₀ hr₁ (edge m e) = RandomCut.fairBit := by
  simp [draws, edge]

end StarTrialLayout

end
end WeakTotalColoring

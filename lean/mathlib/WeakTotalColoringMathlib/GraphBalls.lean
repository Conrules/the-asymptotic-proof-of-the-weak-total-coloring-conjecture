import WeakTotalColoringMathlib.GraphFinsets
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.GraphFinsets

noncomputable section
open scoped Classical BigOperators

universe u
variable {V : Type u} [DecidableEq V] (G : Graph V)

def closedNeighbors (x : V) : Finset V := insert x (neighbors G x)

theorem mem_closedNeighbors (x y : V) : y ∈ closedNeighbors G x ↔ y = x ∨ G.Adj x y := by
  simp only [closedNeighbors,Finset.mem_insert,mem_neighbors]

theorem mem_closedNeighbors_symm {x y : V} (h : y ∈ closedNeighbors G x) : x ∈ closedNeighbors G y := by
  apply (mem_closedNeighbors G y x).mpr
  exact ((mem_closedNeighbors G x y).mp h).elim (fun eq => .inl eq.symm) (fun edge => .inr (G.adj_symm edge))

def ball : ℕ → V → Finset V
  | 0,x => {x}
  | r+1,x => (closedNeighbors G x).biUnion (ball r)

theorem mem_ball_zero (x y : V) : y ∈ ball G 0 x ↔ y = x := Finset.mem_singleton

theorem mem_ball_succ (r : ℕ) (x y : V) :
    y ∈ ball G (r+1) x ↔ ∃ z ∈ closedNeighbors G x, y ∈ ball G r z := by
  rw [ball,Finset.mem_biUnion]

theorem self_mem_ball (r : ℕ) (x : V) : x ∈ ball G r x := by
  induction r with
  | zero => simp [ball]
  | succ r ih => exact (mem_ball_succ G r x x).mpr ⟨x,(mem_closedNeighbors G x x).mpr (.inl rfl),ih⟩

theorem ball_subset_succ (r : ℕ) (x : V) : ball G r x ⊆ ball G (r+1) x :=
  fun _ hy => (mem_ball_succ G r x _).mpr ⟨x,(mem_closedNeighbors G x x).mpr (.inl rfl),hy⟩

theorem ball_mono {r s : ℕ} (h : r ≤ s) (x : V) : ball G r x ⊆ ball G s x := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (ball_subset_succ G _ x)

theorem edge_mem_ball_one {x y : V} (h : G.Adj x y) : y ∈ ball G 1 x :=
  (mem_ball_succ G 0 x y).mpr ⟨y,(mem_closedNeighbors G x y).mpr (.inr h),self_mem_ball G 0 y⟩

theorem ball_step {r : ℕ} {x z y : V} (h : G.Adj x z) (inside : y ∈ ball G r z) :
    y ∈ ball G (r+1) x :=
  (mem_ball_succ G r x y).mpr ⟨z,(mem_closedNeighbors G x z).mpr (.inr h),inside⟩

theorem ball_append {r s : ℕ} {x y z : V} (hy : y ∈ ball G s x) (hz : z ∈ ball G r y) :
    z ∈ ball G (s+r) x := by
  induction s generalizing x with
  | zero =>
    have eq := (mem_ball_zero G x y).mp hy
    subst x
    simpa only [Nat.zero_add] using hz
  | succ s ih =>
    obtain ⟨w,neigh,hwy⟩ := (mem_ball_succ G s x y).mp hy
    rw [Nat.succ_add]
    exact (mem_ball_succ G (s+r) x z).mpr ⟨w,neigh,ih hwy⟩

theorem mem_ball_symm {r : ℕ} {x y : V} (h : y ∈ ball G r x) : x ∈ ball G r y := by
  induction r generalizing x y with
  | zero => exact (mem_ball_zero G y x).mpr ((mem_ball_zero G x y).mp h).symm
  | succ r ih =>
    obtain ⟨z,hz,hy⟩ := (mem_ball_succ G r x y).mp h
    have one : x ∈ ball G 1 z :=
      (mem_ball_succ G 0 z x).mpr ⟨x,mem_closedNeighbors_symm G hz,self_mem_ball G 0 x⟩
    exact ball_append G (ih hy) one

theorem ball_card_le (r D : ℕ) (degree : ∀ x, G.degree x ≤ D) (x : V) :
    (ball G r x).card ≤ (D+1)^r := by
  induction r generalizing x with
  | zero => simp [ball]
  | succ r ih =>
    have hClose : (closedNeighbors G x).card ≤ D+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((neighbors_card G x).trans_le (degree x)) 1)
    rw [ball]
    calc
      _ ≤ ∑ z ∈ closedNeighbors G x, (ball G r z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ closedNeighbors G x, (D+1)^r := Finset.sum_le_sum (fun z _ => ih z)
      _ = (closedNeighbors G x).card * (D+1)^r := by simp
      _ ≤ (D+1)^(r+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hClose

end
end WeakTotalColoring.GraphFinsets

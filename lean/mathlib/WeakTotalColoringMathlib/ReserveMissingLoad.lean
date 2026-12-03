import WeakTotalColoring.ReserveTargetTests
import WeakTotalColoringMathlib.GraphFinsets
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WeakTotalColoring.ReserveTargetTests

universe u v

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

variable {V : Type u} {C : Type v} {G : Graph V} [DecidableEq V] [DecidableEq C] (missing : V → C)

theorem missingRow_length_eq_filter_card (x : V) (c : C) :
    (missingRow (G := G) missing x c).length = ((neighbors G x).filter (fun y => missing y = c)).card := by
  have hEq : (missingRow (G := G) missing x c).toFinset =
      (neighbors G x).filter (fun y => missing y = c) := by
    ext y
    rw [List.mem_toFinset, mem_missingRow, Finset.mem_filter, mem_neighbors]
  have hNodup : (missingRow (G := G) missing x c).Nodup := G.vertices_nodup.filter _
  rw [← hEq, List.toFinset_card_of_nodup hNodup]

/-- The excess sum in §10.2 counts the rooted two-edge walks to a
different vertex carrying the same missing color. -/
theorem missingLoad_eq_codegreeSum (x : V) :
    (∑ v ∈ neighbors G x, ((missingRow (G := G) missing v (missing x)).length - 1)) =
      ∑ y ∈ G.vertices.toFinset.filter (fun y => y ≠ x ∧ missing y = missing x), G.codegree x y := by
  let N := neighbors G x
  let W := G.vertices.toFinset.filter (fun y => y ≠ x ∧ missing y = missing x)
  let endpoints (v : V) := (missingRow (G := G) missing v (missing x)).toFinset.erase x
  have hLen (v : V) (hv : v ∈ N) :
      (missingRow (G := G) missing v (missing x)).length - 1 = (endpoints v).card := by
    have hMem : x ∈ (missingRow (G := G) missing v (missing x)).toFinset := List.mem_toFinset.mpr
      ((mem_missingRow missing v (missing x) x).mpr ⟨G.adj_symm ((mem_neighbors G x v).mp hv),rfl⟩)
    have hNodup : (missingRow (G := G) missing v (missing x)).Nodup := G.vertices_nodup.filter _
    dsimp only [endpoints]
    rw [Finset.card_erase_of_mem hMem, List.toFinset_card_of_nodup hNodup]
  have hEnds (v : V) : endpoints v = W.filter (fun y => v ∈ neighbors G y) := by
    ext y
    simp only [endpoints, Finset.mem_erase, List.mem_toFinset, mem_missingRow, W, Finset.mem_filter,
      G.mem_vertices, true_and, mem_neighbors]
    exact ⟨fun ⟨hne, hAdj, hC⟩ => ⟨⟨hne,hC⟩,G.adj_symm hAdj⟩,
      fun ⟨⟨hne,hC⟩,hAdj⟩ => ⟨hne,G.adj_symm hAdj,hC⟩⟩
  have hCommon (y : V) : N.filter (fun v => v ∈ neighbors G y) = neighbors G x ∩ neighbors G y := by
    ext v
    simp only [N, Finset.mem_filter, Finset.mem_inter]
  calc
    _ = ∑ v ∈ N, (endpoints v).card := Finset.sum_congr rfl hLen
    _ = ∑ v ∈ N, ∑ y ∈ W, (if v ∈ neighbors G y then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [hEnds, ← Finset.sum_filter]
      simp
    _ = ∑ y ∈ W, ∑ v ∈ N, (if v ∈ neighbors G y then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ y ∈ W, G.codegree x y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter, hCommon, ← common_neighbors_card]
      simp

theorem missingLoad_real_eq_codegreeSum (x : V) :
    (∑ v ∈ neighbors G x, (((missingRow (G := G) missing v (missing x)).length - 1 : ℕ) : ℝ)) =
      ∑ y ∈ G.vertices.toFinset.filter (fun y => y ≠ x ∧ missing y = missing x), (G.codegree x y : ℝ) := by
  exact_mod_cast missingLoad_eq_codegreeSum (G := G) missing x

end
end WeakTotalColoring.ReserveTargetTests

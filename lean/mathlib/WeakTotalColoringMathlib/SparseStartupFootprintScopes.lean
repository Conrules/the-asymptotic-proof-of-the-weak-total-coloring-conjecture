import WeakTotalColoringMathlib.SparseStartupFootprintTails
import WeakTotalColoringMathlib.SparseStartupLocality
import WeakTotalColoringMathlib.NarrowEligibilityScopes

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices OptionTable GraphFinsets NarrowCells VirtualColoring

universe u
variable {B : Type u} {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (sparse : Finset (Fin n)) (L : Layout B (Fin n) (Fin (D+1)))
    (light : B → Fin n → Prop) (missing : Fin n → Fin (D+1))

private theorem footprintValue_eq_zero_outside_scope (b : B) (score : SparseScore (D+1))
    (x : Fin n) (draw : NarrowDraw G bits M x) (outside : x ∉ rawLossScope (G := G) L sparse b) :
    footprintValue old bits sparse (L.block b) (light b) missing score x draw = 0 := by
  have absent (e : BoundaryEdge n) (eIn : e ∈ sparseBoundary G sparse (L.block b)) (source : e.1 = x) : False := by
    obtain ⟨pair,adj⟩ := Finset.mem_filter.mp eIn
    obtain ⟨hs,hb⟩ := Finset.mem_product.mp pair
    exact outside ((rawLossScope_mem L sparse b x).mpr ⟨source ▸ hs,e.2,hb,source ▸ adj⟩)
  have rawEmpty : ((rawFootprintPool (G := G) sparse (L.block b) (light b) score).filter
      (hitsRawFootprint old bits missing score x draw)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e h
    have pool := (mem_rawFootprintPool sparse (L.block b) (light b) score e).mp (Finset.mem_filter.mp h).1
    exact absent e pool.1 (Finset.mem_filter.mp h).2.1
  have neutralEmpty : ((neutralFootprintPool (G := G) sparse (L.block b) (light b) missing score).filter
      (hitsNeutralFootprint bits x draw)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e h
    have pool := (mem_neutralFootprintPool sparse (L.block b) (light b) missing score e).mp (Finset.mem_filter.mp h).1
    exact absent e ((mem_rawFootprintPool sparse (L.block b) (light b) score e).mp pool.1).1 (Finset.mem_filter.mp h).2.1
  simp [footprintValue,cellHitCount,rawEmpty,neutralEmpty]

/-- The independent majorant for a block footprint reads only the sparse
sources adjacent to that block. -/
theorem footprintBad_dependsOn (b : B) (score : SparseScore (D+1)) (threshold : ℝ) :
    FiniteProbability.DependsOn (footprintBad old bits sparse (L.block b) (light b) missing (M := M) score threshold)
      (fun x => x ∈ rawLossScope (G := G) L sparse b) := by
  intro a c agree
  have sums : (∑ x, footprintValue old bits sparse (L.block b) (light b) missing score x (a x)) =
      ∑ x, footprintValue old bits sparse (L.block b) (light b) missing score x (c x) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases inside : x ∈ rawLossScope (G := G) L sparse b
    · rw [agree x inside]
    · rw [footprintValue_eq_zero_outside_scope old bits sparse L light missing b score x (a x) inside,
        footprintValue_eq_zero_outside_scope old bits sparse L light missing b score x (c x) inside]
  simp only [footprintBad,sums]

theorem sparseSelectionScore_lt_of_avoids_footprint (b : B) (score : SparseScore (D+1)) (threshold : ℝ)
    (early : Selection old) (ω : (x : Fin n) → NarrowDraw G bits M x)
    (origins : Layout.EarlyOrigins old sparse (proposalsOf old bits (fun x => (ω x).1)) missing (fun x => (ω x).2) early)
    (good : footprintBad old bits sparse (L.block b) (light b) missing score threshold ω = false) :
    (sparseSelectionScore early (L.block b) (light b) missing score : ℝ) < threshold := by
  have mass : ((∑ x, footprintValue old bits sparse (L.block b) (light b) missing score x (ω x) : ℕ) : ℝ) < threshold :=
    lt_of_not_ge (of_decide_eq_false good)
  have scoreCap : (sparseSelectionScore early (L.block b) (light b) missing score : ℝ) ≤
      ((∑ x, footprintValue old bits sparse (L.block b) (light b) missing score x (ω x) : ℕ) : ℝ) := by
    exact_mod_cast sparseSelectionScore_le_footprint old bits sparse (L.block b) (light b) missing score early ω origins
  exact scoreCap.trans_lt mass

end
end WeakTotalColoring.SparseStartup

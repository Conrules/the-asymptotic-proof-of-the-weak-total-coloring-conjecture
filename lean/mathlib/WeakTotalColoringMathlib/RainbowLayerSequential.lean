import WeakTotalColoringMathlib.RainbowLayerDecode
import WeakTotalColoringMathlib.RainbowLayerGeometry
import WeakTotalColoringMathlib.RainbowPlainSample

namespace WeakTotalColoring.Rainbow.Layered

open Talagrand.NibbleConcentration ConflictCleanup
open scoped Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color] [Fintype Head]
variable {M : Matrix Row Color Head} {Q d : Nat}

/-- An indexed 4-uniform host gives disjoint rainbow matchings in the
original matrix. Uniform upper degrees and lower target row degrees
are preserved by sparsifying, then used throughout the rounds. -/
theorem exists_disjoint_partial_of_sequential_plan (proper : M.Proper) (d0 : 0 < d)
    {γ : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (V z : ℝ) (V0 : 0 < V) (z0 : 0 < z) (slack : z ≤ γ * (d : ℝ)/4)
    (upper : ∀ s, (p : ℝ) * ((host M Q).degree s : ℝ) ≤ (1+γ/4)*(d : ℝ))
    (lower : ∀ r : Row, (1-γ/4)*(d : ℝ) ≤ (p : ℝ) * (PartialMatching.rowDegree M r : ℝ))
    (variance : ∀ s, 9 * (p : ℝ) * ((host M Q).degree s : ℝ) ≤ V)
    (small : (((host M Q).indexed.activeSlots).length : ℝ) *
      (2 * Real.exp (-(z^2) / (2*(V+3*z)))) < 1)
    (plan : SequentialPlan 4 2 (4 * ⌊(1+γ/2)*(d : ℝ)⌋₊) (Fintype.card Row) ⌊(1+γ/2)*(d : ℝ)⌋₊ 1)
    (initialHeight : plan.h 0 = (d : Rat)) (initialGamma : plan.gamma 0 = γ) (initialWidth : 0 ≤ plan.w 0) :
    ∃ family : Fin Q → PartialMatching M,
      (∀ ⦃i j⦄, i ≠ j → Disjoint (family i).entries (family j).entries) ∧
      ∀ j, ((Fintype.card Row - (family j).entries.card : Nat) : ℝ) ≤
        (1-(plan.epsilon : ℝ)/2)^plan.rounds * (Fintype.card Row : ℝ) + plan.error/((plan.epsilon : ℝ)/2) := by
  let base := host M Q
  let H := base.indexed
  let tests := (Finset.univ : Finset (Fin Q)).toList
  obtain ⟨bits, window⟩ := H.exists_sparsified_degrees_active p p0 p1 V z V0 z0
    (fun s => by rw [base.indexed_degree]; exact variance s) small
  have degreeCap (s : Slot M Q) : (H.restrictItems bits).degree s ≤ ⌊(1+γ/2)*(d : ℝ)⌋₊ := by
    apply Nat.le_floor
    have bound := (abs_lt.mp (window s)).2
    rw [base.indexed_degree] at bound
    linarith only [bound, upper s, slack]
  have target (j : Fin Q) (s : Slot M Q) (listed : s ∈ layerRow M j) :
      ⌈(1-γ/2)*(d : ℝ)⌉₊ ≤ (H.restrictItems bits).degree s := by
    obtain ⟨r, rfl⟩ := (mem_layerRow j s).mp listed
    apply Nat.ceil_le.mpr
    have bound := (abs_lt.mp (window (.row j r))).1
    rw [base.indexed_degree, row_degree j r] at bound
    linarith only [bound, lower r, slack]
  have codegrees {s t : Slot M Q} (ne : s ≠ t) : H.codegree s t ≤ 2 := by
    rw [base.indexed_codegree]
    exact (codegree_le_one proper ne).trans (by decide)
  obtain ⟨chosen, isMatching, covers⟩ := matching_of_plain_sample H (0 : Fin 4) d0 γ0 γ1
    (base.indexed_isUniform uniform) @codegrees tests (Finset.nodup_toList _) (layerRow M)
    (fun j _ => (layerRow_length j).le) (fun j _ => layerRow_nodup j)
    layerRow_multiplicity_le bits degreeCap (fun j _ => target j) plan initialHeight initialGamma initialWidth
  let conflict : ItemConflicts (Item M Q) := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩
  have compatible : chosen.Pairwise (fun i j => (base.indexedConflicts conflict).adjacent i j = false) :=
    List.pairwise_of_forall (fun _ _ => rfl)
  obtain ⟨projected, _, _⟩ := base.indexed_matching_projects conflict chosen isMatching compatible
  let family := layerMatching (chosen.map base.itemAtIndex) projected
  refine ⟨family, fun _ _ different => partial_disjoint _ projected different, fun j => ?_⟩
  have covered := covers j (show j ∈ tests by simp [tests])
  rw [layerRow_length] at covered
  rw [← base.uncoveredIn_indexed conflict chosen isMatching compatible (layerRow M j), layer_deficit] at covered
  exact covered

end
end WeakTotalColoring.Rainbow.Layered

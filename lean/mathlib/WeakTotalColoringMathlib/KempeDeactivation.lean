import WeakTotalColoring.MixingPotentials
import WeakTotalColoringMathlib.OccupancyRows

namespace WeakTotalColoring.KempeDeactivation

open scoped Classical BigOperators

noncomputable section

universe u

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

abbrev missing (x : V) : Fin (D + 1) := old.missingColor regular x

abbrev key (x : V) : MixingPotentials.Coin G D :=
  KempeRound.coinIndex old partner x (missing old regular x)

abbrev moves (x : V) : Prop := partner (missing old regular x) ≠ missing old regular x

/-- Both active leaves on the same random switching path are removed
from this star's occupancy test. -/
def kept (active : V → Finset V) (v : V) : Finset V :=
  (active v).filter fun x => ¬ ∃ y ∈ active v, y ≠ x ∧
    moves old regular partner x ∧ moves old regular partner y ∧
    key old regular partner x = key old regular partner y

theorem kept_subset (active : V → Finset V) (v : V) : kept old regular partner active v ⊆ active v :=
  Finset.filter_subset _ _

theorem key_inj_on_kept (active : V → Finset V) (v x y : V)
    (hx : x ∈ kept old regular partner active v) (hy : y ∈ kept old regular partner active v)
    (mx : moves old regular partner x) (my : moves old regular partner y)
    (same : key old regular partner x = key old regular partner y) : x = y := by
  by_contra different
  have hx' := (Finset.mem_filter.mp hx).2
  exact hx' ⟨y, kept_subset old regular partner active v hy, Ne.symm different, mx, my, same⟩

private theorem partner_unique (involutive : ∀ c, partner (partner c) = c) {x y z : V}
    (differentY : y ≠ x) (differentZ : z ≠ x)
    (mx : moves old regular partner x) (my : moves old regular partner y) (mz : moves old regular partner z)
    (sameY : key old regular partner x = key old regular partner y)
    (sameZ : key old regular partner x = key old regular partner z) : y = z := by
  by_contra diff
  let E := MixingPotentials.endpoints old regular partner (key old regular partner x)
  have hx : x ∈ E := (MixingPotentials.mem_endpoints old regular partner).mpr ⟨rfl, mx⟩
  have hy : y ∈ E := (MixingPotentials.mem_endpoints old regular partner).mpr ⟨sameY.symm, my⟩
  have hz : z ∈ E := (MixingPotentials.mem_endpoints old regular partner).mpr ⟨sameZ.symm, mz⟩
  have present : ({y, z, x} : Finset V) ⊆ E.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr hy
    · exact List.mem_toFinset.mpr hz
    · exact List.mem_toFinset.mpr hx
  have triple : ({y, z, x} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [diff, differentY]),
      Finset.card_insert_of_notMem (by simpa using differentZ), Finset.card_singleton]
  have small : E.length ≤ 2 := MixingPotentials.endpoints_length_le_two old regular partner involutive _
  have bound := (Finset.card_le_card present).trans (List.toFinset_card_le E)
  omega

/-- The fixed leaf is dropped at stars where the other endpoint of
its unique switching path was also active. -/
def lostCenters (active : V → Finset V) (x : V) : Finset V :=
  G.vertices.toFinset.filter fun v => x ∈ active v ∧ x ∉ kept old regular partner active v

theorem lostCenters_card_le (involutive : ∀ c, partner (partner c) = c)
    (active : V → Finset V) (neighbor : ∀ v x, x ∈ active v → G.Adj v x)
    (D₂ : Nat) (codegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂) (x : V) :
    (lostCenters old regular partner active x).card ≤ D₂ := by
  classical
  have lost {v : V} (hv : v ∈ lostCenters old regular partner active x) :
      ∃ y ∈ active v, y ≠ x ∧ moves old regular partner x ∧ moves old regular partner y ∧
        key old regular partner x = key old regular partner y := by
    obtain ⟨present, absent⟩ := (Finset.mem_filter.mp hv).2
    by_contra no
    exact absent (Finset.mem_filter.mpr ⟨present, no⟩)
  by_cases empty : lostCenters old regular partner active x = ∅
  · simp [empty]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨y, _, different, mx, my, same⟩ := lost hu
  let common := G.vertices.filter (fun v => G.adj x v && G.adj y v)
  have sub : lostCenters old regular partner active x ⊆ common.toFinset := by
    intro v hv
    obtain ⟨z, hz, differentZ, _, mz, sameZ⟩ := lost hv
    have he : y = z := partner_unique old regular partner involutive different differentZ mx my mz same sameZ
    have hx := (Finset.mem_filter.mp hv).2.1
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨G.mem_vertices v, (Bool.and_eq_true _ _).mpr
      ⟨G.adj_symm (neighbor v x hx), G.adj_symm (neighbor v y (he.symm ▸ hz))⟩⟩
  have size : common.toFinset.card = G.codegree x y :=
    List.toFinset_card_of_nodup (G.vertices_nodup.filter _)
  exact (Finset.card_le_card sub).trans (size ▸ codegree x y (Ne.symm different))

end

end WeakTotalColoring.KempeDeactivation

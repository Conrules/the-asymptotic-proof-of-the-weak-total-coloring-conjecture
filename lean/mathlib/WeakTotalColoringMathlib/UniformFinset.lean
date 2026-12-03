import WeakTotalColoringMathlib.FiniteUniformMass
import Mathlib.Data.Fintype.EquivFin

namespace WeakTotalColoring.FiniteProbability

noncomputable section
open scoped Classical

universe u
variable {Ω : Type u}

def finiteIndex (rows : Finset Ω) : Fin rows.card ↪ Ω :=
  rows.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ rows))

/-- Uniform probability on a nonempty finite set, without an extra
default outcome. -/
def uniformFinset (rows : Finset Ω) (nonempty : rows.Nonempty) : FiniteProbability Ω :=
  (uniformFin rows.card (Finset.card_pos.mpr nonempty)).map (finiteIndex rows)

theorem uniformFinset_support (rows : Finset Ω) (nonempty : rows.Nonempty) {row : Ω × ℚ}
    (listed : row ∈ (uniformFinset rows nonempty).support) : row.1 ∈ rows := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp listed
  exact (rows.equivFin.symm a.1).property

theorem uniformFinset_mass (rows : Finset Ω) (nonempty : rows.Nonempty) (event : Ω → Bool) :
    (uniformFinset rows nonempty).mass event =
      ((rows.filter (fun ω => event ω = true)).card : ℚ) / (rows.card : ℚ) := by
  rw [uniformFinset,mass_map]
  have h := uniformFin_mass_card rows.card (Finset.card_pos.mpr nonempty)
    (fun i => event (finiteIndex rows i) = true)
  rw [real_mass_as_rat] at h
  have eq : (fun i => @decide (event (finiteIndex rows i) = true) (Classical.propDecidable _)) =
      fun i => event (finiteIndex rows i) := by
    funext i
    cases event (finiteIndex rows i) <;> simp
  rw [eq] at h
  let predicate : Fin rows.card → Prop := fun i => event (finiteIndex rows i) = true
  let dec : DecidablePred predicate := fun _ => Classical.propDecidable _
  let indices := @Finset.filter _ predicate dec Finset.univ
  have member (i : Fin rows.card) : i ∈ indices ↔ predicate i := by
    change i ∈ @Finset.filter _ predicate dec Finset.univ ↔ _
    rw [@Finset.mem_filter _ predicate dec]
    simp
  have hMap : indices.map (finiteIndex rows) =
      rows.filter (fun ω => event ω = true) := by
    ext ω
    constructor
    · intro hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hs
      exact Finset.mem_filter.mpr ⟨(rows.equivFin.symm i).property,(member i).mp hi⟩
    · intro hs
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
      let i := rows.equivFin ⟨ω,hs⟩
      have eq : finiteIndex rows i = ω := congrArg Subtype.val (rows.equivFin.symm_apply_apply ⟨ω,hs⟩)
      have hPredicate : predicate i := by
        change event (finiteIndex rows i) = true
        rwa [eq]
      exact Finset.mem_map.mpr ⟨i,(member i).mpr hPredicate,eq⟩
  have sameCard := congrArg Finset.card hMap
  rw [Finset.card_map] at sameCard
  rw [sameCard] at h
  apply (Rat.cast_injective (α := ℝ))
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact h

end
end WeakTotalColoring.FiniteProbability

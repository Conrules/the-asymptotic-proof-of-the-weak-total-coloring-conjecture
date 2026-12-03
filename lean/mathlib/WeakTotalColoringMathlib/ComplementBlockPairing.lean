import WeakTotalColoringMathlib.ComplementMatchingSize
import WeakTotalColoringMathlib.ComplementHighVertices
import WeakTotalColoringMathlib.ComplementGreedy

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [DecidableEq V]
variable (G : Graph V) (T : Finset V)

def highExterior (cap : Nat) : Finset V :=
  T.filter fun x => cap < (neighbors G x \ T).card

theorem highExterior_card_mul_le (cap : Nat) :
    (highExterior G T cap).card*(cap+1) ≤ ∑ x ∈ T, (neighbors G x \ T).card := by
  calc
    _ = ∑ _ ∈ highExterior G T cap, (cap+1) := by simp
    _ ≤ ∑ x ∈ highExterior G T cap, (neighbors G x \ T).card :=
      Finset.sum_le_sum (fun _ h => (Finset.mem_filter.mp h).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Section 7.2's choice of nonedge pairs. A small maximum matching
keeps its good singleton rows. A large one can be shortened while it
covers all high-exterior vertices. -/
theorem exists_block_pairing {D : Nat} (regular : G.Regular D) (cap target gap : Nat)
    (bounded : T.card ≤ 2*(D+1))
    (close : D+1 ≤ T.card+gap)
    (capToTarget : 2*target+1+gap ≤ cap)
    (fewHigh : (highExterior G T cap).card ≤ target)
    (extraRoom : T.card+(highExterior G T cap).card ≤ target+(D+1))
    (poolRoom : 3*(highExterior G T cap).card+gap ≤ cap) :
    ∃ pairs, Valid G T pairs ∧ highExterior G T cap ⊆ used pairs ∧
      (∀ e ∈ pairs, e.1 ∉ highExterior G T cap ∨ e.2 ∉ highExterior G T cap) ∧
      T.card ≤ pairs.card+(D+1) ∧ pairs.card ≤ target ∧
      (maximum G T pairs ∨ target ≤ pairs.card+(highExterior G T cap).card) := by
  let high := highExterior G T cap
  have inside : high ⊆ T := Finset.filter_subset _ _
  have many {x : V} (hx : x ∈ high) (r : Nat) (small : r+gap ≤ cap) :
      r < (missingNeighbors G T x).card := by
    have identity := missingNeighbors_exterior_sum G T regular (inside hx)
    have large := (Finset.mem_filter.mp hx).2
    omega
  obtain ⟨best,isBest⟩ := exists_maximum G T
  by_cases large : target ≤ best.card
  · have pool (x : V) (hx : x ∈ high) :
        2*high.card < (missingNeighbors G T x \ high).card := by
      have few := Finset.card_sdiff_add_card_eq_card
        (show missingNeighbors G T x ∩ high ⊆ missingNeighbors G T x from Finset.inter_subset_left)
      have same : missingNeighbors G T x \ (missingNeighbors G T x ∩ high) =
          missingNeighbors G T x \ high := by
        ext y
        simp [Finset.mem_sdiff]
      rw [same] at few
      have removed : (missingNeighbors G T x ∩ high).card ≤ high.card :=
        Finset.card_le_card Finset.inter_subset_right
      have lower := many hx (3*high.card) poolRoom
      omega
    obtain ⟨pairs,valid,covers,sides,lower,upper⟩ :=
      exists_capped_pairing high inside pool best isBest.1 target large fewHigh
    have unitBound : T.card ≤ pairs.card+(D+1) := by
      change T.card+high.card ≤ target+(D+1) at extraRoom
      omega
    exact ⟨pairs,valid,covers,sides,unitBound,upper,.inr lower⟩
  · have size : best.card ≤ target := by omega
    have ample (x : V) (hx : x ∈ high) :
        2*best.card+1 < (missingNeighbors G T x).card :=
      many hx (2*best.card+1) (by omega)
    have covers := maximum_covers_high isBest high inside ample
    exact ⟨best,isBest.1,covers.1,covers.2,maximum_card_add_palette_ge regular isBest bounded,size,.inl isBest⟩

/-- In the shortened large-matching case the omission budget covers
every narrow color once its total count meets the boundary estimate. -/
theorem narrow_le_omission_of_large {D target cap : Nat} {pairs : Finset (V×V)}
    {narrow : Nat} (large : target ≤ pairs.card+(highExterior G T cap).card)
    (room : narrow+T.card+(highExterior G T cap).card ≤ target+(D+1))
    (valid : Valid G T pairs) :
    narrow ≤ D+1-(T.card-pairs.card) := by
  have upper := Finset.card_le_card (used_subset valid)
  rw [used_card valid] at upper
  omega

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

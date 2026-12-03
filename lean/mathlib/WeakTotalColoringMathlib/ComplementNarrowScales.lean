import WeakTotalColoringMathlib.ComplementNarrowLayout
import WeakTotalColoringMathlib.DyadicDegreeScale
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V}

private theorem highExterior_scaled_bound (T : Finset V) {r scale A C : Nat}
    (rootPos : 0 < r) (scales : 4*A ≤ scale)
    (boundary : (∑ x ∈ T, (neighbors G x \ T).card) ≤ C*r^(2*scale-4*A)) :
    (highExterior G T (r^(scale-A))).card ≤ C*r^(scale-3*A) := by
  let cap := r^(scale-A)
  let high := highExterior G T cap
  have highMass : high.card*cap ≤ (C*r^(scale-3*A))*cap := by
    calc
      _ ≤ high.card*(cap+1) := Nat.mul_le_mul_left _ (Nat.le_succ cap)
      _ ≤ C*r^(2*scale-4*A) := (highExterior_card_mul_le G T cap).trans boundary
      _ = _ := by
        rw [show 2*scale-4*A=(scale-3*A)+(scale-A) by omega,pow_add]
        dsimp only [cap]
        ring
  exact Nat.le_of_mul_le_mul_right highMass (Nat.pow_pos rootPos)

/-- The complement pair choice with a common integer degree scale. -/
theorem exists_scaled_block_pairing {D r scale A C : Nat} (T : Finset V)
    (regular : G.Regular D) (Apos : 0 < A) (scales : 4*A ≤ scale)
    (r12 : 12 ≤ r) (rC : 6*C ≤ r) (degree : r^scale ≤ D)
    (close : D+1 ≤ T.card+C*r^(scale-4*A))
    (size : T.card ≤ D+1+C*r^(scale-4*A))
    (boundary : (∑ x ∈ T, (neighbors G x \ T).card) ≤ C*r^(2*scale-4*A)) :
    let cap := r^(scale-A)
    let target := r^(scale-2*A)
    let high := highExterior G T cap
    ∃ pairs, Valid G T pairs ∧ high ⊆ used pairs ∧
      (∀ e ∈ pairs, e.1 ∉ high ∨ e.2 ∉ high) ∧ T.card ≤ pairs.card+(D+1) ∧ pairs.card ≤ target ∧
      (maximum G T pairs ∨ target ≤ pairs.card+high.card) := by
  let gap := C*r^(scale-4*A)
  let target := r^(scale-2*A)
  let cap := r^(scale-A)
  let high := highExterior G T cap
  let mass := C*r^(scale-3*A)
  have rPos : 0 < r := by omega
  have targetPos : 0 < target := Nat.pow_pos rPos
  have gapDegree : gap ≤ D :=
    (scaled_dyadic_power_le rPos (by omega : C ≤ r) (by omega : scale-4*A < scale)).trans degree
  have gapTarget : gap ≤ target :=
    scaled_dyadic_power_le rPos (by omega : C ≤ r) (by omega : scale-4*A < scale-2*A)
  have targetCap : 4*target ≤ cap :=
    scaled_dyadic_power_le rPos (by omega : 4 ≤ r) (by omega : scale-2*A < scale-A)
  have highCount : high.card ≤ mass := highExterior_scaled_bound T rPos scales boundary
  have gapMass : gap ≤ mass := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rPos (by omega))
  have sixMass : 6*mass ≤ target := by
    change 6*(C*r^(scale-3*A)) ≤ target
    rw [← Nat.mul_assoc]
    exact scaled_dyadic_power_le rPos rC (by omega : scale-3*A < scale-2*A)
  have bounded : T.card ≤ 2*(D+1) := by change T.card ≤ D+1+gap at size; omega
  have coverBudget : 2*target+1+gap ≤ cap := by omega
  have countTarget : high.card ≤ target := by omega
  have room : T.card+high.card ≤ target+(D+1) := by
    change T.card ≤ D+1+gap at size
    omega
  have pool : 3*high.card+gap ≤ cap := by omega
  exact exists_block_pairing G T regular cap target gap bounded close coverBudget countTarget room pool

/-- The number of narrow columns and the number that must be assigned
are polynomially sublinear in the degree. -/
theorem eventually_narrow_geometry (scale A width C : Nat)
    (Apos : 0 < A) (widthPos : 0 < width) (scales : 4*A+width ≤ scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ {X : Type u} [DecidableEq X] {H : Graph X}
      (T : Finset X) (old : EdgeColoring H (Fin (D+1))),
      let r := dyadicDegreeRoot D scale
      let gap := C*r^(scale-4*A)
      let target := r^(scale-2*A)
      let cap := r^(scale-A)
      let cutoff := r^(scale-width)
      H.Regular D → D+1 ≤ T.card+gap → T.card ≤ D+1+gap →
      (∑ x ∈ T, (neighbors H x \ T).card) ≤ C*r^(2*scale-4*A) →
      ∃ pairs,
        let narrow := narrowColors old T pairs cutoff
        let omits := D+1-(T.card-pairs.card)
        Valid H T pairs ∧ highExterior H T cap ⊆ used pairs ∧
        (∀ e ∈ pairs, e.1 ∉ highExterior H T cap ∨ e.2 ∉ highExterior H T cap) ∧
        T.card ≤ pairs.card+(D+1) ∧ pairs.card ≤ target ∧
        narrow.card ≤ 4*C*r^(scale-4*A) ∧
        (omits < narrow.card → maximum H T pairs) ∧
        narrow.card-omits ≤ 8*C*r^(scale-4*A-width) := by
  have scalePos : 0 < scale := by omega
  obtain ⟨D₀,D₀pos,atLeast⟩ := eventually_dyadicDegreeRoot_ge scale (max 12 (6*C)) scalePos
  refine ⟨D₀,D₀pos,?_⟩
  intro D large V _ G T old
  let r := dyadicDegreeRoot D scale
  let gap := C*r^(scale-4*A)
  let target := r^(scale-2*A)
  let cap := r^(scale-A)
  let cutoff := r^(scale-width)
  dsimp only
  intro regular close size boundary
  change D+1 ≤ T.card+gap at close
  change T.card ≤ D+1+gap at size
  change (∑ x ∈ T, (neighbors G x \ T).card) ≤ C*r^(2*scale-4*A) at boundary
  have rPos : 0 < r := dyadicDegreeRoot_pos D scale
  have rLarge : max 12 (6*C) ≤ r := atLeast D large
  have r12 : 12 ≤ r := (le_max_left _ _).trans rLarge
  have rC : 6*C ≤ r := (le_max_right _ _).trans rLarge
  have degree : r^scale ≤ D := (dyadicDegreeRoot_power_bounds (D₀pos.trans_le large) scalePos).1
  obtain ⟨pairs,valid,covers,sides,units,small,kind⟩ :=
    exists_scaled_block_pairing T regular Apos (by omega) r12 rC degree close size boundary
  change pairs.card ≤ target at small
  let narrow := narrowColors old T pairs cutoff
  let omits := D+1-(T.card-pairs.card)
  have gapSmall : 4*gap ≤ D := by
    change 4*(C*r^(scale-4*A)) ≤ D
    rw [← Nat.mul_assoc]
    exact (scaled_dyadic_power_le rPos (by omega : 4*C ≤ r) (by omega)).trans degree
  have pairsSmall : 12*target ≤ D :=
    (scaled_dyadic_power_le rPos r12 (by omega : scale-2*A < scale)).trans degree
  have widthSmall : 4*cutoff ≤ D :=
    (scaled_dyadic_power_le rPos (by omega : 4 ≤ r) (by omega : scale-width < scale)).trans degree
  have narrowBound : narrow.card ≤ 4*C*r^(scale-4*A) := by
    have edgeBound := (narrowColors_card_mul_le_boundary old T pairs valid cutoff).trans boundary
    have lower : r^scale ≤ 4*(T.card-(cutoff+2*pairs.card)) := by omega
    have multiplied : narrow.card*r^scale ≤ (4*C*r^(scale-4*A))*r^scale := by
      calc
        _ ≤ narrow.card*(4*(T.card-(cutoff+2*pairs.card))) := Nat.mul_le_mul_left _ lower
        _ = 4*(narrow.card*(T.card-(cutoff+2*pairs.card))) := by ring
        _ ≤ 4*(C*r^(2*scale-4*A)) := Nat.mul_le_mul_left _ edgeBound
        _ = _ := by
          rw [show 2*scale-4*A=(scale-4*A)+scale by omega,pow_add]
          ring
    exact Nat.le_of_mul_le_mul_right multiplied (Nat.pow_pos rPos)
  have maximumIfNeeded (needed : omits < narrow.card) : maximum G T pairs := by
    rcases kind with best | largePairs
    · exact best
    · have high := highExterior_scaled_bound T rPos (by omega) boundary
      have narrowFc : narrow.card ≤ 4*gap := by simpa only [gap,Nat.mul_assoc] using narrowBound
      have adequate : 6*(C*r^(scale-3*A)) ≤ target := by
        rw [← Nat.mul_assoc]
        exact scaled_dyadic_power_le rPos rC (by omega : scale-3*A < scale-2*A)
      have gapBelow : gap ≤ C*r^(scale-3*A) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rPos (by omega))
      have room : narrow.card+T.card+(highExterior G T cap).card ≤ target+(D+1) := by
        change (highExterior G T cap).card ≤ C*r^(scale-3*A) at high
        omega
      exact False.elim ((Nat.not_le_of_lt needed) (narrow_le_omission_of_large G T largePairs room valid))
  have needBound : narrow.card-omits ≤ 8*C*r^(scale-4*A-width) := by
    by_cases keep : omits < narrow.card
    · have usedFits := Finset.card_le_card (used_subset valid)
      rw [used_card valid] at usedFits
      have eq : D+1+pairs.card-T.card=omits := by dsimp [omits]; omega
      have area := good_narrow_cells_lb regular old T pairs (maximumIfNeeded keep) narrow
      dsimp only at area
      rw [eq] at area
      have enough := area.trans (narrowRaw_card_le old T pairs cutoff)
      have many : r^scale ≤ 2*(T.card-3*pairs.card) := by omega
      have multiplied : (narrow.card-omits)*r^scale ≤ (8*C*r^(scale-4*A-width))*r^scale := by
        calc
          _ ≤ (narrow.card-omits)*(2*(T.card-3*pairs.card)) := Nat.mul_le_mul_left _ many
          _ = 2*((T.card-3*pairs.card)*(narrow.card-omits)) := by ring
          _ ≤ 2*(narrow.card*cutoff) := Nat.mul_le_mul_left _ enough
          _ ≤ 2*((4*C*r^(scale-4*A))*cutoff) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ narrowBound)
          _ = _ := by
            have sumEq : (scale-4*A)+(scale-width)=(scale-4*A-width)+scale := by omega
            dsimp [cutoff]
            rw [Nat.mul_assoc (4*C),← pow_add,sumEq,pow_add]
            ring
      exact Nat.le_of_mul_le_mul_right multiplied (Nat.pow_pos rPos)
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt keep)]
      exact Nat.zero_le _
  exact ⟨pairs,valid,covers,sides,units,small,narrowBound,maximumIfNeeded,needBound⟩

end
end WeakTotalColoring.DenseAssignments.ComplementMatching

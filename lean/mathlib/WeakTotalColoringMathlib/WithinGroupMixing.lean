import WeakTotalColoringMathlib.Theorem19OldColoring
import WeakTotalColoringMathlib.WithinGroupInitialAbsence
import WeakTotalColoringMathlib.WithinGroupSchedule

namespace WeakTotalColoring

open BinaryCoordinateMixing WithinGroupPalette OldColoringBasic GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} {G : Graph V} {D : Nat}

/-- The three group statistics used by the within-group Kempe schedule. -/
structure GroupedMissingColors [DecidableEq V] (regular : G.Regular D) (groups : PaletteGroups (D+1))
    (old : EdgeColoring G (Fin (D+1))) : Prop where
  codegree : ∀ x, let g := groups.groupOf (old.missingColor regular x)
    (PaletteGroups.codegreeSum old regular (groups.palette g) x : ℝ) ≤
      (1+1/100000:ℝ)*(groups.size g : ℝ)*D
  neighbors : ∀ x, let g := groups.groupOf (old.missingColor regular x)
    (PaletteGroups.neighborCount old regular (groups.palette g) x : ℝ) ≤
      (1+1/100000:ℝ)*(groups.size g : ℝ)
  pairs : ∀ v, (∑ g, ((PaletteGroups.orderedLeafPairs old regular (groups.palette g) v).card : ℝ) /
    groups.size g) ≤ (1+1/100000:ℝ)*D

theorem old_coloring_of_grouped_missing (regular : G.Regular D)
    (groups : PaletteGroups (D+1))
    (size : ∀ g, groups.size g = 2 ^ 160 ∨ groups.size g = 2 ^ 160 + 1)
    (old : EdgeColoring G (Fin (D+1)))
    (balance : letI : DecidableEq V := Classical.decEq V; GroupedMissingColors regular groups old)
    (D₂ : Nat) (large : 2 ^ 50 ≤ D) (largeGroup : 10000 * groupNeighborCap ≤ D)
    (rate : (12 : ℝ) * ((Nat.log2 D : ℝ)+1) ≤ (D : ℝ)/(2*10^18))
    (small : (D₂ : ℝ) ≤ (D : ℝ)/10^24) (codegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂) :
    OldColoringForTheorem19 G D regular := by
  classical
  let d : Word 160 := fun _ => false
  let start : State G D := ⟨old, neighbors G, fun v x h => (mem_neighbors G v x).mp h⟩
  let assign : V → Fin groups.count := fun x => groups.groupOf (start.missing regular x)
  let steps := schedule groups size d
  have largeWord : 10^6 ≤ 2^160 := by decide
  have Dpositive : 0 < D := Nat.lt_of_lt_of_le (by decide : 0 < 2^50) large
  have Dlarge : 10^6 ≤ D := (by decide : 10^6 ≤ 2^50).trans large
  have startBounds : start.Bounds regular (beforeSchedule steps (terminalProfile D))
      ((1+1/100000:ℝ)^2*D) (0.63210*D) (0.607*D) := by
    have reachableGroup (x : V) (c : Fin (D+1))
        (reachable : 0 < firstProbability groups size d 0 c (old.missingColor regular x)) :
        groups.groupOf c = groups.groupOf (old.missingColor regular x) := by
      by_contra outside
      have zero : firstProbability groups size d 0 c (old.missingColor regular x) = 0 :=
        probability_off_group groups size false d 0 outside
      rw [zero] at reachable
      exact (lt_irrefl 0 reachable)
    constructor
    · intro x c reachable
      rw [schedule_initial_profile] at reachable ⊢
      have sides := reachableGroup x c reachable
      apply initial_codegreePotential_le groups size old regular (by omega)
      rw [sides]
      exact balance.codegree x
    · intro x c reachable
      rw [schedule_initial_profile] at reachable ⊢
      have sides := reachableGroup x c reachable
      apply initial_occupancy groups size old regular largeWord d x c sides
      rw [sides]
      exact balance.codegree x
    · intro x
      rw [schedule_initial_profile]
      exact initial_absence groups size old regular largeWord Dlarge d x (balance.pairs x)
  have near (x : V) : ((neighbors G x).filter (fun y => assign y = assign x)).card ≤ groupNeighborCap := by
    let g := groups.groupOf (old.missingColor regular x)
    change ((neighbors G x).filter (fun y => groups.groupOf (old.missingColor regular y) = g)).card ≤ _
    rw [← groupNeighbor_eq_filter groups old regular g x]
    change PaletteGroups.neighborCount old regular (groups.palette g) x ≤ _
    have s : (groups.size g : ℝ) ≤ ((2^160+1 : Nat):ℝ) := by exact_mod_cast palette_size_upper groups size g
    have bound : (PaletteGroups.neighborCount old regular (groups.palette g) x : ℝ) ≤
        (groupNeighborCap : ℝ) := by
      calc
        _ ≤ (1+1/100000:ℝ)*(groups.size g : ℝ) := balance.neighbors x
        _ ≤ 2 * ((2^160+1 : Nat):ℝ) :=
          mul_le_mul (by norm_num) s (Nat.cast_nonneg _) (by norm_num)
        _ = _ := by simp only [groupNeighborCap, Nat.cast_mul, Nat.cast_ofNat]
    exact_mod_cast bound
  obtain ⟨last, _, facts⟩ := execute_basic_coloring regular groups.groupOf assign D₂ Dpositive large
    largeGroup rate small codegree steps
    (actual_schedule_geometry groups size (by decide) d regular Dpositive start balance.codegree)
    (schedule_width_lt groups size (by decide) d) (schedule_width_twice groups size d)
    start (fun _ => rfl) startBounds (fun x => by
      convert near x using 1
      congr 1
      ext y
      simp only [Finset.mem_filter])
  refine ⟨last.coloring, last.active, fun x => (facts x).1, ?_, fun x => (facts x).2.2.1⟩
  intro x
  norm_num at *
  exact (facts x).2.1

/-- Theorem 1.9 from an existence result for the balanced palette groups. -/
theorem theorem_1_9_of_grouped_missing (Dgroup : Nat)
    (construct : ∀ {V : Type u} (G : Graph V) (D : Nat), Dgroup ≤ D →
      ∀ regular : G.Regular D, letI : DecidableEq V := Classical.decEq V
        ∃ (groups : PaletteGroups (D+1)) (old : EdgeColoring G (Fin (D+1))),
          (∀ g, groups.size g = 2 ^ 160 ∨ groups.size g = 2 ^ 160 + 1) ∧
          GroupedMissingColors regular groups old) : Theorem19.{u} := by
  obtain ⟨Dabsence, absent⟩ := eventually_absence_rate
  let Dstart := max Dgroup (max Dabsence (max (2^50) (10000*groupNeighborCap)))
  apply theorem_1_9_of_old_coloring (muMax := (1:ℝ)/10^24) (by positivity) Dstart
  intro W H degree threshold regular lowCodegree
  classical
  have hGroup : Dgroup ≤ degree := (le_max_left _ _).trans threshold
  have hAbsent : Dabsence ≤ degree := (le_max_left _ _).trans ((le_max_right _ _).trans threshold)
  have hLarge : 2 ^ 50 ≤ degree :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans threshold))
  have hK : 10000*groupNeighborCap ≤ degree :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans threshold))
  obtain ⟨groups, old, size, quality⟩ := construct H degree hGroup regular
  let D₂ := degree/10^24
  have small : (D₂ : ℝ) ≤ (degree : ℝ)/10^24 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast Nat.div_mul_le_self degree (10^24)
  have codegree (x y : W) (distinct : x ≠ y) : H.codegree x y ≤ D₂ := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < (10:Nat)^24)).mpr
    have h : (H.codegree x y : ℝ) ≤ (degree : ℝ)/10^24 := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using lowCodegree x y distinct
    exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 10^24)).mp h
  exact old_coloring_of_grouped_missing regular groups size old quality D₂ hLarge hK (absent _ hAbsent) small codegree

end
end WeakTotalColoring

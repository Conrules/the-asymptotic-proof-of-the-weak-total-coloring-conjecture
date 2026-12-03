import WeakTotalColoringMathlib.WithinGroupGeometry
import WeakTotalColoringMathlib.WithinGroupIteration

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel OldColoringBasic
open scoped Classical
noncomputable section

universe u
variable {n D : Nat} {V : Type u} {G : Graph V} [DecidableEq V]
variable (groups : PaletteGroups (D+1))
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)

/-- The unprocessed coordinates in one binary pass, in chronological order. -/
def passStages (second : Bool) (r : Nat) : List (Stage D) :=
  if h : r < n then fairStage groups size second ⟨r,h⟩ :: passStages second (r+1)
  else []
termination_by n-r
decreasing_by omega

def schedule (d : Word n) : List (Stage D) :=
  passStages groups size false 0 ++ (exchangeStage groups size d :: passStages groups size true 0)

theorem pass_values (second : Bool) (d : Word n) (tail : List (Stage D)) (terminal : Profile D)
    (tailValue : (beforeSchedule tail terminal).value = probability groups size second d n)
    (r : Nat) (beforeEnd : r ≤ n) :
    (beforeSchedule (passStages groups size second r ++ tail) terminal).value =
      probability groups size second d r := by
  refine Nat.decreasingInduction (motive := fun r _ => (beforeSchedule
    (passStages groups size second r ++ tail) terminal).value = probability groups size second d r)
    ?_ ?_ beforeEnd
  · intro t ht ih
    rw [passStages, dif_pos ht, List.cons_append]
    funext c a
    change (((beforeSchedule (passStages groups size second (t+1) ++ tail) terminal).value c a) +
      (beforeSchedule (passStages groups size second (t+1) ++ tail) terminal).value c
        (partner groups size second ⟨t,ht⟩ a))/2 = _
    rw [ih]
    exact (probability_round groups size second d ⟨t,ht⟩ c a).symm
  · rw [passStages, dif_neg (Nat.lt_irrefl _), List.nil_append]
    exact tailValue

theorem second_pass_terminal (d : Word n) :
    (beforeSchedule ([] : List (Stage D)) (terminalProfile D)).value =
      probability groups size true d n := by
  funext c a
  exact (secondProbability_terminal groups size c a).symm

theorem exchange_suffix (d : Word n) :
    (beforeSchedule (exchangeStage groups size d :: passStages groups size true 0) (terminalProfile D)).value =
      probability groups size false d n := by
  have second := pass_values groups size true d [] (terminalProfile D) (second_pass_terminal groups size d) 0
    (Nat.zero_le _)
  rw [List.append_nil] at second
  funext c a
  change (beforeSchedule (passStages groups size true 0) (terminalProfile D)).value c
      (interchange groups size d a) = _
  rw [second]
  exact (firstProbability_end groups size d c a).symm

theorem schedule_initial_profile (d : Word n) :
    (beforeSchedule (schedule groups size d) (terminalProfile D)).value =
      firstProbability groups size d 0 :=
  pass_values groups size false d _ _ (exchange_suffix groups size d) 0 (Nat.zero_le _)

theorem pass_geometry (maxRounds : n ≤ 160) (second : Bool) (d : Word n) (regular : G.Regular D)
    (positive : 0 < D) (initial : State G D)
    (initialCap : ∀ x, let g := groups.groupOf (initial.missing regular x)
      (PaletteGroups.codegreeSum initial.coloring regular (groups.palette g) x : ℝ) ≤
        (1+1/100000:ℝ)*(groups.size g : ℝ)*D)
    (tail : List (Stage D))
    (tailValue : (beforeSchedule tail (terminalProfile D)).value = probability groups size second d n)
    (tailGeometry : scheduleGeometry regular groups.groupOf
      (fun y => groups.groupOf (initial.missing regular y)) (terminalProfile D) tail)
    (r : Nat) (beforeEnd : r ≤ n) :
    scheduleGeometry regular groups.groupOf (fun y => groups.groupOf (initial.missing regular y)) (terminalProfile D)
      (passStages groups size second r ++ tail) := by
  refine Nat.decreasingInduction (motive := fun r _ =>
    scheduleGeometry regular groups.groupOf (fun y => groups.groupOf (initial.missing regular y)) (terminalProfile D)
      (passStages groups size second r ++ tail)) ?_ ?_ beforeEnd
  · intro t ht ih
    rw [passStages, dif_pos ht, List.cons_append]
    refine ⟨partner_group groups size second ⟨t,ht⟩, ?_, ih⟩
    exact actual_fair_geometry groups size maxRounds second d ⟨t,ht⟩ regular positive initial initialCap _
      (pass_values groups size second d tail (terminalProfile D) tailValue (t+1) ht)
  · rw [passStages, dif_neg (Nat.lt_irrefl _), List.nil_append]
    exact tailGeometry

theorem actual_schedule_geometry (maxRounds : n ≤ 160) (d : Word n) (regular : G.Regular D)
    (positive : 0 < D) (initial : State G D)
    (initialCap : ∀ x, let g := groups.groupOf (initial.missing regular x)
      (PaletteGroups.codegreeSum initial.coloring regular (groups.palette g) x : ℝ) ≤
        (1+1/100000:ℝ)*(groups.size g : ℝ)*D) :
    scheduleGeometry regular groups.groupOf (fun y => groups.groupOf (initial.missing regular y))
      (terminalProfile D) (schedule groups size d) := by
  apply pass_geometry groups size maxRounds false d regular positive initial initialCap _
    (exchange_suffix groups size d) ?_ 0 (Nat.zero_le _)
  refine ⟨interchange_group groups size d, ?_, ?_⟩
  · intro j h
    cases h
  · have second := pass_geometry groups size maxRounds true d regular positive initial initialCap []
      (second_pass_terminal groups size d) trivial 0 (Nat.zero_le _)
    rwa [List.append_nil] at second

theorem fairWidths_pass (second : Bool) (r : Nat) (beforeEnd : r ≤ n) :
    fairWidths (passStages groups size second r) = (List.range (n-r)).reverse := by
  refine Nat.decreasingInduction (motive := fun r _ => fairWidths (passStages groups size second r) =
    (List.range (n-r)).reverse) ?_ ?_ beforeEnd
  · intro t ht ih
    have parts : n-t = (n-(t+1))+1 := by omega
    rw [passStages, dif_pos ht, parts, List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.cons_append, List.nil_append]
    change (n-(t+1)) :: fairWidths (passStages groups size second (t+1)) =
      (n-(t+1)) :: (List.range (n-(t+1))).reverse
    exact congrArg (List.cons (n-(t+1))) ih
  · rw [passStages, dif_neg (Nat.lt_irrefl _), Nat.sub_self]
    rfl

theorem fairWidths_schedule (d : Word n) :
    fairWidths (schedule groups size d) = (List.range n).reverse ++ (List.range n).reverse := by
  unfold schedule
  have append (a b : List (Stage D)) : fairWidths (a++b) = fairWidths a ++ fairWidths b := by
    simp [fairWidths]
  rw [append, fairWidths_pass groups size false 0 (Nat.zero_le _), Nat.sub_zero]
  have drop : fairWidths (exchangeStage groups size d :: passStages groups size true 0) =
      fairWidths (passStages groups size true 0) := rfl
  rw [drop, fairWidths_pass groups size true 0 (Nat.zero_le _), Nat.sub_zero]

theorem schedule_width_lt (maxRounds : n ≤ 160) (d : Word n) :
    ∀ j ∈ fairWidths (schedule groups size d), j < 160 := by
  intro j hj
  rw [fairWidths_schedule] at hj
  have lt : j < n := by simpa only [List.mem_append, or_self, List.mem_reverse, List.mem_range] using hj
  exact lt.trans_le maxRounds

theorem schedule_width_twice (d : Word n) (j : Nat) :
    (fairWidths (schedule groups size d)).count j ≤ 2 := by
  have nodup : ((List.range n).reverse).Nodup := List.nodup_reverse.mpr List.nodup_range
  have count := List.nodup_iff_count_le_one.mp nodup j
  rw [fairWidths_schedule, List.count_append]
  omega

end
end WeakTotalColoring.WithinGroupPalette

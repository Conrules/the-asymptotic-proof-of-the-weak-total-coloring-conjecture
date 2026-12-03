import WeakTotalColoringMathlib.WithinGroupInitialBounds
import WeakTotalColoringMathlib.WithinGroupProcess

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel OldColoringBasic
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D : Nat} {V : Type u} {G : Graph V} [DecidableEq V]
variable (groups : PaletteGroups (D+1))
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)

def fairStage (second : Bool) (i : Fin n) : Stage D where
  pairing := partner groups size second i
  involutive := partner_involutive groups size second i
  widthIndex := some (n-(i.val+1))

def exchangeStage (d : Word n) : Stage D where
  pairing := interchange groups size d
  involutive := interchange_involutive groups size d
  widthIndex := none

theorem width_eq_pow (i : Fin n) : width i = (2 : ℝ)^(n-(i.val+1)+1) := by
  have hi := i.isLt
  have key : n-(i.val+1)+1 = n-i.val := by omega
  rw [key, width, Nat.cast_pow, Nat.cast_ofNat]

theorem future_swing (second : Bool) (d : Word n) (i : Fin n) (c a : Fin (D+1)) :
    |probability groups size second d (i.val+1) c a -
      probability groups size second d (i.val+1) c (partner groups size second i a)| ≤ 2/width i := by
  let f := probability groups size second d (i.val+1) c
  by_cases varies : f a ≠ f (partner groups size second i a)
  · have moves : partner groups size second i a ≠ a := fun eq => varies (by rw [eq])
    obtain ⟨_, b, lab, narrow | wide⟩ := probability_varying_profile groups size second d i c a varies
    · obtain ⟨target, _, _, prof⟩ := narrow
      have next : label groups size (partner groups size second i a) = some (flipWord i b) := by
        rw [partner_label_of_moves groups size second i a moves, lab]
        rfl
      rw [prof, binaryVector_of_group groups size rfl lab,
        binaryVector_of_group groups size (partner_group groups size second i a) next]
      exact ordinaryKernel_swing i target b
    · rw [wide]
      refine (complementVector_swing groups size second d i a b lab moves).trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le zero_lt_one (width_one i))
      have h : (1 : ℝ) ≤ ((2^n : Nat):ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by decide)
      exact le_mul_of_one_le_right (zero_le_one.trans (width_one i)) h
  · have eq : f a = f (partner groups size second i a) := Classical.not_not.mp varies
    change |f a - f (partner groups size second i a)| ≤ _
    rw [eq, sub_self, abs_zero]
    exact div_nonneg (by norm_num) (zero_le_one.trans (width_one i))

theorem missingGroup_eq_of_inGroups (regular : G.Regular D) (initial current : State G D)
    (same : current.inGroups regular groups.groupOf (fun y => groups.groupOf (initial.missing regular y)))
    (g : Fin groups.count) :
    missingGroup groups current.coloring regular g = missingGroup groups initial.coloring regular g := by
  ext x
  rw [mem_missingGroup, mem_missingGroup, same x]

theorem actual_fair_geometry (maxRounds : n ≤ 160) (second : Bool) (d : Word n) (i : Fin n)
    (regular : G.Regular D) (positive : 0 < D)
    (initial : State G D)
    (initialCap : ∀ x, let g := groups.groupOf (initial.missing regular x)
      (PaletteGroups.codegreeSum initial.coloring regular (groups.palette g) x : ℝ) ≤
        (1+1/100000:ℝ)*(groups.size g : ℝ)*D)
    (future : Profile D)
    (profile : future.value = probability groups size second d (i.val+1)) :
    (fairStage groups size second i).Geometry future regular groups.groupOf
      (fun y => groups.groupOf (initial.missing regular y)) := by
  intro j which
  have exactJ : n-(i.val+1) = j := Option.some.inj which
  have hi := i.isLt
  refine ⟨by omega, ?_, ?_⟩
  · intro c a
    rw [profile, ← exactJ, ← width_eq_pow]
    exact future_swing groups size second d i c a
  · intro current consistent wBound coin
    let p := partner groups size second i
    let f := probability groups size second d (i.val+1)
    let rows := reachableRows current.coloring regular p f
    change (∑ r ∈ reachableRows current.coloring regular p future.value,
      coinWeight current.coloring regular p r.2 r.1 coin / D) ≤ 50
    rw [profile]
    change (∑ r ∈ rows, coinWeight current.coloring regular p r.2 r.1 coin / D) ≤ 50
    have cap (y : V) (g : Fin groups.count) (yg : y ∈ missingGroup groups current.coloring regular g) :
        (∑ x ∈ missingGroup groups current.coloring regular g, overlapWeight G x y) ≤
          2 * ((2^n : Nat) : ℝ) * (1.001*D) := by
      have same := missingGroup_eq_of_inGroups groups regular initial current consistent g
      have yInit := (mem_missingGroup groups initial.coloring regular).mp (same ▸ yg)
      have groupBound := initialCap y
      change (PaletteGroups.codegreeSum initial.coloring regular
        (groups.palette (groups.groupOf (initial.missing regular y))) y : ℝ) ≤ _ at groupBound
      rw [yInit] at groupBound
      rw [same]
      simp_rw [overlapWeight_symm (G := G) _ y]
      rw [codegreePotential_group_sum]
      refine groupBound.trans ?_
      have Nupper : (groups.size g : ℝ) ≤ 2 * ((2^n : Nat) : ℝ) := by
        have h : (groups.size g : ℝ) ≤ ((2^n : Nat) : ℝ) + 1 := by
          exact_mod_cast palette_size_upper groups size g
        have b : (1 : ℝ) ≤ ((2^n : Nat) : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by decide)
        linarith only [h,b]
      calc
        _ ≤ (1+1/100000:ℝ)*(2*((2^n : Nat):ℝ))*D := by gcongr
        _ ≤ _ := by
          have mono := mul_le_mul_of_nonneg_right (by norm_num : (1+1/100000:ℝ) ≤ 1.001)
            (show 0 ≤ (2*((2^n : Nat):ℝ))*D by positivity)
          nlinarith only [mono]
    have site (y : V) : ∑ r ∈ rows, overlapWeight G r.1 y *
        siteChange current.coloring regular p r.2 y ≤ 15*D := by
      obtain ⟨vectors, few, cover, shapes⟩ :=
        actual_column_shapes groups size current.coloring regular second d i y (cap y)
      apply site_column_le_of_group_shapes current.coloring regular p f y vectors few
        (width i) ((2^n : Nat) : ℝ) (width_one i) (by positivity) cover ?_ shapes
      intro r present
      have actual : r ∈ reachableRows current.coloring regular (fairStage groups size second i).pairing future.value := by
        rw [profile]
        exact present
      exact wBound r actual
    have col := coin_column_le current.coloring regular p rows Prod.fst Prod.snd
      (partner_involutive groups size second i) coin (15*D) (by positivity) site
    calc
      _ = (∑ r ∈ rows, coinWeight current.coloring regular p r.2 r.1 coin) / D := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ _ := by
        apply (div_le_iff₀ (by exact_mod_cast positive)).mpr
        linarith only [col, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

end
end WeakTotalColoring.WithinGroupPalette

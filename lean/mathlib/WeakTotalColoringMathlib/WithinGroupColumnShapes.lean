import WeakTotalColoringMathlib.WithinGroupColumns
import WeakTotalColoringMathlib.WithinGroupTargetVectors

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel OldColoringBasic KempeOccupancy
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D : Nat} {V : Type u} {G : Graph V} [DecidableEq V]
variable (groups : PaletteGroups (D+1))
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)
variable (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

def missingGroup (g : Fin groups.count) : Finset V :=
  G.vertices.toFinset.filter (fun x => groups.groupOf (old.missingColor regular x) = g)

theorem mem_missingGroup {g : Fin groups.count} {x : V} :
    x ∈ missingGroup groups old regular g ↔ groups.groupOf (old.missingColor regular x) = g := by
  simp [missingGroup, G.mem_vertices]

def parentCell (g : Fin groups.count) (i : Fin n) (target : Word n) : Finset V :=
  (missingGroup groups old regular g).filter (fun x =>
    ∃ w : Word n, label groups size (old.missingColor regular x) = some w ∧ Agree i.val w target)

omit [DecidableEq V] in
theorem preceding_probability (second : Bool) (d : Word n) (i : Fin n) (c : Fin (D+1)) (x : V) :
    preceding old regular (partner groups size second i)
      (probability groups size second d (i.val+1) c) x =
    probability groups size second d i.val c (old.missingColor regular x) :=
  (probability_round groups size second d i c (old.missingColor regular x)).symm

omit [DecidableEq V] in
theorem siteChange_probability (second : Bool) (d : Word n) (i : Fin n) (c : Fin (D+1)) (x : V) :
    siteChange old regular (partner groups size second i)
      (probability groups size second d (i.val+1) c) x =
    |probability groups size second d (i.val+1) c (old.missingColor regular x) -
      probability groups size second d (i.val+1) c (partner groups size second i (old.missingColor regular x))| :=
  rfl

theorem binaryVector_before (g : Fin groups.count) (i : Fin n) (target : Word n) (x : V) :
    binaryVector groups size g i.val target (old.missingColor regular x) =
      if x ∈ parentCell groups size old regular g i target then 1/width i else 0 := by
  by_cases inside : groups.groupOf (old.missingColor regular x) = g
  · cases hx : label groups size (old.missingColor regular x) with
    | none =>
      simp [binaryVector, parentCell, mem_missingGroup, inside, hx]
    | some b =>
      simp [binaryVector, parentCell, mem_missingGroup, ordinaryKernel, inside, hx, weight_eq_inv_width]
  · simp [binaryVector, parentCell, mem_missingGroup, inside]

theorem complementVector_swing (second : Bool) (d : Word n) (i : Fin n)
    (a : Fin (D+1)) (b : Word n) (ha : label groups size a = some b)
    (varies : partner groups size second i a ≠ a) :
    |complementVector groups size (groups.groupOf a) (i.val+1) d a -
      complementVector groups size (groups.groupOf a) (i.val+1) d (partner groups size second i a)| ≤
      2/(width i * ((2^n : Nat) : ℝ)) := by
  have next : label groups size (partner groups size second i a) = some (flipWord i b) := by
    rw [partner_label_of_moves groups size second i a varies, ha]
    rfl
  simp only [complementVector, partner_group, if_true, ha, next, passKernel]
  rw [show (1-ordinaryKernel (i.val+1) d b)*weight n -
     (1-ordinaryKernel (i.val+1) d (flipWord i b))*weight n =
     (ordinaryKernel (i.val+1) d (flipWord i b)-ordinaryKernel (i.val+1) d b)*weight n by ring,
    abs_mul, abs_sub_comm, abs_of_nonneg (weight_pos n).le]
  calc
    _ ≤ (2/width i)*weight n := mul_le_mul_of_nonneg_right (ordinaryKernel_swing i d b) (weight_pos n).le
    _ = _ := by rw [weight, remainingWeight_real_eq, div_mul_div_comm, mul_one]

/-- For an active endpoint, exactly the two binary halves and at most
one common first-pass vector can contribute to the column. -/
theorem actual_column_shapes (second : Bool) (d : Word n) (i : Fin n) (y : V)
    (cap : ∀ (g : Fin groups.count), y ∈ missingGroup groups old regular g →
      (∑ x ∈ missingGroup groups old regular g, overlapWeight G x y) ≤
        2 * ((2^n : Nat) : ℝ) * (1.001 * D)) :
    let p := partner groups size second i
    let future := probability groups size second d (i.val+1)
    ∃ vectors : Finset (Vector D), vectors.card ≤ 3 ∧
      (∀ r ∈ reachableRows old regular p future,
        siteChange old regular p r.2 y ≠ 0 → r.2 ∈ vectors) ∧
      (∀ f ∈ vectors,
        (∃ parent : Finset V, y ∈ parent ∧ (∃ c, future c = f) ∧
          (∀ x, preceding old regular p f x = if x ∈ parent then 1 / width i else 0) ∧
          siteChange old regular p f y ≤ 2 / width i) ∨
        (∃ group : Finset V, (∀ x, (x, f) ∈ reachableRows old regular p future → x ∈ group) ∧
          (∑ x ∈ group, overlapWeight G x y) ≤ 2 * ((2^n : Nat) : ℝ) * (1.001 * D) ∧
          siteChange old regular p f y ≤ 2 / (width i * ((2^n : Nat) : ℝ)))) := by
  let p := partner groups size second i
  let future := probability groups size second d (i.val+1)
  let a := old.missingColor regular y
  let g := groups.groupOf a
  let b := (label groups size a).getD (fun _ => false)
  let vectors : Finset (Vector D) :=
    (Finset.univ.filter (fun c => siteChange old regular p (future c) y ≠ 0)).image future
  let allowed : Finset (Vector D) :=
    {binaryVector groups size g (i.val+1) b, binaryVector groups size g (i.val+1) (flipWord i b),
      complementVector groups size g (i.val+1) d}
  have witness (f : Vector D) (entry : f ∈ vectors) :
      ∃ c, future c = f ∧ future c a ≠ future c (p a) := by
    obtain ⟨c, hc, eq⟩ := Finset.mem_image.mp entry
    have diff := (Finset.mem_filter.mp hc).2
    rw [siteChange_probability] at diff
    refine ⟨c, eq, ?_⟩
    exact fun same => diff (by simp only [future, p, a, same, sub_self, abs_zero])
  have subset : vectors ⊆ allowed := by
    intro f hf
    obtain ⟨c, eq, diff⟩ := witness f hf
    obtain ⟨_, b', lab, profile | profile⟩ :=
      probability_varying_profile groups size second d i c a diff
    · obtain ⟨target, _, shape | shape, atAll⟩ := profile
      · have eqB : b = b' := by simp [b, lab]
        have eqF := (atAll (i.val+1)).trans (binaryVector_eq_of_ordinaryKernel_eq groups size shape g)
        rw [← eqB] at eqF
        simp [allowed, ← eq, show future c = _ from eqF]
      · have eqB : b = b' := by simp [b, lab]
        have eqF := (atAll (i.val+1)).trans (binaryVector_eq_of_ordinaryKernel_eq groups size shape g)
        rw [← eqB] at eqF
        simp [allowed, ← eq, show future c = _ from eqF]
    · have eqF : future c = complementVector groups size g (i.val+1) d := profile (i.val+1)
      simp [allowed, ← eq, eqF]
  have allowedCard : allowed.card ≤ 3 := by
    apply (Finset.card_insert_le _ _).trans
    exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _
  refine ⟨vectors, (Finset.card_le_card subset).trans allowedCard, ?_, ?_⟩
  · intro r present changed
    obtain ⟨c, eq, _⟩ := (mem_reachableRows old regular p future r.1 r.2).mp present
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm ▸ changed⟩, eq⟩
  · intro f hf
    obtain ⟨c, eq, diff⟩ := witness f hf
    have moves : p a ≠ a := fun same => diff (by rw [same])
    obtain ⟨_, b', lab, narrow | wide⟩ :=
      probability_varying_profile groups size second d i c a diff
    · obtain ⟨target, agrees, _, atAll⟩ := narrow
      let parent := parentCell groups size old regular g i target
      have yParent : y ∈ parent := Finset.mem_filter.mpr
        ⟨(mem_missingGroup groups old regular).mpr rfl, ⟨b', lab, agrees⟩⟩
      refine Or.inl ⟨parent, yParent, ⟨c, eq⟩, ?_, ?_⟩
      · intro x
        rw [← eq, preceding_probability, atAll]
        exact binaryVector_before groups size old regular g i target x
      · have next : label groups size (p a) = some (flipWord i b') := by
          rw [partner_label_of_moves groups size second i a moves, lab]
          rfl
        rw [← eq, siteChange_probability, atAll,
          binaryVector_of_group groups size rfl lab,
          binaryVector_of_group groups size (partner_group groups size second i a) next]
        exact ordinaryKernel_swing i target b'
    · let group := missingGroup groups old regular g
      refine Or.inr ⟨group, ?_, cap g ((mem_missingGroup groups old regular).mpr rfl), ?_⟩
      · intro x atRow
        have positive := ((mem_reachableRows old regular p future x f).mp atRow).choose_spec.2
        rw [← eq, preceding_probability, wide] at positive
        apply (mem_missingGroup groups old regular).mpr
        by_contra outside
        simp [complementVector, g, outside] at positive
      · rw [← eq, siteChange_probability, wide]
        exact complementVector_swing groups size second d i a b' lab moves

end
end WeakTotalColoring.WithinGroupPalette

import WeakTotalColoringMathlib.NeutralSelection
import WeakTotalColoringMathlib.NeutralHeadSlack
import WeakTotalColoring.Rainbow
import WeakTotalColoring.MissingColor

namespace WeakTotalColoring.NeutralSelection

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u v w z
variable {V : Type u} {C : Type v} {B : Type w} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : Graph V) (missing : V → C) (block : V → B) (eligible : Finset V)

def selectedColor (rows : Finset V) (c : C) (bits : Bits V) : Bool :=
  ((rows.filter fun x => missing x = c).toList).any (fun x => kept G missing block eligible x bits)

theorem selectedColor_iff (rows : Finset V) (c : C) (bits : Bits V) :
    selectedColor G missing block eligible rows c bits = true ↔
      c ∈ keptColors G missing block eligible rows bits := by
  simp only [selectedColor, List.any_eq_true, Finset.mem_toList, keptColors, keptRows,
    Finset.mem_image, Finset.mem_filter, and_assoc]
  constructor <;> rintro ⟨x, h, h', h''⟩
  · exact ⟨x,h,h'',h'⟩
  · exact ⟨x,h,h'',h'⟩

theorem selectedColor_depends (rows : Finset V) (c : C) :
    FiniteProbability.DependsOn (selectedColor G missing block eligible rows c)
      (fun i => missing ((index V).symm i) = c) := by
  intro a b agree
  apply any_eq_of_agrees
  intro x hx
  have color := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  apply kept_depends G missing block eligible x a b
  intro i hi
  exact agree i (hi.trans color)

theorem selectedColor_mass_upper (rows : Finset V) (c : C) (K : Nat)
    (few : (rows.filter fun x => missing x = c).card ≤ K)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (law p p0 p1).mass (selectedColor G missing block eligible rows c) ≤ (K:Rat)*p := by
  let P := law (V := V) p p0 p1
  have compare (l : List V) : (l.map fun x => P.mass (kept G missing block eligible x)).sum ≤ (l.length:Rat)*p := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have first := kept_mass_upper G missing block eligible p p0 p1 x
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (add_comm _ _).le.trans (add_le_add ih first)
  let group := rows.filter fun x => missing x = c
  let events := group.toList.map (kept G missing block eligible)
  have bound := P.mass_any_le events
  have asList (bits : Bits V) :
      events.any (fun e => e bits) = selectedColor G missing block eligible rows c bits := by
    simp [events, selectedColor, group, List.any_map, Function.comp_def]
  rw [funext asList] at bound
  refine bound.trans ?_
  have h := compare group.toList
  rw [Finset.length_toList] at h
  have hk : (group.card : Rat) ≤ K := by exact_mod_cast few
  have subtotal : (events.map P.mass).sum ≤ (group.card : Rat)*p := by
    simpa only [events, List.map_map, Function.comp_def] using h
  exact subtotal.trans (mul_le_mul_of_nonneg_right hk p0)

theorem selected_joint (rows : Finset V) {x : V} {c : C} (different : missing x ≠ c)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (law p p0 p1).mass (fun bits => kept G missing block eligible x bits &&
        selectedColor G missing block eligible rows c bits) =
      (law p p0 p1).mass (kept G missing block eligible x)*
        (law p p0 p1).mass (selectedColor G missing block eligible rows c) := by
  unfold law
  exact mass_and_of_disjoint_coordinates _ _ _ _ _ (kept_depends G missing block eligible x)
    (selectedColor_depends G missing block eligible rows c)
    (fun _ h g => different (h.symm.trans g))

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
theorem expected_filter_count {Ω : Type z} {A : Type u} (P : FiniteProbability Ω) (s : Finset A)
    (f : A → Ω → Bool) :
    P.toReal.expectation (fun bits => ((s.filter fun a => f a bits).card : ℝ)) =
      ∑ a ∈ s, (P.mass (f a) : ℝ) := by
  have sum (bits : Ω) : ((s.filter fun a => f a bits).card : ℝ) =
      ∑ a ∈ s, if f a bits then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [sum, OccupancyPotential.expectation_sum, expectation_toReal_indicator]

theorem row_color_totals (rows : Finset V) (colors : Finset C) (t : B)
    (oneBlock : ∀ x ∈ rows, block x = t)
    (available : ∀ x ∈ rows, x ∈ eligible → missing x ∈ colors)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (∑ c ∈ colors, ((law p p0 p1).mass (selectedColor G missing block eligible rows c) : ℝ)) =
      ∑ x ∈ rows, ((law p p0 p1).mass (kept G missing block eligible x) : ℝ) := by
  rw [← expected_filter_count, ← expected_filter_count]
  apply congrArg (law (V := V) p p0 p1).toReal.expectation
  funext bits
  have eq : colors.filter (fun c => selectedColor G missing block eligible rows c bits) =
      keptColors G missing block eligible rows bits := by
    ext c
    rw [Finset.mem_filter, selectedColor_iff]
    apply and_iff_right_of_imp
    intro inColor
    obtain ⟨x, chosen, rfl⟩ := (mem_keptColors G missing block eligible rows bits c).mp inColor
    obtain ⟨row, hx⟩ := Finset.mem_filter.mp chosen
    exact available x row ((kept_eq_true G missing block eligible).mp hx).1
  rw [eq, keptColors_card G missing block eligible rows t oneBlock]
  rfl

def headMatching (old : EdgeColoring G C) (rows : Finset V) (colors : Finset C) (z : V)
    (allowed : V → C → Prop) : HeadMatching rows colors where
  cells := (rows ×ˢ colors).filter (fun e => allowed e.1 e.2 ∧ old.HeadCell e.1 e.2 z)
  inside := Finset.filter_subset _ _
  rowInjective := by
    intro a ha b hb same
    have first := (Finset.mem_filter.mp ha).2.2
    have other := (Finset.mem_filter.mp hb).2.2
    exact Prod.ext same (old.headCell_unique_color first (same ▸ other))
  colorInjective := by
    intro a ha b hb same
    have first := (Finset.mem_filter.mp ha).2.2
    have other := (Finset.mem_filter.mp hb).2.2
    exact Prod.ext (old.headCell_unique_row first (same ▸ other)) same

theorem expected_head_slack (old : EdgeColoring G C) (rows : Finset V) (colors : Finset C)
    (z : V) (allowed : V → C → Prop) (t : B)
    (balanced : colors.card = rows.card) (oneBlock : ∀ x ∈ rows, block x = t)
    (absent : ∀ x, old.IsMissing x (missing x))
    (available : ∀ x ∈ rows, x ∈ eligible → missing x ∈ colors)
    (K : Nat) (few : ∀ c ∈ colors, (rows.filter fun x => missing x = c).card ≤ K)
    (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    let P := law (V := V) p p0 p1
    let head := headMatching G old rows colors z allowed
    let μ := P.toReal.expectation (fun bits => ((keptRows G missing block eligible rows bits).card : ℝ))
    P.toReal.expectation (fun bits => (head.survivors (kept G missing block eligible)
      (selectedColor G missing block eligible rows) bits : ℝ)) ≤
      (rows.card : ℝ)-(2-(K:ℝ)*(p:ℝ))*μ-(1-((K:ℝ)+1)*(p:ℝ))*((rows.card:ℝ)-head.cells.card) := by
  let P := law (V := V) p p0 p1
  let head := headMatching G old rows colors z allowed
  let μ := P.toReal.expectation (fun bits => ((keptRows G missing block eligible rows bits).card : ℝ))
  have q0 : 0 ≤ (K:ℝ)*(p:ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast p0)
  have total : (∑ x ∈ rows, (P.mass (kept G missing block eligible x) : ℝ)) = μ :=
    (expected_filter_count P rows (kept G missing block eligible)).symm
  have joint (e : V×C) (included : e ∈ head.cells) : (P.mass (fun b => kept G missing block eligible e.1 b &&
          selectedColor G missing block eligible rows e.2 b) : ℝ) =
        (P.mass (kept G missing block eligible e.1) : ℝ)*
          (P.mass (selectedColor G missing block eligible rows e.2) : ℝ) := by
    obtain ⟨edge, color⟩ := (Finset.mem_filter.mp included).2.2
    have neq : missing e.1 ≠ e.2 := fun eq => absent e.1 z edge (color.trans eq.symm)
    exact_mod_cast selected_joint G missing block eligible rows neq p p0 p1
  have bound := head.expected_survivors_le balanced P (kept G missing block eligible)
    (selectedColor G missing block eligible rows) (p:ℝ) ((K:ℝ)*(p:ℝ)) μ q0
    (fun x _ => by exact_mod_cast kept_mass_upper G missing block eligible p p0 p1 x)
    (fun c hc => by exact_mod_cast selectedColor_mass_upper G missing block eligible rows c K (few c hc) p p0 p1)
    total ((row_color_totals G missing block eligible rows colors t oneBlock available p p0 p1).trans total) joint
  have rearrange : (p:ℝ)+(K:ℝ)*(p:ℝ) = ((K:ℝ)+1)*(p:ℝ) := by ring
  simpa only [rearrange] using bound

end
end WeakTotalColoring.NeutralSelection

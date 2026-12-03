import WeakTotalColoringMathlib.NeutralRates

namespace WeakTotalColoring.NeutralSelection

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : Graph V) (missing : V → C) (block : V → B) (eligible : Finset V)

def rowReads (x : V) : Finset V := insert x (competitors G missing block eligible x)

def reads (rows : Finset V) : Finset V := rows.biUnion (rowReads G missing block eligible)

omit [DecidableEq C] in
theorem agree_kept (x : V) (a b : Bits V)
    (agree : ∀ y ∈ rowReads G missing block eligible x, a (index V y) = b (index V y)) :
    kept G missing block eligible x a = kept G missing block eligible x b := by
  have own : a (index V x) = b (index V x) := agree x (Finset.mem_insert_self _ _)
  have other : isolated G missing block eligible x a = isolated G missing block eligible x b := by
    apply isolated_depends G missing block eligible x a b
    intro i hi
    have h := agree ((index V).symm i) (Finset.mem_insert_of_mem hi)
    simpa only [Equiv.apply_symm_apply] using h
  simp only [kept, own, other]

omit [DecidableEq C] in
theorem agree_in_rows (rows : Finset V) (a b : Bits V)
    (agree : ∀ y ∈ reads G missing block eligible rows, a (index V y) = b (index V y)) :
    ∀ x ∈ rows, kept G missing block eligible x a = kept G missing block eligible x b := by
  intro x hx
  apply agree_kept
  intro y hy
  exact agree y (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)

omit [Fintype V] [DecidableEq C] in
theorem reads_card_le (rows : Finset V) (K : Nat)
    (bound : ∀ x ∈ rows, (competitors G missing block eligible x).card ≤ 2*K) :
    (reads G missing block eligible rows).card ≤ rows.card*(2*K+1) := by
  calc
    _ ≤ ∑ x ∈ rows, (rowReads G missing block eligible x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ rows, (2*K+1) := Finset.sum_le_sum fun x hx =>
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (bound x hx) 1)
    _ = _ := by simp

omit [Fintype V] [DecidableEq C] in
theorem competitor_reverse {x y : V} (hx : x ∈ eligible)
    (competing : y ∈ competitors G missing block eligible x) :
    x ∈ competitors G missing block eligible y := by
  obtain ⟨_, ne, same, edge | localBlock⟩ := Finset.mem_filter.mp competing
  · exact Finset.mem_filter.mpr ⟨hx,ne.symm,same.symm,Or.inl (G.adj_symm edge)⟩
  · exact Finset.mem_filter.mpr ⟨hx,ne.symm,same.symm,Or.inr localBlock.symm⟩

def changedRows (rows : Finset V) (a b : Bits V) : Finset V :=
  rows.filter (fun x => kept G missing block eligible x a ≠ kept G missing block eligible x b)

omit [DecidableEq C] in
theorem changedRows_subset (rows : Finset V) (a b : Bits V) (y : V)
    (agree : ∀ i, i ≠ index V y → a i = b i) :
    changedRows G missing block eligible rows a b ⊆ rowReads G missing block eligible y := by
  intro x hx
  have changed := (Finset.mem_filter.mp hx).2
  have readsY : y ∈ rowReads G missing block eligible x := by
    by_contra missed
    apply changed
    apply agree_kept
    intro v hv
    apply agree
    intro h
    exact missed ((index V).injective h ▸ hv)
  rcases Finset.mem_insert.mp readsY with same | conflict
  · subst y
    exact Finset.mem_insert_self _ _
  · have active : x ∈ eligible := by
      by_contra omitted
      simp [kept, omitted] at changed
    exact Finset.mem_insert_of_mem (competitor_reverse G missing block eligible active conflict)

omit [DecidableEq C] in
theorem changedRows_card_le (rows : Finset V) (a b : Bits V) (y : V) (K : Nat)
    (bound : (competitors G missing block eligible y).card ≤ 2*K)
    (agree : ∀ i, i ≠ index V y → a i = b i) :
    (changedRows G missing block eligible rows a b).card ≤ 2*K+1 :=
  (Finset.card_le_card (changedRows_subset G missing block eligible rows a b y agree)).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right bound 1))

theorem selectedColor_eq_of_no_changed (rows : Finset V) (a b : Bits V) (c : C)
    (untouched : c ∉ (changedRows G missing block eligible rows a b).image missing) :
    selectedColor G missing block eligible rows c a = selectedColor G missing block eligible rows c b := by
  apply any_eq_of_agrees
  intro x member
  obtain ⟨inRows, eq⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp member)
  by_contra different
  exact untouched (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨inRows,different⟩,eq⟩)

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
theorem filter_card_diff_le {A : Type u} (s : Finset A) (f g : A → Bool) :
    |((s.filter fun x => f x).card : ℝ)-((s.filter fun x => g x).card : ℝ)| ≤
      ((s.filter fun x => f x ≠ g x).card : ℝ) := by
  let changes := s.filter fun x => f x ≠ g x
  have first : (s.filter fun x => f x) ⊆ (s.filter fun x => g x) ∪ changes := by
    intro x hx
    obtain ⟨atX, yes⟩ := Finset.mem_filter.mp hx
    by_cases no : g x = true
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨atX,no⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨atX,fun h => no (h ▸ yes)⟩)
  have second : (s.filter fun x => g x) ⊆ (s.filter fun x => f x) ∪ changes := by
    intro x hx
    obtain ⟨atX, yes⟩ := Finset.mem_filter.mp hx
    by_cases no : f x = true
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨atX,no⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨atX,fun h => no (h.symm ▸ yes)⟩)
  have upper : ((s.filter fun x => f x).card : ℝ) ≤ ((s.filter fun x => g x).card : ℝ)+changes.card := by
    exact_mod_cast (Finset.card_le_card first).trans (Finset.card_union_le _ _)
  have lower : ((s.filter fun x => g x).card : ℝ) ≤ ((s.filter fun x => f x).card : ℝ)+changes.card := by
    exact_mod_cast (Finset.card_le_card second).trans (Finset.card_union_le _ _)
  exact abs_le.mpr ⟨by linarith only [lower], by linarith only [upper]⟩

omit [DecidableEq C] in
theorem keptRows_oscillation (rows : Finset V) (a b : Bits V) (y : V) (K : Nat)
    (bound : (competitors G missing block eligible y).card ≤ 2*K)
    (agree : ∀ i, i ≠ index V y → a i = b i) :
    |((keptRows G missing block eligible rows a).card : ℝ)-
      ((keptRows G missing block eligible rows b).card : ℝ)| ≤ (2*K+1 : Nat) :=
  (filter_card_diff_le _ _ _).trans (by
    exact_mod_cast changedRows_card_le G missing block eligible rows a b y K bound agree)

theorem survivors_oscillation {rows : Finset V} {colors : Finset C} (head : HeadMatching rows colors)
    (a b : Bits V) (y : V) (K : Nat)
    (bound : (competitors G missing block eligible y).card ≤ 2*K)
    (agree : ∀ i, i ≠ index V y → a i = b i) :
    let count := head.survivors (kept G missing block eligible) (selectedColor G missing block eligible rows)
    |(count a : ℝ)-(count b : ℝ)| ≤ 2*(2*K+1 : Nat) := by
  let rowChange := changedRows G missing block eligible rows a b
  let colorChange := rowChange.image missing
  let removal := fun (w : Bits V) (e : V×C) => !(kept G missing block eligible e.1 w ||
    selectedColor G missing block eligible rows e.2 w)
  let cellChange := head.cells.filter (fun e => removal a e ≠ removal b e)
  let byRow := head.cells.filter (fun e => e.1 ∈ rowChange)
  let byColor := head.cells.filter (fun e => e.2 ∈ colorChange)
  have support : cellChange ⊆ byRow ∪ byColor := by
    intro e he
    obtain ⟨he',changed⟩ := Finset.mem_filter.mp he
    by_cases r : e.1 ∈ rowChange
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he',r⟩)
    · by_cases c : e.2 ∈ colorChange
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he',c⟩)
      · have rowEq : kept G missing block eligible e.1 a = kept G missing block eligible e.1 b := by
          by_contra no
          have inRows := (Finset.mem_product.mp (head.inside he')).1
          exact r (Finset.mem_filter.mpr ⟨inRows,no⟩)
        have colEq := selectedColor_eq_of_no_changed G missing block eligible rows a b e.2 c
        exact False.elim (changed (by simp only [removal,rowEq,colEq]))
  have rowCard : byRow.card ≤ rowChange.card := by
    rw [← Finset.card_image_of_injOn (head.rowInjective.mono (Finset.filter_subset _ _))]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun e he => (Finset.mem_filter.mp he).2))
  have colorCard : byColor.card ≤ colorChange.card := by
    rw [← Finset.card_image_of_injOn (head.colorInjective.mono (Finset.filter_subset _ _))]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun e he => (Finset.mem_filter.mp he).2))
  have h : rowChange.card ≤ 2*K+1 := changedRows_card_le G missing block eligible rows a b y K bound agree
  have cold : colorChange.card ≤ 2*K+1 := Finset.card_image_le.trans h
  have total : cellChange.card ≤ 2*(2*K+1) := by
    have small := (Finset.card_le_card support).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (rowCard.trans h) (colorCard.trans cold)))
    omega
  exact (filter_card_diff_le _ _ _).trans (by exact_mod_cast total)

end
end WeakTotalColoring.NeutralSelection

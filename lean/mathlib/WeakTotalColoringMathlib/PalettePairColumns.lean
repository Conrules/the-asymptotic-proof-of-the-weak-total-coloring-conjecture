import WeakTotalColoringMathlib.PaletteSplitPairBounds

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))
    (parent : V → A) (active : A → Prop) (sideSize : A → Bool → ℝ)

def otherLeaves (G : Graph V) (parent : V → A) (v x : V) : Finset V :=
  (neighbors G v).filter (fun y => y ≠ x ∧ parent y = parent x)

def pairAtEndpoint (G : Graph V) (D : ℕ) (parent : V → A) (active : A → Prop)
    (sideSize : A → Bool → ℝ) (v x : V) (b : Bool) : ℝ :=
  ∑ p ∈ splitPairs G parent active v, pairCoeff D parent sideSize (p,b) *
    ((if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0))

private theorem firstPairFiber (v x : V) :
    (splitPairs G parent active v).filter (fun p => p.1 = x) =
      if x ∈ neighbors G v ∧ active (parent x) then (otherLeaves G parent v x).image (fun y => (x,y)) else ∅ := by
  ext p
  obtain ⟨a,b⟩ := p
  have hAdj : a ∈ neighbors G v ∧ b ∈ neighbors G v ↔ (a,b) ∈ (neighbors G v).product (neighbors G v) := by
    change _ ↔ (a,b) ∈ (neighbors G v ×ˢ neighbors G v)
    exact ⟨fun h => Finset.mem_product.mpr h, fun h => Finset.mem_product.mp h⟩
  by_cases elig : x ∈ neighbors G v ∧ active (parent x)
  · rw [if_pos elig]
    simp only [splitPairs, Finset.mem_filter, ← hAdj, otherLeaves, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hb⟩, hn, he, _⟩, rfl⟩
      exact ⟨b,⟨hb,hn.symm,he.symm⟩,rfl,rfl⟩
    · rintro ⟨y,⟨hy,hn,he⟩,rfl,rfl⟩
      exact ⟨⟨⟨elig.1,hy⟩,hn.symm,he.symm,elig.2⟩,rfl⟩
  · rw [if_neg elig]
    simp only [splitPairs, Finset.mem_filter, ← hAdj, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨ha,_⟩,_,_,h⟩,rfl⟩
    exact elig ⟨ha,h⟩

private theorem secondPairFiber (v x : V) :
    (splitPairs G parent active v).filter (fun p => p.2 = x) =
      if x ∈ neighbors G v ∧ active (parent x) then (otherLeaves G parent v x).image (fun y => (y,x)) else ∅ := by
  ext p
  obtain ⟨a,b⟩ := p
  have hAdj : a ∈ neighbors G v ∧ b ∈ neighbors G v ↔ (a,b) ∈ (neighbors G v).product (neighbors G v) := by
    change _ ↔ (a,b) ∈ (neighbors G v ×ˢ neighbors G v)
    exact ⟨fun h => Finset.mem_product.mpr h, fun h => Finset.mem_product.mp h⟩
  by_cases elig : x ∈ neighbors G v ∧ active (parent x)
  · rw [if_pos elig]
    simp only [splitPairs, Finset.mem_filter, ← hAdj, otherLeaves, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha,_⟩,hn,he,_⟩,rfl⟩
      exact ⟨a,⟨ha,hn,he⟩,rfl,rfl⟩
    · rintro ⟨y,⟨hy,hn,he⟩,rfl,rfl⟩
      exact ⟨⟨⟨hy,elig.1⟩,hn,he,he.symm ▸ elig.2⟩,rfl⟩
  · rw [if_neg elig]
    simp only [splitPairs, Finset.mem_filter, ← hAdj, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨_,hb⟩,_,he,h⟩,rfl⟩
    exact elig ⟨hb,he ▸ h⟩

/-- Charge either ordered endpoint of a pair to its other leaves. -/
theorem pairAtEndpoint_eq (v x : V) (b : Bool) :
    pairAtEndpoint G D parent active sideSize v x b =
      if x ∈ neighbors G v ∧ active (parent x) then
        2 * ((otherLeaves G parent v x).card : ℝ) / ((D : ℝ) * sideSize (parent x) b) else 0 := by
  unfold pairAtEndpoint
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, firstPairFiber parent active v x, secondPairFiber parent active v x]
  by_cases elig : x ∈ neighbors G v ∧ active (parent x)
  · simp only [if_pos elig]
    let L := otherLeaves G parent v x
    let h := 1 / ((D : ℝ) * sideSize (parent x) b)
    have first : (∑ p ∈ L.image (fun y => (x,y)), pairCoeff D parent sideSize (p,b)) = (L.card : ℝ) * h := by
      have hInj : Function.Injective (fun y : V => (x,y)) := fun _ _ he => congrArg Prod.snd he
      rw [Finset.sum_image hInj.injOn]
      change (∑ _ ∈ L, h) = _
      simp [Finset.sum_const, nsmul_eq_mul]
    have second : (∑ p ∈ L.image (fun y => (y,x)), pairCoeff D parent sideSize (p,b)) = (L.card : ℝ) * h := by
      have hInj : Function.Injective (fun y : V => (y,x)) := fun _ _ he => congrArg Prod.fst he
      rw [Finset.sum_image hInj.injOn]
      calc
        _ = ∑ _ ∈ L, h := by
          apply Finset.sum_congr rfl
          intro y hy
          have he := (Finset.mem_filter.mp hy).2.2
          change 1 / ((D : ℝ) * sideSize (parent y) b) = h
          rw [he]
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    change (∑ p ∈ L.image (fun y => (x,y)), pairCoeff D parent sideSize (p,b)) +
      (∑ p ∈ L.image (fun y => (y,x)), pairCoeff D parent sideSize (p,b)) = _
    rw [first,second]
    dsimp only [h,L]
    ring
  · simp [elig]

theorem pairEntry_as_endpoint_sum (v : V) (i : Coin (G := G) (D := D)) :
    pairEntry old regular partner parent active sideSize v i =
      ∑ x ∈ readEndpoints old regular partner i, ∑ b : Bool, pairAtEndpoint G D parent active sideSize v x b := by
  let endpoints := readEndpoints old regular partner i
  let pairs := splitPairs G parent active v
  let row := pairs ×ˢ (Finset.univ : Finset Bool)
  have hSingle (x : V) : endpointCharge old regular partner i x = ∑ y ∈ endpoints, (if x = y then (1 : ℝ) else 0) := by
    by_cases h : x ∈ endpoints <;> simp [endpointCharge, endpoints, h]
  have hTerm (q : (V × V) × Bool) :
      pairCoeff D parent sideSize q * (endpointCharge old regular partner i q.1.1 +
        endpointCharge old regular partner i q.1.2) =
        ∑ x ∈ endpoints, pairCoeff D parent sideSize q *
          ((if q.1.1 = x then 1 else 0) + (if q.1.2 = x then 1 else 0)) := by
    rw [hSingle, hSingle, ← Finset.sum_add_distrib, Finset.mul_sum]
  change (∑ q ∈ row, pairCoeff D parent sideSize q * (endpointCharge old regular partner i q.1.1 +
    endpointCharge old regular partner i q.1.2)) = _
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold row
  rw [Finset.sum_product, Finset.sum_comm]
  rfl

theorem pairAtEndpoint_total_le_sixteen (hD : 0 < D) (parentSize : A → ℝ)
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (codegreeMass : ∀ x, active (parent x) →
      (∑ v ∈ neighbors G x, ((otherLeaves G parent v x).card : ℝ)) ≤ 2 * (D : ℝ) * parentSize (parent x))
    (x : V) (b : Bool) :
    (∑ v ∈ G.vertices.toFinset, pairAtEndpoint G D parent active sideSize v x b) ≤ 16 := by
  by_cases hAct : active (parent x)
  · have hNeighbor : (G.vertices.toFinset.filter (fun v => x ∈ neighbors G v)) = neighbors G x := by
      ext v
      rw [Finset.mem_filter, mem_neighbors, mem_neighbors]
      exact ⟨fun h => G.adj_symm h.2, fun h => ⟨List.mem_toFinset.mpr (G.mem_vertices v), G.adj_symm h⟩⟩
    simp_rw [pairAtEndpoint_eq, hAct, and_true]
    rw [← Finset.sum_filter, hNeighbor]
    have hScale : (∑ v ∈ neighbors G x, 2 * ((otherLeaves G parent v x).card : ℝ) /
        ((D : ℝ) * sideSize (parent x) b)) =
        2 * (∑ v ∈ neighbors G x, ((otherLeaves G parent v x).card : ℝ)) /
          ((D : ℝ) * sideSize (parent x) b) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [hScale]
    have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
    apply (div_le_iff₀ (mul_pos hDR (positive _ _))).mpr
    calc
      _ ≤ 2 * (2 * (D : ℝ) * parentSize (parent x)) := mul_le_mul_of_nonneg_left (codegreeMass x hAct) (by norm_num)
      _ = (4 * (D : ℝ)) * parentSize (parent x) := by ring
      _ ≤ (4 * (D : ℝ)) * (4 * sideSize (parent x) b) := mul_le_mul_of_nonneg_left (largeSide _ hAct _) (by positivity)
      _ = _ := by ring
  · simp [pairAtEndpoint_eq,hAct]

theorem pairEntry_column_le_sixty_four (hD : 0 < D) (hInv : Function.Involutive partner) (parentSize : A → ℝ)
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (codegreeMass : ∀ x, active (parent x) →
      (∑ v ∈ neighbors G x, ((otherLeaves G parent v x).card : ℝ)) ≤ 2 * (D : ℝ) * parentSize (parent x))
    (i : Coin (G := G) (D := D)) :
    (∑ v ∈ G.vertices.toFinset, pairEntry old regular partner parent active sideSize v i) ≤ 64 := by
  let endpoints := readEndpoints old regular partner i
  simp_rw [pairEntry_as_endpoint_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ endpoints, (32 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Bool, (16 : ℝ) := Finset.sum_le_sum (fun b _ =>
          pairAtEndpoint_total_le_sixteen parent active sideSize hD parentSize positive largeSide codegreeMass x b)
        _ = _ := by norm_num [Finset.sum_const]
    _ ≤ _ := by
      have hCard : (endpoints.card : ℝ) ≤ 2 := by exact_mod_cast readEndpoints_card_le old regular partner hInv i
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith only [hCard]

theorem pairEntry_le_thirty_two_over_size (hD : 0 < D) (hInv : Function.Involutive partner)
    (s : ℝ) (sPos : 0 < s) (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, s ≤ 4 * sideSize a b) (v : V)
    (i : Coin (G := G) (D := D)) :
    pairEntry old regular partner parent active sideSize v i ≤ 32 / s := by
  have hLocal (x : V) (b : Bool) : pairAtEndpoint G D parent active sideSize v x b ≤ 8 / s := by
    rw [pairAtEndpoint_eq]
    split
    · rename_i hAct
      have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
      have hCard : ((otherLeaves G parent v x).card : ℝ) ≤ D := by
        have h := Finset.card_filter_le (s := neighbors G v)
          (p := fun y => y ≠ x ∧ parent y = parent x)
        unfold otherLeaves
        rw [neighbors_card, regular v] at h
        exact_mod_cast h
      apply (div_le_iff₀ (mul_pos hDR (positive _ _))).mpr
      have hs := (le_div_iff₀ sPos).mpr (show (1 : ℝ) * s ≤ 4 * sideSize (parent x) b by
        simpa only [one_mul] using largeSide _ hAct.2 b)
      calc
        _ ≤ 2 * (D : ℝ) := mul_le_mul_of_nonneg_left hCard (by norm_num)
        _ ≤ (2 * (D : ℝ)) * ((4 * sideSize (parent x) b) / s) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (D : ℝ) by positivity)
        _ = _ := by ring
    · positivity
  let endpoints := readEndpoints old regular partner i
  rw [pairEntry_as_endpoint_sum]
  calc
    _ ≤ ∑ _ ∈ endpoints, (16 / s : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ ≤ ∑ _ : Bool, (8 / s : ℝ) := Finset.sum_le_sum (fun b _ => hLocal x b)
        _ = _ := by simp [Finset.sum_const]; ring
    _ = (endpoints.card : ℝ) * (16 / s) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (16 / s) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast readEndpoints_card_le old regular partner hInv i) (by positivity)
    _ = _ := by ring

end
end WeakTotalColoring.PaletteAveraging

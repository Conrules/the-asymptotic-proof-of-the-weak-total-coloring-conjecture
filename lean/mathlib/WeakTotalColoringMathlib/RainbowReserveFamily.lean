import WeakTotalColoringMathlib.RainbowReserveDeletion

namespace WeakTotalColoring.Rainbow.PartialMatching

open scoped Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color]
variable {M reserve : Matrix Row Color Head}

private def appendFamily {i : Nat} (family : Fin i → Matrix.PerfectMatching M)
    (new : Matrix.PerfectMatching M) (j : Fin (i + 1)) : Matrix.PerfectMatching M :=
  Fin.lastCases (motive := fun _ => Matrix.PerfectMatching M) new family j

private theorem last_or_castSucc {i : Nat} (j : Fin (i + 1)) :
    j = Fin.last i ∨ ∃ k : Fin i, j = k.castSucc :=
  Fin.lastCases (motive := fun j => j = Fin.last i ∨ ∃ k : Fin i, j = k.castSucc)
    (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) j

omit [Fintype Row] [Fintype Color] in
private theorem append_disjoint {i : Nat} (family : Fin i → Matrix.PerfectMatching M)
    (new : Matrix.PerfectMatching M)
    (oldDisjoint : ∀ a b, a ≠ b → ∀ r, (family a).color r ≠ (family b).color r)
    (newDisjoint : ∀ a r, new.color r ≠ (family a).color r) :
    ∀ a b : Fin (i + 1), a ≠ b → ∀ r,
      (appendFamily family new a).color r ≠ (appendFamily family new b).color r := by
  intro a b different r
  rcases last_or_castSucc a with rfl | ⟨a', rfl⟩ <;> rcases last_or_castSucc b with rfl | ⟨b', rfl⟩
  · exact (different rfl).elim
  · simpa [appendFamily] using newDisjoint b' r
  · simpa [appendFamily] using (newDisjoint a' r).symm
  · have h : a' ≠ b' := fun eq => different (congrArg Fin.castSucc eq)
    simpa [appendFamily] using oldDisjoint a' b' h r

/-- Complete a fixed collection of disjoint partial matchings by
sharing a reserve palette. Deleting earlier perfect matchings costs
at most one reserve edge per vertex per matching. -/
theorem exists_disjoint_family_of_typical_reserve {Q N T K : Nat}
    (main : Fin Q → PartialMatching M)
    (mainDisjoint : ∀ i j, i ≠ j → Disjoint (main i).entries (main j).entries)
    (restricts : reserve.Restricts M) (proper : reserve.Proper) (palette : Finset Head)
    (reservePalette : ∀ r c h, reserve.Cell r c h → h ∈ palette)
    (mainPalette : ∀ i, Disjoint (main i).heads palette)
    (rowCard : Fintype.card Row = N) (columnCard : Fintype.card Color = N)
    (deficit : ∀ i, N ≤ (main i).entries.card + T)
    (d e : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ e)
    (degreesR : ∀ r, d * (N : ℝ) - e ≤ (rowDegree reserve r : ℝ))
    (degreesC : ∀ c, d * (N : ℝ) - e ≤ (columnDegree reserve c : ℝ))
    (codegrees : ∀ r s, r ≠ s → (rowCodegree reserve r s : ℝ) ≤ d ^ 2 * (N : ℝ) + e)
    (Kpos : 0 < K)
    (degreeMargin : ((K + 4 * T : Nat) : ℝ) ≤ d * (N : ℝ) - (e + Q))
    (scale : (N : ℝ) / (K : ℝ) + 3 * (e + Q) < d ^ 2 * (K : ℝ) / 4)
    (surplus : (((4 + 3 * T) * N : Nat) : ℝ) ≤ d * (K : ℝ) ^ 2 / 2) :
    M.HasDisjointRainbowMatchings Q := by
  have grow : ∀ i (fits : i ≤ Q), ∃ f : Fin i → Matrix.PerfectMatching M,
      (∀ a b, a ≠ b → ∀ r, (f a).color r ≠ (f b).color r) ∧
      ∀ j r, (r, (f j).color r, (f j).head r) ∈ (main (Fin.castLE fits j)).entries ∨
        reserve.Cell r ((f j).color r) ((f j).head r) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Fin.elim0, fun a => a.elim0, fun j => j.elim0⟩
    | succ i ih =>
      intro fits
      have oldFits : i ≤ Q := (Nat.le_succ i).trans fits
      obtain ⟨f, disjoint, origins⟩ := ih oldFits
      let index : Fin Q := Fin.castLE fits (Fin.last i)
      let old := main index
      let t := N - old.entries.card
      have upper : old.entries.card ≤ N := by
        rw [← old.rows_card, ← rowCard]
        exact Finset.card_le_univ _
      have size : old.entries.card + t = N := Nat.add_sub_of_le upper
      have t_le : t ≤ T := by
        have bound := deficit index
        change N ≤ old.entries.card + T at bound
        omega
      let nextReserve := avoidUsed reserve f
      have sub : nextReserve.Restricts reserve := avoidUsed_restricts reserve f
      have newIn : nextReserve.Restricts M := fun r c h cell => restricts r c h (sub r c h cell)
      have i_le : (i : ℝ) ≤ (Q : ℝ) := by exact_mod_cast oldFits
      have lowerR (r : Row) : d * (N : ℝ) - (e + Q) ≤ (rowDegree nextReserve r : ℝ) := by
        have changeLoss : (rowDegree reserve r : ℝ) ≤ (rowDegree nextReserve r : ℝ) + (i : ℝ) := by
          exact_mod_cast rowDegree_avoidUsed reserve f r
        linarith only [changeLoss, degreesR r, i_le]
      have lowerC (c : Color) : d * (N : ℝ) - (e + Q) ≤ (columnDegree nextReserve c : ℝ) := by
        have changeLoss : (columnDegree reserve c : ℝ) ≤ (columnDegree nextReserve c : ℝ) + (i : ℝ) := by
          exact_mod_cast columnDegree_avoidUsed reserve f c
        linarith only [changeLoss, degreesC c, i_le]
      have upperPair (r s : Row) (different : r ≠ s) :
          (rowCodegree nextReserve r s : ℝ) ≤ d ^ 2 * (N : ℝ) + (e + Q) := by
        have small : (rowCodegree nextReserve r s : ℝ) ≤ (rowCodegree reserve r s : ℝ) := by
          exact_mod_cast rowCodegree_avoidUsed reserve f r s
        have nonneg : (0 : ℝ) ≤ (Q : ℝ) := by positivity
        linarith only [small, codegrees r s different, nonneg]
      have nextMargins : ((K + 4 * t : Nat) : ℝ) ≤ d * (N : ℝ) - (e + Q) := by
        have inc : K + 4 * t ≤ K + 4 * T := by omega
        exact (show ((K + 4 * t : Nat) : ℝ) ≤ ((K + 4 * T : Nat) : ℝ) by exact_mod_cast inc).trans degreeMargin
      have nextSurplus : (((4 + 3 * t) * N : Nat) : ℝ) ≤ d * (K : ℝ) ^ 2 / 2 := by
        have inc : (4 + 3 * t) * N ≤ (4 + 3 * T) * N := Nat.mul_le_mul_right N (by omega)
        exact (show (((4 + 3 * t) * N : Nat) : ℝ) ≤ (((4 + 3 * T) * N : Nat) : ℝ) by exact_mod_cast inc).trans surplus
      obtain ⟨new, support⟩ := exists_perfect_of_typical_reserve nextReserve old newIn
        (Matrix.proper_restricts sub proper) palette (fun r c h cell => reservePalette r c h (sub r c h cell))
        (mainPalette index) rowCard columnCard size d (e + Q) d0 d1 (by positivity)
        lowerR lowerC upperPair Kpos nextMargins scale nextSurplus
      have cross (j : Fin i) (r : Row) : new.color r ≠ (f j).color r := by
        intro same
        rcases support r with fromMain | fromReserve
        · have equalHead : new.head r = (f j).head r := by
            have first : M r (new.color r) = some (new.head r) := new.selected r
            have second : M r ((f j).color r) = some ((f j).head r) := (f j).selected r
            rw [same] at first
            exact Option.some.inj (first.symm.trans second)
          rcases origins j r with otherMain | otherReserve
          · have distinct : index ≠ Fin.castLE oldFits j := by
              intro eq
              have vals : i = j.val := congrArg (fun x : Fin Q => x.val) eq
              exact (Nat.ne_of_lt j.isLt) vals.symm
            have other : (r, new.color r, new.head r) ∈ (main (Fin.castLE oldFits j)).entries := by
              simpa only [same, equalHead] using otherMain
            exact Finset.disjoint_left.mp (mainDisjoint index _ distinct) fromMain other
          · have forbidden : new.head r ∈ palette := equalHead ▸ reservePalette _ _ _ otherReserve
            have present : new.head r ∈ old.heads := Finset.mem_image_of_mem _ fromMain
            exact Finset.disjoint_left.mp (mainPalette index) present forbidden
        · exact ((avoidUsed_cell reserve f).mp fromReserve).2 j same.symm
      let joined := appendFamily f new
      refine ⟨joined, append_disjoint f new disjoint cross, ?_⟩
      intro j r
      rcases last_or_castSucc j with rfl | ⟨j, rfl⟩
      · rcases support r with fromMain | fromReserve
        · exact Or.inl (by simpa [joined, appendFamily, index] using fromMain)
        · exact Or.inr (by simpa [joined, appendFamily] using sub _ _ _ fromReserve)
      · have indexEq : Fin.castLE fits j.castSucc = Fin.castLE oldFits j := Fin.ext rfl
        simpa only [joined, appendFamily, Fin.lastCases_castSucc, indexEq] using origins j r
  obtain ⟨family, disjoint, _⟩ := grow Q (Nat.le_refl _)
  exact ⟨family, disjoint⟩

end
end WeakTotalColoring.Rainbow.PartialMatching

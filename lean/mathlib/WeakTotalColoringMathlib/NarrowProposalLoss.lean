import WeakTotalColoringMathlib.NarrowProposalLaw

namespace WeakTotalColoring.NarrowCells

noncomputable section
open scoped Classical BigOperators
open VirtualColoring GraphFinsets FiniteProbability

universe u
variable {B : Type u} {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool)
    (L : Layout B (Fin n) (Fin (D+1))) (sparse : Finset (Fin n)) (missing : Fin n → Fin (D+1))

inductive RawLoss where
  | head | color | neutral
  deriving DecidableEq, Repr

/-- The three potential losses depend directly on independent inputs at one source. -/
def RawLoss.hit (kind : RawLoss) (x : Fin n) (draw : NarrowDraw G bits M x)
    (cell : Cell (Fin n) (Fin (D+1))) : Prop :=
  match kind with
  | .head => NarrowCells.head old cell = some (drawnHead bits x draw.1)
  | .color => cell.2 = drawnColor old bits x draw.1 ∧ G.Adj x cell.1
  | .neutral => draw.2 = true ∧ cell.2 = missing x ∧ G.Adj x cell.1

def RawLoss.total (kind : RawLoss) (b : B) (ω : (x : Fin n) → NarrowDraw G bits M x) : ℕ :=
  ∑ x, cellHitCount (L.raw old b) sparse (kind.hit old bits missing) x (ω x)

theorem rawLoss_head_eq (b : B) (ω : (x : Fin n) → NarrowDraw G bits M x) :
    RawLoss.head.total old bits L sparse missing b ω =
      L.rawHeadLoss old sparse (proposalsOf old bits (fun x => (ω x).1)) b := by
  simp only [RawLoss.total,Layout.rawHeadLoss,cellHitCount,RawLoss.hit,Layout.cellsWithHead,proposalsOf]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg Finset.card
  ext cell
  simp only [Finset.mem_filter,RawLoss.hit]
  exact (Finset.mem_filter (p := fun e => head old e = some (drawnHead bits x (ω x).1)) (s := L.raw old b)).symm

theorem rawLoss_color_eq (b : B) (ω : (x : Fin n) → NarrowDraw G bits M x) :
    RawLoss.color.total old bits L sparse missing b ω =
      L.rawColorLoss old sparse (proposalsOf old bits (fun x => (ω x).1)) b := by
  simp only [RawLoss.total,Layout.rawColorLoss,cellHitCount,RawLoss.hit,Layout.cellsByNeighborColor,proposalsOf]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg Finset.card
  ext cell
  simp only [Finset.mem_filter,RawLoss.hit]
  exact (Finset.mem_filter (p := fun e => e.2 = drawnColor old bits x (ω x).1 ∧ G.Adj x e.1) (s := L.raw old b)).symm

theorem rawLoss_neutral_eq (b : B) (ω : (x : Fin n) → NarrowDraw G bits M x) :
    RawLoss.neutral.total old bits L sparse missing b ω =
      L.neutralLoss old sparse missing (fun x => (ω x).2) b := by
  simp only [RawLoss.total,cellHitCount]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Layout.neutralLoss]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hcoin : (ω x).2 = true
  · simp only [RawLoss.hit,Layout.cellsByNeighborColor,if_pos hcoin]
    apply congrArg Finset.card
    ext cell
    simp [RawLoss.hit,hcoin]
  · rw [if_neg hcoin]
    have eq : ((L.raw old b).filter (RawLoss.neutral.hit old bits missing x (ω x))) = ∅ := by
      ext cell
      simp [RawLoss.hit,hcoin]
    simp [eq]

private theorem sum_mass_le_card_mul {Ω : Fin n → Type*}
    (trials : (x : Fin n) → RealFiniteProbability (Ω x)) (s affected : Finset (Fin n))
    (event : (x : Fin n) → Ω x → Prop) (cap : ℝ)
    (inside : affected ⊆ s) (requiresAffected : ∀ x ∈ s, ∀ draw, event x draw → x ∈ affected)
    (massBound : ∀ x ∈ affected, (trials x).mass (event x) ≤ cap) :
    (∑ x ∈ s, (trials x).mass (event x)) ≤ (affected.card : ℝ) * cap := by
  have eq : (∑ x ∈ affected, (trials x).mass (event x)) = ∑ x ∈ s, (trials x).mass (event x) := by
    apply Finset.sum_subset inside
    intro x hs ha
    have no : event x = (fun _ => False) := funext fun draw => propext
      ⟨fun he => ha (requiresAffected x hs draw he), False.elim⟩
    rw [no]
    simp [RealFiniteProbability.mass]
  rw [← eq]
  calc
    _ ≤ ∑ _x ∈ affected, cap := Finset.sum_le_sum massBound
    _ = _ := by simp

variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
    (p : Fin n → Rat) (nonneg : ∀ x, 0 ≤ p x) (leOne : ∀ x, p x ≤ 1)

local notation "trials" => (fun x => FiniteProbability.toReal (narrowTrials bits nonempty timePositive p nonneg leOne x))

theorem head_hit_rate_le (cell : Cell (Fin n) (Fin (D+1))) {H : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (marginal : ∀ x, 1 / ((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (crossing : ∀ y, head old cell = some y → ((crossingHeads G bits y).toFinset ∩ sparse).card ≤ H) :
    (∑ x ∈ sparse, (trials x).mass (fun draw => RawLoss.head.hit old bits missing x draw cell)) ≤
      (H : ℝ) * ρ := by
  cases h : head old cell with
  | none =>
    have hNone (x : Fin n) : (fun draw => RawLoss.head.hit old bits missing x draw cell) =
        (fun _ : NarrowDraw G bits M x => False) := by funext draw; simp [RawLoss.hit,h]
    simp_rw [hNone,real_mass_false,Finset.sum_const_zero]
    positivity
  | some y =>
    let affected := (crossingHeads G bits y).toFinset ∩ sparse
    have hCard : (affected.card : ℝ) ≤ H := by exact_mod_cast crossing y h
    refine (sum_mass_le_card_mul trials sparse affected _ ρ ?_ ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hCard hρ)
    · exact Finset.inter_subset_right
    · intro x hx draw event
      have request : y = drawnHead bits x draw.1 := by simpa only [RawLoss.hit,h,Option.some.injEq] using event
      have entered : y ∈ crossingHeads G bits x := request.symm ▸ drawnHead_mem bits x draw.1
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (mem_crossingHeads_swap bits entered),hx⟩
    · intro x _
      have eq : (fun (draw : NarrowDraw G bits M x) => RawLoss.head.hit old bits missing x draw cell) =
          (fun draw => drawnHead bits x draw.1 = y) := by
        funext draw
        simp only [RawLoss.hit,h,Option.some.injEq,eq_comm]
      rw [eq]
      exact (narrowTrials_mass_head_le bits nonempty timePositive p nonneg leOne x y).trans (marginal x)

theorem color_hit_rate_le (cell : Cell (Fin n) (Fin (D+1))) {K : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (marginal : ∀ x, 1 / ((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (exterior : ((neighbors G cell.1) ∩ sparse).card ≤ K) :
    (∑ x ∈ sparse, (trials x).mass (fun draw => RawLoss.color.hit old bits missing x draw cell)) ≤
      (K : ℝ) * ρ := by
  let affected := neighbors G cell.1 ∩ sparse
  have hCard : (affected.card : ℝ) ≤ K := by exact_mod_cast exterior
  refine (sum_mass_le_card_mul trials sparse affected _ ρ ?_ ?_ ?_).trans
    (mul_le_mul_of_nonneg_right hCard hρ)
  · exact Finset.inter_subset_right
  · intro x hx draw hit
    exact Finset.mem_inter.mpr ⟨(mem_neighbors G _ _).mpr (G.adj_symm hit.2),hx⟩
  · intro x _
    apply le_trans _ ((narrowTrials_mass_color_le old bits nonempty timePositive p nonneg leOne x cell.2).trans (marginal x))
    exact (trials x).mass_mono_of_event_imp (fun _ hit => hit.1.symm)

theorem neutral_hit_rate_le (cell : Cell (Fin n) (Fin (D+1))) {K : ℕ} {θ : ℝ}
    (hθ : 0 ≤ θ) (marginal : ∀ x, (p x : ℝ) ≤ θ)
    (count : ((neighbors G cell.1 ∩ sparse).filter (fun x => missing x = cell.2)).card ≤ K) :
    (∑ x ∈ sparse, (trials x).mass (fun draw => RawLoss.neutral.hit old bits missing x draw cell)) ≤
      (K : ℝ) * θ := by
  let affected := (neighbors G cell.1 ∩ sparse).filter (fun x => missing x = cell.2)
  have hCard : (affected.card : ℝ) ≤ K := by exact_mod_cast count
  refine (sum_mass_le_card_mul trials sparse affected _ θ ?_ ?_ ?_).trans
    (mul_le_mul_of_nonneg_right hCard hθ)
  · intro x hx
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
  · intro x hx draw hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(mem_neighbors G _ _).mpr (G.adj_symm hit.2.2),hx⟩,hit.2.1.symm⟩
  · intro x _
    apply le_trans ((trials x).mass_mono_of_event_imp (fun _ hit => hit.1))
    rw [narrowTrials_mass_neutral]
    exact marginal x

end
end WeakTotalColoring.NarrowCells

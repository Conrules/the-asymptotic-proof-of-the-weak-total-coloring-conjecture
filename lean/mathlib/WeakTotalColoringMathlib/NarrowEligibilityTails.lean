import WeakTotalColoringMathlib.NarrowProposalLoss

namespace WeakTotalColoring.NarrowCells

noncomputable section
open scoped Classical BigOperators
open VirtualColoring GraphFinsets FiniteProbability PointChoices

universe u
variable {B : Type u} {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (L : Layout B (Fin n) (Fin (D+1))) (sparse : Finset (Fin n))
    (missing : Fin n → Fin (D+1))

def RawLoss.meanRate : RawLoss → ℝ
  | .head => 13 / 50
  | .color | .neutral => 1 / 50

def RawLoss.margin : RawLoss → ℝ
  | .head => 1 / 25
  | .color | .neutral => 1 / 50

def RawLoss.threshold (kind : RawLoss) : ℝ := kind.meanRate + kind.margin

def RawLoss.drawCap (kind : RawLoss) (L : Layout B (Fin n) (Fin (D+1))) (b : B) (width : ℕ) : ℕ :=
  max 1 (match kind with
    | .head => (L.narrowColors b).card
    | .color | .neutral => width)

def rawLossBad (kind : RawLoss) (b : B) (ω : (x : Fin n) → NarrowDraw G bits M x) : Bool :=
  decide (kind.threshold * ((L.raw old b).card : ℝ) ≤ (kind.total old bits L sparse missing b ω : ℝ))

theorem rawLoss_hit_card_le (kind : RawLoss) (b : B) (width : ℕ)
    (column : ∀ c, ((L.raw old b).filter (fun e => e.2 = c)).card ≤ width)
    (x : Fin n) (draw : NarrowDraw G bits M x) :
    ((L.raw old b).filter (kind.hit old bits missing x draw)).card ≤ kind.drawCap L b width := by
  cases kind with
  | head =>
    apply le_trans _ ((L.cellsWithHead_card_le old b (drawnHead bits x draw.1)).trans (le_max_right ..))
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
  | color =>
    apply le_trans _ ((column (drawnColor old bits x draw.1)).trans (le_max_right ..))
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2.1⟩
  | neutral =>
    apply le_trans _ ((column (missing x)).trans (le_max_right ..))
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2.2.1⟩

variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
    (p : Fin n → Rat) (nonneg : ∀ x, 0 ≤ p x) (leOne : ∀ x, p x ≤ 1)

local notation "trial" => narrowTrials bits nonempty timePositive p nonneg leOne

/-- The three rates are checked from crossing sparse counts, sparse neighbors
of good rows, and local multiplicities of the selected missing color. -/
theorem rawLoss_cell_rate (kind : RawLoss) (b : B) {H K Kmiss : ℕ} {ρ θ : ℝ}
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (rawMarginal : ∀ x, 1 / ((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (neutralMarginal : ∀ x, (p x : ℝ) ≤ θ)
    (headSources : ∀ y ∈ L.block b, ((crossingHeads G bits y).toFinset ∩ sparse).card ≤ H)
    (colorSources : ∀ x ∈ L.goodRows b, (neighbors G x ∩ sparse).card ≤ K)
    (neutralSources : ∀ x ∈ L.goodRows b, ∀ c,
      ((neighbors G x ∩ sparse).filter (fun v => missing v = c)).card ≤ Kmiss)
    (headRate : (H : ℝ) * ρ ≤ 13/50) (colorRate : (K : ℝ) * ρ ≤ 1/50)
    (missingRate : (Kmiss : ℝ) * θ ≤ 1/50) (cell : Cell (Fin n) (Fin (D+1))) (hc : cell ∈ L.raw old b) :
    (∑ x ∈ sparse, (trial x).toReal.mass (fun draw => kind.hit old bits missing x draw cell)) ≤ kind.meanRate := by
  obtain ⟨hr,_,hh⟩ := (L.mem_raw old b cell).mp hc
  cases kind
  · exact (head_hit_rate_le old bits sparse missing nonempty timePositive p nonneg leOne cell hρ rawMarginal
      (fun y h => headSources y (hh y h))).trans headRate
  · exact (color_hit_rate_le old bits sparse missing nonempty timePositive p nonneg leOne cell hρ rawMarginal
      (colorSources cell.1 hr)).trans colorRate
  · exact (neutral_hit_rate_le old bits sparse missing nonempty timePositive p nonneg leOne cell hθ neutralMarginal
      (neutralSources cell.1 hr cell.2)).trans missingRate

/-- The paper's three concrete failure probabilities on one block. -/
theorem rawLossBad_mass_le (kind : RawLoss) (b : B) (width : ℕ)
    (rawNonempty : (L.raw old b).Nonempty)
    (column : ∀ c, ((L.raw old b).filter (fun e => e.2 = c)).card ≤ width)
    (rates : ∀ cell ∈ L.raw old b,
      (∑ x ∈ sparse, (trial x).toReal.mass (fun draw => kind.hit old bits missing x draw cell)) ≤ kind.meanRate) :
    ((independentTrials trial).mass (rawLossBad old bits L sparse missing kind b) : ℝ) ≤
      Real.exp (-(kind.margin^2)*((L.raw old b).card : ℝ)/(2*(kind.drawCap L b width : ℝ)*kind.threshold)) := by
  have meanPos : 0 < kind.meanRate := by cases kind <;> norm_num [RawLoss.meanRate]
  have marginPos : 0 < kind.margin := by cases kind <;> norm_num [RawLoss.margin]
  have capPos : 0 < kind.drawCap L b width := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have h := cellHit_upper_tail (fun x => (trial x).toReal) (L.raw old b) sparse (kind.hit old bits missing)
    rawNonempty meanPos marginPos capPos rates
    (fun x _ draw => rawLoss_hit_card_le old bits L missing kind b width column x draw)
  have eq : ((independentTrials trial).mass (rawLossBad old bits L sparse missing (M := M) kind b) : ℝ) =
      (RealFiniteProbability.independentTrials (fun x => (trial x).toReal)).mass
        (fun a => kind.threshold * ((L.raw old b).card : ℝ) ≤
          ∑ x, (cellHitCount (L.raw old b) sparse (kind.hit old bits missing) x (a x) : ℝ)) := by
    rw [← mass_toReal (independentTrials trial) (rawLossBad old bits L sparse missing kind b)]
    have event :
        (fun a => rawLossBad old bits L sparse missing (M := M) kind b a = true) =
          fun a => kind.threshold * ((L.raw old b).card : ℝ) ≤
            ∑ x, (cellHitCount (L.raw old b) sparse (kind.hit old bits missing) x (a x) : ℝ) := by
      funext a
      simp only [rawLossBad,decide_eq_true_eq,RawLoss.total,Nat.cast_sum]
    rw [event]
    exact expectation_toReal_independentTrials trial _
  rw [eq]
  exact h

/-- Avoiding the three raw loss events leaves at least three fifths of the
raw cells eligible for the realized early sparse coloring. -/
theorem eligible_three_fifths_of_avoids (b : B) (ω : (x : Fin n) → NarrowDraw G bits M x)
    (early : Selection old)
    (origins : Layout.EarlyOrigins old sparse (proposalsOf old bits (fun x => (ω x).1)) missing (fun x => (ω x).2) early)
    (good : ∀ kind, rawLossBad old bits L sparse missing kind b ω = false) :
    (3/5 : ℝ) * ((L.raw old b).card : ℝ) ≤ (L.eligible old early b).card := by
  have lower := L.raw_le_eligible_add_potential_losses old sparse _ _ _ early origins b
  have hKind (kind : RawLoss) : (kind.total old bits L sparse missing b ω : ℝ) ≤
      kind.threshold * ((L.raw old b).card : ℝ) := by
    have notBad := of_decide_eq_false (good kind)
    exact (lt_of_not_ge notBad).le
  have hHead := hKind .head
  have hColor := hKind .color
  have hNeutral := hKind .neutral
  rw [rawLoss_head_eq] at hHead
  rw [rawLoss_color_eq] at hColor
  rw [rawLoss_neutral_eq] at hNeutral
  norm_num [RawLoss.threshold,RawLoss.meanRate,RawLoss.margin] at hHead hColor hNeutral
  have hLower : ((L.raw old b).card : ℝ) ≤ (L.eligible old early b).card +
      L.rawHeadLoss old sparse (proposalsOf old bits (fun x => (ω x).1)) b +
      L.rawColorLoss old sparse (proposalsOf old bits (fun x => (ω x).1)) b +
      L.neutralLoss old sparse missing (fun x => (ω x).2) b := by exact_mod_cast lower
  have hCard : 0 ≤ ((L.raw old b).card : ℝ) := Nat.cast_nonneg _
  linarith only [hHead,hColor,hNeutral,hLower,hCard]

end
end WeakTotalColoring.NarrowCells

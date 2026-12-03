import WeakTotalColoringMathlib.VirtualProposalRates
import WeakTotalColoringMathlib.VirtualRateApproximation

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators Classical
open FiniteProbability

noncomputable section

universe u

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D + 1)))
variable (bits : Fin n → Bool)

/-- The eligible sources for a specified color in one neighborhood. -/
def neighboringColorSites (x : Fin n) (c : Fin (D + 1)) : Finset (Fin n) :=
  ((ColorCut.cutNeighbors G x).filter fun w => decide (ColorCut.Eligible old bits w c)).toFinset

@[simp] theorem mem_neighboringColorSites (x w : Fin n) (c : Fin (D + 1)) :
    w ∈ neighboringColorSites old bits x c ↔ G.Adj x w ∧ ColorCut.Eligible old bits w c := by
  simp [neighboringColorSites, ColorCut.mem_cutNeighbors]

theorem card_neighboringColorSites (x : Fin n) (c : Fin (D + 1)) :
    (neighboringColorSites old bits x c).card =
      ColorCut.eligibleCount (ColorCut.testedSites old c (ColorCut.cutNeighbors G x)) bits := by
  have nd : ((ColorCut.cutNeighbors G x).filter fun w => decide (ColorCut.Eligible old bits w c)).Nodup :=
    (G.vertices_nodup.filter _).filter _
  unfold neighboringColorSites
  rw [List.toFinset_card_of_nodup nd, ColorCut.eligibleCount_testedSites_eq]

/-- The size information needed for the virtual retention estimates. -/
structure CutBalance (E : ℝ) : Prop where
  crossing : ∀ x, |((crossingHeads G bits x).length : ℝ) - (D : ℝ) / 2| ≤ E
  color : ∀ x c, |((neighboringColorSites old bits x c).card : ℝ) - (D : ℝ) / 2| ≤ E

theorem cutBalance_of_section5CutGood {Tag : Type u} [DecidableEq Tag] (tag : Fin n → Tag)
    (regular : G.Regular D) {K : Nat} {z : ℚ}
    (good : ColorCut.Section5CutGood old regular tag K z bits) :
    CutBalance old bits ((z : ℝ) + (K : ℝ) / 2) := by
  constructor
  · intro x
    have a := (Rat.cast_lt (K := ℝ)).mpr (good.1 x none)
    push_cast at a
    change |((crossingHeads G bits x).length : ℝ) -
      ((ColorCut.cutNeighbors G x).length : ℝ) / 2| < (z : ℝ) at a
    rw [show (ColorCut.cutNeighbors G x).length = D from regular x] at a
    exact a.le.trans (by linarith [Nat.cast_nonneg (α := ℝ) K])
  · intro x c
    have a := (Rat.cast_lt (K := ℝ)).mpr (good.2.1 x none c)
    push_cast at a
    change |(ColorCut.eligibleCount (ColorCut.testedSites old c (ColorCut.cutNeighbors G x)) bits : ℝ) -
      ((ColorCut.cutNeighbors G x).length : ℝ) / 2| < (z : ℝ) + (K : ℝ) / 2 at a
    rw [show (ColorCut.cutNeighbors G x).length = D from regular x, ← card_neighboringColorSites] at a
    exact a.le

theorem CutBalance.nonempty {E : ℝ} (good : CutBalance old bits E) (degree : 0 < D)
    (slack : E ≤ (D : ℝ) / 4) (x : Fin n) : 0 < (crossingHeads G bits x).length := by
  have d : (0 : ℝ) < D := by exact_mod_cast degree
  have h := (reciprocal_palette_bounds d slack (good.crossing x)).1
  exact_mod_cast h

private theorem sum_mem_finset (s t : Finset (Fin n)) (sub : t ⊆ s) :
    (∑ x ∈ s, if x ∈ t then (1 : ℝ) else 0) = (t.card : ℝ) := by
  rw [← Finset.sum_filter]
  have eq : (s.filter fun x => x ∈ t) = t := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨sub h, h⟩⟩
  rw [eq]
  simp

theorem requestCount_sum {x : Fin n} (nominated : RawDraw G bits M x) :
    (∑ w ∈ Finset.univ.erase x, (requestCount old bits w nominated : ℝ)) + 1 =
      ((neighboringColorSites old bits x (drawnColor old bits x nominated)).card : ℝ) +
        ((crossingHeads G bits (drawnHead bits x nominated)).length : ℝ) := by
  let sources := (crossingHeads G bits (drawnHead bits x nominated)).toFinset
  let colors := neighboringColorSites old bits x (drawnColor old bits x nominated)
  let domain := (Finset.univ : Finset (Fin n)).erase x
  have colorSub : colors ⊆ domain := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨Ne.symm (G.adj_ne ((mem_neighboringColorSites old bits x w _).mp hw).1),
      Finset.mem_univ _⟩
  have headSub : sources.erase x ⊆ domain := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ _⟩
  have get (w) (hw : w ∈ domain) :
      (requestCount old bits w nominated : ℝ) =
        (if w ∈ colors then 1 else 0) + (if w ∈ sources.erase x then 1 else 0) := by
    have hc : hasColorRequest old bits w nominated ↔ w ∈ colors :=
      (mem_neighboringColorSites old bits x w _).symm
    have hh : hasHeadRequest bits w nominated ↔ w ∈ sources.erase x := by
      have ne := (Finset.mem_erase.mp hw).1
      unfold hasHeadRequest sources
      rw [Finset.mem_erase, List.mem_toFinset, and_iff_right ne]
      exact ⟨mem_crossingHeads_swap bits, mem_crossingHeads_swap bits⟩
    unfold requestCount
    by_cases c : w ∈ colors <;> by_cases h : w ∈ sources.erase x <;> norm_num [hc, hh, c, h]
  have sumEq : (∑ w ∈ domain, (requestCount old bits w nominated : ℝ)) =
      (colors.card : ℝ) + ((sources.erase x).card : ℝ) := by
    rw [Finset.sum_congr rfl get, Finset.sum_add_distrib, sum_mem_finset _ _ colorSub, sum_mem_finset _ _ headSub]
  have source : x ∈ sources :=
    List.mem_toFinset.mpr (mem_crossingHeads_swap bits (drawnHead_mem bits x nominated))
  have card : (sources.card : ℝ) = ((crossingHeads G bits (drawnHead bits x nominated)).length : ℝ) := by
    rw [List.toFinset_card_of_nodup (crossingHeads_nodup bits _)]
  have sourced := Finset.card_erase_add_one source
  have sourceR : ((sources.erase x).card : ℝ) + 1 = (sources.card : ℝ) := by exact_mod_cast sourced
  change (∑ w ∈ domain, (requestCount old bits w nominated : ℝ)) + 1 = _
  rw [sumEq]
  linarith

theorem requestCount_sum_bounds (regular : G.Regular D) {E : ℝ} (good : CutBalance old bits E)
    {x : Fin n} (nominated : RawDraw G bits M x) :
    (∑ w ∈ Finset.univ.erase x, (requestCount old bits w nominated : ℝ)) ≤ 2 * (D : ℝ) ∧
    |(∑ w ∈ Finset.univ.erase x, (requestCount old bits w nominated : ℝ)) - (D : ℝ)| ≤ 2 * E + 1 := by
  have eq := requestCount_sum old bits nominated
  have colorD : (neighboringColorSites old bits x (drawnColor old bits x nominated)).card ≤ D :=
    (List.toFinset_card_le _).trans (List.filter_sublist.length_le.trans (le_of_eq (regular x)))
  have headD : (crossingHeads G bits (drawnHead bits x nominated)).length ≤ D :=
    List.filter_sublist.length_le.trans (le_of_eq (regular _))
  have cR : ((neighboringColorSites old bits x (drawnColor old bits x nominated)).card : ℝ) ≤ D := by exact_mod_cast colorD
  have hR : ((crossingHeads G bits (drawnHead bits x nominated)).length : ℝ) ≤ D := by exact_mod_cast headD
  refine ⟨by linarith, abs_le.mpr ?_⟩
  have c := abs_le.mp (good.color x (drawnColor old bits x nominated))
  have h := abs_le.mp (good.crossing (drawnHead bits x nominated))
  constructor <;> linarith [c.1, c.2, h.1, h.2]

/-- The no-blocker probability for a prescribed nomination. -/
def survivalKernel {x : Fin n} (nominated : RawDraw G bits M x) : ℝ :=
  ∏ w ∈ Finset.univ.erase x, (1 -
    ((requestCount old bits w nominated : ℝ) / ((crossingHeads G bits w).length : ℝ)) *
      ((earlierCount x w nominated.2 : ℝ) / M))

theorem nominated_retention_mass_eq_kernel (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
    (timePositive : 0 < M) {x : Fin n} (nominated : RawDraw G bits M x) :
    (proposalLaw bits nonempty timePositive).mass
      (fun outcome => outcome x = nominated ∧
        (proposalsOf old bits outcome).Retained (fun a b => earlierDraw bits (outcome a) (outcome b)) x) =
      (1 / ((crossingHeads G bits x).length : ℝ) * (1 / (M : ℝ))) * survivalKernel old bits nominated := by
  rw [nominated_retention_mass, rowTrial_pointMass, survivalKernel]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  rw [blocker_mass_eq old bits nonempty timePositive (Finset.mem_erase.mp hw).1]

/-- A quantitative retention comparison uniform over source, nominated
head, and nominated priority. -/
theorem survivalKernel_error (regular : G.Regular D) {E : ℝ} (good : CutBalance old bits E)
    (large : 8 ≤ D) (e0 : 0 ≤ E) (slack : E ≤ (D : ℝ) / 4) {x : Fin n}
    (nominated : RawDraw G bits M x) :
    |survivalKernel old bits nominated - Real.exp (-(2 * (nominated.2.val : ℝ) / M))| ≤
      20 * E / D + 66 / D + 8 / M := by
  have d : (8 : ℝ) ≤ D := by exact_mod_cast large
  have tm : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt nominated.2.isLt)
  have t0 : 0 ≤ (nominated.2.val : ℝ) / M := by positivity
  have t1 : (nominated.2.val : ℝ) / M ≤ 1 := by
    apply (div_le_iff₀ tm).mpr
    rw [one_mul]
    exact_mod_cast nominated.2.isLt.le
  have timeSplit (w : Fin n) :
      (nominated.2.val : ℝ) ≤ (earlierCount x w nominated.2 : ℝ) ∧
        (earlierCount x w nominated.2 : ℝ) ≤ (nominated.2.val : ℝ) + 1 := by
    unfold earlierCount
    push_cast
    split <;> constructor <;> linarith
  have timeLower (w : Fin n) : (nominated.2.val : ℝ) / M ≤ (earlierCount x w nominated.2 : ℝ) / M :=
    div_le_div_of_nonneg_right (timeSplit w).1 tm.le
  have timeUpper (w : Fin n) : (earlierCount x w nominated.2 : ℝ) / M ≤ 1 := by
    apply (div_le_iff₀ tm).mpr
    rw [one_mul]
    exact_mod_cast earlierCount_le (x := x) (w := w) nominated.2
  have timeError (w : Fin n) :
      (earlierCount x w nominated.2 : ℝ) / M - (nominated.2.val : ℝ) / M ≤ 1 / M := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(timeSplit w).2]) tm.le
  have request := requestCount_sum_bounds old bits regular good nominated
  have h := finite_blocker_product_error (Finset.univ.erase x)
    (fun w => (requestCount old bits w nominated : ℝ)) (fun w => ((crossingHeads G bits w).length : ℝ))
    (fun w => (earlierCount x w nominated.2 : ℝ) / M) d tm e0 slack t0 t1
    (fun _ _ => by positivity) (fun w _ => by exact_mod_cast requestCount_le_two old bits w nominated)
    (fun w _ => good.crossing w) (fun w _ => timeLower w) (fun w _ => timeUpper w)
    (fun w _ => timeError w) request.1 request.2
  simpa [survivalKernel, mul_div_assoc] using h

end

end WeakTotalColoring.VirtualColoring


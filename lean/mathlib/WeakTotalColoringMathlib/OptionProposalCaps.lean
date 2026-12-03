import Mathlib.Data.Rat.BigOperators
import WeakTotalColoringMathlib.OptionAcceptanceLocality
import WeakTotalColoringMathlib.IndependentIndicatorCount

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def proposalHits (S : Finset A.Id) (x : Fin n) (offer : Option (Fin (A.row x).length)) : Bool :=
  match offer with
  | none => false
  | some i => decide ((⟨x,i⟩ : A.Id) ∈ S)

theorem proposalHits_iff (S : Finset A.Id) (x : Fin n) (ω : A.Outcome) :
    A.proposalHits S x (ω x) = true ↔
      ∃ e ∈ S, A.source e = x ∧ A.proposed e ω = true := by
  cases row : ω x with
  | none =>
    simp only [proposalHits, Bool.false_eq_true, false_iff]
    rintro ⟨⟨y,i⟩, _, same, h⟩
    change y = x at same
    subst y
    have h' : ω x = some i := of_decide_eq_true h
    simp [row] at h'
  | some i =>
    simp only [proposalHits, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨⟨x,i⟩, h, rfl, decide_eq_true row⟩
    · rintro ⟨⟨y,j⟩, mem, same, h⟩
      change y = x at same
      subst y
      have h' : ω x = some j := of_decide_eq_true h
      have eq : i = j := Option.some.inj (row.symm.trans h')
      exact eq ▸ mem

theorem offered_count_eq_hit_count (S : Finset A.Id) (ω : A.Outcome) :
    RealFiniteProbability.sampledCount Finset.univ (fun x => A.proposalHits S x (ω x)) =
      ((A.offersIn S ω).card : ℝ) := by
  have cover : (A.offersIn S ω).image A.source =
      Finset.univ.filter (fun x => A.proposalHits S x (ω x) = true) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, offersIn, A.proposalHits_iff]
    constructor
    · rintro ⟨e, ⟨em, h⟩, same⟩
      exact ⟨e, em, same, h⟩
    · rintro ⟨e, em, same, h⟩
      exact ⟨e, ⟨em,h⟩,same⟩
  change (((Finset.univ.filter (fun x => A.proposalHits S x (ω x) = true)).card : Nat) : ℝ) = _
  rw [← cover, Finset.card_image_of_injOn]
  intro e em f fm same
  exact A.offered_at_same_source_eq (Finset.mem_filter.mp em).2 (Finset.mem_filter.mp fm).2 same

theorem proposalHits_mass_le (S : Finset A.Id) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : Fin n) :
    (A.rowTrials p p0 p1 x).mass (A.proposalHits S x) ≤
      ∑ e ∈ S.filter (fun e => A.source e = x), p * A.weight e := by
  let P := A.proposalLaw p p0 p1
  let Sx := S.filter (fun e => A.source e = x)
  have law : P.mass (fun ω => A.proposalHits S x (ω x)) =
      (A.rowTrials p p0 p1 x).mass (A.proposalHits S x) :=
    mass_coordinate (A.rowTrials p p0 p1) x (A.proposalHits S x)
  have event : (fun ω => A.proposalHits S x (ω x)) =
      fun ω => decide (∃ e ∈ Sx, A.proposed e ω = true) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    simp only [A.proposalHits_iff, Sx, Finset.mem_filter, decide_eq_true_eq, and_assoc]
  rw [← law, event]
  exact (P.mass_exists_bool_finset_le Sx A.proposed).trans_eq
    (Finset.sum_congr rfl fun e _ => A.proposal_mass p0 p1 e)

theorem total_proposalHits_mass_le (S : Finset A.Id) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (∑ x : Fin n, (A.rowTrials p p0 p1 x).mass (A.proposalHits S x)) ≤
      p * ∑ e ∈ S, A.weight e := by
  calc
    _ ≤ ∑ x : Fin n, ∑ e ∈ S.filter (fun e => A.source e = x), p * A.weight e :=
      Finset.sum_le_sum (fun x _ => A.proposalHits_mass_le S p0 p1 x)
    _ = ∑ e ∈ S, ∑ x : Fin n, if A.source e = x then p * A.weight e else 0 := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_eq_single (A.source e)]
      · simp
      · intro x _ different; simp [Ne.symm different]
      · simp

/-- A fixed class of requested options has a Chernoff tail for its
number of proposals, despite the exclusivity within each source. -/
theorem proposal_class_tail (S : Finset A.Id) {p bound : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (load : ∑ e ∈ S, A.weight e ≤ bound) (rate : ℝ) (rate0 : 0 ≤ rate) (cap : Nat) :
    (A.proposalLaw p p0 p1).toReal.mass (fun ω => cap ≤ (A.offersIn S ω).card) ≤
      Real.exp ((p : ℝ) * (bound : ℝ) * (Real.exp rate - 1) - rate * (cap : ℝ)) := by
  let trials := A.rowTrials p p0 p1
  let hit := A.proposalHits S
  let rates := fun x => ((trials x).mass (hit x) : ℝ)
  have nn (x : Fin n) : 0 ≤ rates x := by
    dsimp only [rates]
    exact_mod_cast (trials x).mass_nonneg (hit x)
  have le1 (x : Fin n) : rates x ≤ 1 := by
    dsimp only [rates]
    exact_mod_cast (trials x).mass_le_one (hit x)
  have event : (fun ω => cap ≤ (A.offersIn S ω).card) =
      fun ω => (cap : ℝ) ≤ RealFiniteProbability.sampledCount Finset.univ (fun x => hit x (ω x)) := by
    funext ω
    apply propext
    change _ ↔ (cap : ℝ) ≤ RealFiniteProbability.sampledCount Finset.univ (fun x => A.proposalHits S x (ω x))
    rw [A.offered_count_eq_hit_count S ω]
    exact_mod_cast (Iff.rfl (a := cap ≤ (A.offersIn S ω).card))
  rw [event]
  change (independentTrials trials).toReal.mass _ ≤ _
  rw [mass_of_independentTrials_indicators trials hit
    (fun bits => (cap : ℝ) ≤ RealFiniteProbability.sampledCount Finset.univ bits)]
  have meanRat := (A.total_proposalHits_mass_le S p0 p1).trans
    (mul_le_mul_of_nonneg_left load p0)
  have meanReal : ∑ x : Fin n, rates x ≤ (p : ℝ) * (bound : ℝ) := by
    dsimp only [rates, trials, hit]
    exact_mod_cast meanRat
  refine (RealFiniteProbability.sampledCount_upper_tail rates nn le1 Finset.univ rate cap rate0).trans ?_
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_right meanReal (sub_nonneg.mpr (Real.one_le_exp_iff.mpr rate0))

end

end WeakTotalColoring.OptionTable


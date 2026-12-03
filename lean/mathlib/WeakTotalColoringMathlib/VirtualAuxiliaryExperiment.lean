import WeakTotalColoringMathlib.VirtualAuxiliaryAverageEstimate
import WeakTotalColoringMathlib.VirtualAuxiliaryCut
import WeakTotalColoringMathlib.VirtualAuxiliaryMean
import WeakTotalColoringMathlib.FiniteProductComparison
import WeakTotalColoring.RandomCut

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}

abbrev ClockField (n M : Nat) := Fin n → Fin M × Bool

def fairRealBit : RealFiniteProbability Bool :=
  bernoulli (1/2) (by norm_num) (by norm_num)

def clocksLaw (n : Nat) (m : 0 < M) : RealFiniteProbability (ClockField n M) :=
  finiteTrials (fun _ : Fin n => clockSiteLaw m)

def marksLaw (n : Nat) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : RealFiniteProbability (Fin n → Bool) :=
  finiteTrials (fun _ : Fin n => bernoulli p p0 p1)

private theorem expectation_congr_masses {A : Type*} [Fintype A] (P Q : RealFiniteProbability A)
    (same : ∀ event, P.mass event = Q.mass event) (f : A → ℝ) : P.expectation f = Q.expectation f := by
  simp only [expectation_eq_sum_points, same]

private theorem commute_expectation {A B : Type} [Fintype A] [Fintype B]
    (P : RealFiniteProbability A) (Q : RealFiniteProbability B) (f : A → B → ℝ) :
    P.expectation (fun a => Q.expectation (f a)) = Q.expectation (fun b => P.expectation (fun a => f a b)) := by
  simp_rw [expectation_eq_sum_points, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expectation_randomCut_finiteTrials (f : (Fin n → Bool) → ℝ) :
    (RandomCut.law n).toReal.expectation f =
      (finiteTrials fun _ : Fin n => fairRealBit).expectation f := by
  rw [RandomCut.law, FiniteProbability.expectation_toReal_independentTrials]
  apply expectation_congr_masses
  intro event
  rw [← mass_finiteTrials_eq_independentTrials]
  apply mass_finiteTrials_replace
  intro i test
  unfold mass
  rw [RandomCut.fairBit, FiniteProbability.expectation_toReal_bernoulli]
  norm_num [fairRealBit, bernoulli, expectation, weightedSum, add_comm]

/-- The complete auxiliary site draw factors into an independent mark
and the time with its conditional approval coin. -/
theorem mass_auxLaw_independent_clocks (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M)
    (event : Sample n M → Prop) :
    (auxLaw n p p0 p1 m).mass event =
      (independentPair (clocksLaw n m) (marksLaw n p p0 p1)).mass
        (fun fields => event (fun i => (fields.2 i, fields.1 i))) := by
  let pairLaw := independentPair (clockSiteLaw m) (bernoulli p p0 p1)
  let swap := fun (s : (Fin M × Bool) × Bool) => (s.2,s.1)
  have site (test : SiteSample M → Prop) :
      (siteLaw p p0 p1 m).mass test = (pairLaw.map swap).mass test := by
    apply mass_eq_of_point_masses
    intro target
    rw [mass_map]
    calc
      _ = (siteLaw p p0 p1 m).mass (fun s => s.1 = target.1 ∧ s.2 = target.2) :=
        mass_congr_event _ (fun s => ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
          fun h => Prod.ext h.1 h.2⟩)
      _ = (bernoulli p p0 p1).mass (fun b => b = target.1) * (clockSiteLaw m).mass (fun s => s = target.2) :=
        siteLaw_mass_mark_clock p p0 p1 m (fun b => b = target.1) (fun s => s = target.2)
      _ = pairLaw.mass (fun s => s.1 = target.2 ∧ s.2 = target.1) := by
        exact (mul_comm _ _).trans (mass_independentPair (clockSiteLaw m) (bernoulli p p0 p1)
          (fun s => s = target.2) (fun b => b = target.1)).symm
      _ = _ := mass_congr_event _ (fun s => ⟨fun h => Prod.ext h.2 h.1,
        fun h => ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩⟩)
  rw [auxLaw, ← mass_finiteTrials_eq_independentTrials]
  calc
    _ = (finiteTrials fun _ : Fin n => pairLaw.map swap).mass event :=
      mass_finiteTrials_replace _ _ (fun _ => site) event
    _ = (finiteTrials fun _ : Fin n => pairLaw).mass (fun z => event (fun i => swap (z i))) :=
      (mass_finiteTrials_map_each (fun _ : Fin n => pairLaw) (fun _ => swap) event).symm
    _ = _ := mass_finiteTrials_pairs (fun _ => clockSiteLaw m) (fun _ => bernoulli p p0 p1)
      (fun z => event (fun i => swap (z i)))

def clockedNoNeighbor (G : Graph (Fin n)) (root : Fin n)
    (clock : ClockField n M) (marked : Fin n → Bool) : Prop :=
  noRetainedNeighbor G (fun _ => True) (fun x => marked x = true)
    (fun x => (clock x).2 = true) (fun x y => (clock x).1 < (clock y).1) root

private theorem noRetainedNeighbor_gated (old : EdgeColoring G (Fin (D+1))) (c : Fin (D+1))
    (root : Fin n) (clock : ClockField n M) (bits marked : Fin n → Bool) :
    clockedNoNeighbor G root clock (cutGatedField (colorPartner old c) (fun i => (bits i,marked i))) ↔
      noRetainedNeighbor G (fun x => ColorCut.Eligible old bits x c)
        (fun x => marked x = true) (fun x => (clock x).2 = true)
        (fun x y => (clock x).1 < (clock y).1) root := by
  unfold clockedNoNeighbor noRetainedNeighbor retained cutGatedField
  simp only [true_and, Bool.and_eq_true, decide_eq_true_eq, ← eligible_iff_colorPartner_bits old c bits]
  simp only [and_assoc, and_left_comm]

theorem mass_clock_homogeneous_eq (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M)
    (root : Fin n) :
    (independentPair (clocksLaw n m) (marksLaw n p p0 p1)).mass
      (fun z => clockedNoNeighbor G root z.1 z.2) =
      (auxLaw n p p0 p1 m).mass (auxiliaryEmpty G root) := by
  exact (mass_auxLaw_independent_clocks p p0 p1 m (auxiliaryEmpty G root)).symm

theorem mass_clock_gated_eq_cut_average (old : EdgeColoring G (Fin (D+1))) (c : Fin (D+1))
    (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M) (root : Fin n) :
    (independentPair (clocksLaw n m) (finiteTrials fun _ : Fin n => rawCutSite p p0 p1)).mass
      (fun z => clockedNoNeighbor G root z.1 (cutGatedField (colorPartner old c) z.2)) =
      (RandomCut.law n).toReal.expectation
        (auxCutMass old c (auxLaw n p p0 p1 m) mark approve before root) := by
  let cutLaw := finiteTrials fun _ : Fin n => fairRealBit
  let mixedLaw := marksLaw n p p0 p1
  let test := fun (clock : ClockField n M) (raw : Fin n → Bool × Bool) =>
    clockedNoNeighbor G root clock (cutGatedField (colorPartner old c) raw)
  let fixed := fun (clock : ClockField n M) (bits marked : Fin n → Bool) => test clock (fun i => (bits i,marked i))
  have split (clock : ClockField n M) :
      (finiteTrials fun _ : Fin n => rawCutSite p p0 p1).mass (test clock) =
        cutLaw.expectation (fun bits => mixedLaw.mass (fun marked => fixed clock bits marked)) := by
    calc
      _ = (independentPair cutLaw mixedLaw).mass (fun z => fixed clock z.1 z.2) :=
        mass_finiteTrials_pairs (fun _ => fairRealBit) (fun _ => bernoulli p p0 p1) (test clock)
      _ = _ := mass_independentPair_bind cutLaw mixedLaw _
  have localEq (bits : Fin n → Bool) :
      (clocksLaw n m).expectation (fun clock => mixedLaw.mass (fun marked => fixed clock bits marked)) =
        auxCutMass old c (auxLaw n p p0 p1 m) mark approve before root bits := by
    rw [← mass_independentPair_bind (clocksLaw n m) mixedLaw (fun z => fixed z.1 bits z.2)]
    unfold auxCutMass
    rw [mass_auxLaw_independent_clocks]
    apply mass_congr_event
    intro z
    exact noRetainedNeighbor_gated old c root z.1 bits z.2
  change (independentPair (clocksLaw n m) (finiteTrials fun _ : Fin n => rawCutSite p p0 p1)).mass
    (fun z => test z.1 z.2) = _
  rw [mass_independentPair_bind (clocksLaw n m) (finiteTrials fun _ : Fin n => rawCutSite p p0 p1)
    (fun z => test z.1 z.2)]
  simp_rw [split]
  rw [commute_expectation (clocksLaw n m) cutLaw (fun clock bits =>
    mixedLaw.mass (fun marked => fixed clock bits marked)), expectation_randomCut_finiteTrials]
  simp_rw [localEq]
  rfl

end

end WeakTotalColoring.VirtualAuxiliary

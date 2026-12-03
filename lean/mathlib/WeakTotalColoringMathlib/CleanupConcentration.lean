import WeakTotalColoring.CleanupCertificates
import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.TalagrandMean

namespace WeakTotalColoring.ConflictCleanup

noncomputable section
open scoped Classical
open Talagrand
open RealFiniteProbability

universe u

variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}

def sampledNeighbors (d : ConflictCleanup H) (bits : Fin n → Bool) (root : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide ((d.sampledRelations bits).Neighbor root j))

theorem mem_sampledNeighbors (d : ConflictCleanup H) (bits : Fin n → Bool) (root j : Fin n) :
    j ∈ d.sampledNeighbors bits root ↔ (d.sampledRelations bits).Neighbor root j := by
  simp [sampledNeighbors]

def staticNeighbors (d : ConflictCleanup H) (i : Fin n) : Finset (Fin n) :=
  (d.sampledNeighbors (fun _ => true) i).toFinset

theorem sampledNeighbors_length_le (d : ConflictCleanup H) (bits : Fin n → Bool) (i : Fin n) :
    (d.sampledNeighbors bits i).length ≤ 1 + ((d.staticNeighbors i).filter fun j => bits j = true).card := by
  have nodup : (d.sampledNeighbors bits i).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup nodup]
  have incl : (d.sampledNeighbors bits i).toFinset ⊆ insert i
      ((d.staticNeighbors i).filter fun j => bits j = true) := by
    intro j hm
    have near := (d.mem_sampledNeighbors bits i j).mp (List.mem_toFinset.mp hm)
    by_cases eq : j = i
    · exact Finset.mem_insert.mpr (.inl eq)
    · have sample : bits j = true := by
        rcases near with (same | ⟨_, hj, _⟩) | ⟨_, hj, _⟩
        · exact (eq same.symm).elim
        · exact hj
        · exact hj
      exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((d.mem_sampledNeighbors _ _ _).mpr (d.sampled_neighbor_static near)),
          sample⟩))
  have inserted := Finset.card_insert_le i ((d.staticNeighbors i).filter fun j => bits j = true)
  exact (Finset.card_le_card incl).trans (by simpa [Nat.add_comm] using inserted)

def markingRegion (d : ConflictCleanup H) (roots : Finset (Fin n)) : Finset (Fin n) :=
  roots.biUnion fun i => (Nibble.ballList (d.sampledNeighbors (fun _ => true)) 3 i).toFinset

theorem mem_markingRegion (d : ConflictCleanup H) (roots : Finset (Fin n)) (i : Fin n) :
    i ∈ d.markingRegion roots ↔
      ∃ root ∈ roots, (d.sampledRelations (fun _ => true)).Within 3 root i := by
  simp only [markingRegion, Finset.mem_biUnion, List.mem_toFinset]
  simp only [Nibble.mem_ballList_iff (d.sampledRelations (fun _ => true))
    (d.sampledNeighbors (fun _ => true)) (d.mem_sampledNeighbors (fun _ => true))]

theorem markingRegion_card_le (d : ConflictCleanup H) (roots : Finset (Fin n)) (hostCap : Nat)
    (hostDegree : ∀ i, (d.staticNeighbors i).card ≤ hostCap) :
    (d.markingRegion roots).card ≤ roots.card * hostCap ^ 3 := by
  apply Finset.card_biUnion_le_card_mul
  intro i _
  apply (List.toFinset_card_le _).trans
  apply Nibble.ballList_length_le _ _ ?_
  intro j
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm.le.trans (hostDegree j)

/-- Degree bounds are needed only within three steps of a row root in the
original item graph. The displayed cap includes the self-step. -/
def LocalSampledDegreeBound (d : ConflictCleanup H) (roots : Finset (Fin n))
    (cap : Nat) (bits : Fin n → Bool) : Prop :=
  ∀ root ∈ roots, ∀ i, (d.sampledRelations (fun _ => true)).Within 3 root i →
    (d.sampledNeighbors bits i).length ≤ cap

/-- A uniform sample of the host has the required local degree bound
outside an event controlled by a union of explicit Bernoulli tails. -/
theorem localSampledDegree_exception_mass_le (d : ConflictCleanup H) (roots : Finset (Fin n))
    (cap hostCap : Nat) (hostDegree : ∀ i, (d.staticNeighbors i).card ≤ hostCap)
    {p rate : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (rateNonneg : 0 ≤ rate) :
    (bernoulliTrials (fun _ : Fin n => p) (fun _ => p0) (fun _ => p1)).mass
      (fun bits => ¬ d.LocalSampledDegreeBound roots cap bits) ≤
    ((roots.card * hostCap ^ 3 : Nat) : ℝ) *
      Real.exp ((hostCap : ℝ) * p * (Real.exp rate - 1) - rate * cap) := by
  let P := bernoulliTrials (fun _ : Fin n => p) (fun _ => p0) (fun _ => p1)
  let region := d.markingRegion roots
  let event := fun (i : Fin n) (bits : Fin n → Bool) => cap < (d.sampledNeighbors bits i).length
  have incl : ∀ bits, (¬ d.LocalSampledDegreeBound roots cap bits) → ∃ i ∈ region, event i bits := by
    intro bits bad
    by_contra! noOverflow
    apply bad
    intro root hr i near
    exact Nat.le_of_not_gt (noOverflow i ((d.mem_markingRegion roots i).mpr ⟨root, hr, near⟩))
  let bound := Real.exp ((hostCap : ℝ) * p * (Real.exp rate - 1) - rate * cap)
  have factorNonneg : 0 ≤ Real.exp rate - 1 := by
    simpa using Real.exp_le_exp.mpr (show 0 ≤ rate from rateNonneg)
  have each (i : Fin n) : P.mass (event i) ≤ bound := by
    have counted : P.mass (event i) ≤
        P.mass (fun bits => (cap : ℝ) ≤ sampledCount (d.staticNeighbors i) bits) := by
      apply P.mass_mono_of_event_imp
      intro bits excess
      have addOne := d.sampledNeighbors_length_le bits i
      have leAfter : cap ≤ ((d.staticNeighbors i).filter fun j => bits j = true).card := by
        dsimp [event] at excess
        omega
      change (cap : ℝ) ≤ (((d.staticNeighbors i).filter fun j => bits j = true).card : ℝ)
      exact_mod_cast leAfter
    apply counted.trans ((sampledCount_upper_tail _ _ _ _ rate cap rateNonneg).trans ?_)
    apply Real.exp_le_exp.mpr
    have meanLe : (∑ _ ∈ d.staticNeighbors i, p) ≤ (hostCap : ℝ) * p := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hostDegree i) p0
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right meanLe factorNonneg) _
  calc
    _ ≤ P.mass (fun bits => ∃ i ∈ region, event i bits) := P.mass_mono_of_event_imp incl
    _ ≤ ∑ i ∈ region, P.mass (event i) := P.mass_exists_finset_le region event
    _ ≤ ∑ _ ∈ region, bound := Finset.sum_le_sum (fun i _ => each i)
    _ = (region.card : ℝ) * bound := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast d.markingRegion_card_le roots hostCap hostDegree)
      (Real.exp_pos _).le

private def selectedCertificate (d : ConflictCleanup H) (bits : Fin n → Bool)
    (root : Fin n) : List (Fin n) :=
  if h : d.Marks bits root then Classical.choose (d.exists_marking_certificate h) else []

private theorem selectedCertificate_spec (d : ConflictCleanup H) {bits : Fin n → Bool}
    {root : Fin n} (h : d.Marks bits root) :
    let cert := d.selectedCertificate bits root
    cert.length ≤ d.markingCertificateSize ∧
      (∀ j ∈ cert, bits j = true ∧ (d.sampledRelations bits).Within 2 root j) ∧
      ∀ other : Fin n → Bool, (∀ j ∈ cert, other j = true) → d.Marks other root := by
  dsimp [selectedCertificate]
  rw [dif_pos h]
  exact Classical.choose_spec (d.exists_marking_certificate h)

/-- Only sampled roots that lie in the two-step ball around a coordinate
can use that coordinate in their certificates. -/
theorem markedCount_observable (d : ConflictCleanup H) (roots : Finset (Fin n)) (cap : Nat) :
    ObservableOn (countingStatistic roots d.Marks) (d.LocalSampledDegreeBound roots cap)
      (d.markingCertificateSize : ℝ) ((cap ^ 2 : Nat) : ℝ) := by
  apply observable_counting_statistic roots d.Marks (d.LocalSampledDegreeBound roots cap)
    (fun bits root => (d.selectedCertificate bits root).toFinset)
  · intro bits _ root _ hm
    exact (List.toFinset_card_le _).trans (d.selectedCertificate_spec hm).1
  · intro bits good coordinate
    let uses := roots.filter (fun root => d.Marks bits root ∧
      coordinate ∈ (d.selectedCertificate bits root).toFinset)
    change uses.card ≤ cap ^ 2
    by_cases none : uses = ∅
    · simp [none]
    have reaches (root : Fin n) (mem : root ∈ uses) :
        (d.sampledRelations bits).Within 2 root coordinate := by
      obtain ⟨_, hmark, listed⟩ := Finset.mem_filter.mp mem
      exact ((d.selectedCertificate_spec hmark).2.1 coordinate (List.mem_toFinset.mp listed)).2
    obtain ⟨root, inUses⟩ := Finset.nonempty_iff_ne_empty.mpr none
    have inRoots := (Finset.mem_filter.mp inUses).1
    have close := d.sampled_within_static (reaches root inUses)
    let static := d.sampledRelations (fun _ => true)
    have closeThree (j : Fin n) (near : static.Neighbor coordinate j) :
        static.Within 3 root j :=
      static.within_join close (show static.Within 1 coordinate j from ⟨j, near, rfl⟩)
    have degree := Nibble.ballList_two_length_le (d.sampledNeighbors bits) cap coordinate
      (good root inRoots coordinate (closeThree coordinate (static.neighbor_refl _)))
      (fun j near => good root inRoots j
        (closeThree j (d.sampled_neighbor_static ((d.mem_sampledNeighbors bits _ _).mp near))))
    apply le_trans _ degree
    apply le_trans _ (List.toFinset_card_le _)
    apply Finset.card_le_card
    intro j member
    apply List.mem_toFinset.mpr
    exact (Nibble.mem_ballList_iff (d.sampledRelations bits) (d.sampledNeighbors bits)
      (d.mem_sampledNeighbors bits) 2 coordinate j).mpr
      ((d.sampledRelations bits).within_symm (reaches j member))
  · intro bits other _ _ root _ hm same
    apply (d.selectedCertificate_spec hm).2.2 other
    intro j listed
    rw [same j (List.mem_toFinset.mpr listed)]
    exact ((d.selectedCertificate_spec hm).2.1 j listed).1

def markedCount (d : ConflictCleanup H) (roots : Finset (Fin n)) (bits : Fin n → Bool) : ℝ :=
  countingStatistic roots d.Marks bits

/-- A two-sided deviation bound for the number of distinct marked items in
one row of the cleanup. The exceptional event is the local sampled degree
overflow. Its probability can be bounded independently by sampling tails. -/
theorem markedCount_tail (d : ConflictCleanup H) (roots : Finset (Fin n)) (cap : Nat)
    (trials : Fin n → RealFiniteProbability Bool) {θ t : ℝ} (capPositive : 0 < cap)
    (exception : (RealFiniteProbability.independentTrials trials).mass
      (fun bits => ¬ d.LocalSampledDegreeBound roots cap bits) ≤ θ)
    (large : let P := RealFiniteProbability.independentTrials trials
      let b : ℝ := (d.markingCertificateSize : ℝ) * ((cap ^ 2 : Nat) : ℝ)
      96 * Real.sqrt (b * P.expectation (d.markedCount roots)) +
        128 * b + 8 * θ * (roots.card : ℝ) < t) :
    let P := RealFiniteProbability.independentTrials trials
    let b : ℝ := (d.markingCertificateSize : ℝ) * ((cap ^ 2 : Nat) : ℝ)
    P.mass (fun bits => t < |d.markedCount roots bits - P.expectation (d.markedCount roots)|) ≤
      4 * Real.exp (-(t ^ 2 / (8 * b * (4 * P.expectation (d.markedCount roots) + t)))) + 4 * θ := by
  have sizePositive : 0 < d.markingCertificateSize := by
    have h : 4 ≤ d.markingCertificateSize := Nat.le_max_left _ _
    omega
  apply finite_linear_talagrand trials (d.markedCount roots) (d.LocalSampledDegreeBound roots cap)
    (d.markedCount_observable roots cap) (by exact_mod_cast sizePositive)
    (by exact_mod_cast Nat.pow_pos capPositive)
  · intro bits
    unfold markedCount countingStatistic
    positivity
  · intro bits
    change ((roots.filter (d.Marks bits)).card : ℝ) ≤ (roots.card : ℝ)
    exact_mod_cast Finset.card_filter_le roots (d.Marks bits)
  · exact exception
  · exact large

end
end WeakTotalColoring.ConflictCleanup

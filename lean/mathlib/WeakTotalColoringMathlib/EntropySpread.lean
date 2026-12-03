import WeakTotalColoringMathlib.EntropyBinomial
import WeakTotalColoringMathlib.EntropyDyadicBins

namespace WeakTotalColoring.EntropyReplay

open scoped Classical BigOperators
noncomputable section

private theorem floor_double {a b : Nat} (b0 : 0 < b) (fits : b ≤ a) :
    a ≤ (a/b)*(2*b) := by
  have q : 0 < a/b := Nat.div_pos fits b0
  have bq : b ≤ b*(a/b) := by
    simpa using Nat.mul_le_mul_left b (Nat.one_le_of_lt q)
  calc
    a = b*(a/b)+a%b := (Nat.div_add_mod a b).symm
    _ ≤ b*(a/b)+b*(a/b) :=
      Nat.add_le_add_left ((Nat.mod_lt _ b0).le.trans bq) _
    _ = _ := by ring

universe u v w x
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Test : Type x}
variable [DecidableEq Variable] [DecidableEq Mark] [Fintype Variable] [Fintype Value] [Fintype Test]

omit [DecidableEq Mark] [Fintype Test] in
theorem dyadicCatalogue_ratio (all : Test → Finset Mark) (weight : Test → Mark → Nat)
    {W L M B : Nat} (W0 : 0 < W) (margin : 2*W ≤ L/(W.log2+1))
    (supply : 12*M ≤ B*(L/(W.log2+1)))
    (supported : ∀ t m, m ∈ all t → 0 < weight t m ∧ weight t m ≤ W)
    (mass : ∀ t, (∑ m ∈ all t, weight t m) ≤ M) (t : Test) (b : DyadicBin W) :
    3*(marksInBin all weight t b).card ≤ B*dyadicCap L b := by
  let u := 2^b.val
  let count := (marksInBin all weight t b).card
  let portion := L/(W.log2+1)
  have load : count*u ≤ M := marksInBin_card_bound all weight supported mass t b
  have enough : dyadicUpper b ≤ portion := (dyadicUpper_le W0 b).trans margin
  have hFloor : portion ≤ dyadicCap L b*(4*u) := by
    have h := floor_double (a := portion) (b := dyadicUpper b) (by unfold dyadicUpper; positivity) enough
    have scale : 2*dyadicUpper b = 4*u := by
      unfold dyadicUpper u
      rw [pow_succ]
      ring
    rw [scale] at h
    exact h
  have multiplied : (3*count)*(4*u) ≤ (B*dyadicCap L b)*(4*u) := by
    calc
      _ = 12*(count*u) := by ring
      _ ≤ 12*M := Nat.mul_le_mul_left _ load
      _ ≤ B*portion := supply
      _ ≤ B*(dyadicCap L b*(4*u)) := Nat.mul_le_mul_left _ hFloor
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right multiplied (by dsimp [u]; positivity)

omit [DecidableEq Mark] [Fintype Variable] in
theorem dyadicCatalogue_growth (all : Test → Finset Mark) (weight : Test → Mark → Nat)
    (owner : Mark → Variable) {W L J U : Nat}
    (W0 : 0 < W)
    (low : J*(2*W) ≤ L/(W.log2+1))
    (localSlots : ∀ v, (∑ key : Test × DyadicBin W, (freshMarks owner
      (marksInBin all weight) v key).card) ≤ U)
    (recordSlots : U ≤ 2^(J+1)) (v : Variable) (j : Nat) :
    (∑ key ∈ localBins owner (marksInBin (W := W) all weight) (fun _ => dyadicCap L) v j,
      (freshMarks owner (marksInBin all weight) v key).card) ≤ 2^j := by
  let keys := localBins owner (marksInBin (W := W) all weight) (fun (_ : Test) => dyadicCap L) v j
  by_cases empty : keys = ∅
  · change (∑ key ∈ keys, _) ≤ _
    simp [empty]
  · obtain ⟨key, inKeys⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have S : dyadicCap L key.2+1 = j := (Finset.mem_filter.mp inKeys).2.1
    have Jle : J ≤ dyadicCap L key.2 := by
      unfold dyadicCap
      apply (Nat.le_div_iff_mul_le (by unfold dyadicUpper; positivity)).mpr
      exact (Nat.mul_le_mul_left _ (dyadicUpper_le W0 _)).trans low
    have span : J+1 ≤ j := by omega
    calc
      _ ≤ ∑ key : Test × DyadicBin W, (freshMarks owner (marksInBin all weight) v key).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ U := localSlots v
      _ ≤ 2^(J+1) := recordSlots
      _ ≤ _ := Nat.pow_le_pow_right (by decide) span

open EntropyCompression

/-- The weighted entropy-compression lemma with explicit natural-number
thresholds for the score bound, the dyadic bins, and the local catalogue. -/
theorem exists_complete_of_dyadic_scores {Q W L M B J U : Nat}
    (W0 : 0 < W) (B0 : 1 ≤ B) (budget : 8*B < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ B*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : U ≤ 2^(J+1))
    (rule : ReplayRule Variable Value Mark (Fin Q)) (choose : Finset Variable → Variable)
    (owner : Mark → Variable) (all : Test → Finset Mark)
    (contributes : Test → Variable → Entry Value Mark → Option Mark) (weight : Test → Mark → Nat)
    (supported : ∀ t m, m ∈ all t → 0 < weight t m ∧ weight t m ≤ W)
    (mass : ∀ t, (∑ m ∈ all t, weight t m) ≤ M)
    (localSlots : ∀ v, (∑ key : Test × DyadicBin W,
      (freshMarks owner (marksInBin all weight) v key).card) ≤ U)
    (semantic : Assignment Variable Value Mark → Prop) (empty : semantic fun _ => none)
    (restricts : ∀ {less more}, semantic more →
      (∀ v entry, less v=some entry → more v=some entry) → semantic less)
    (identified : ∀ t v e m, contributes t v e = some m → e.identifiedBy m)
    (catalogued : ∀ t v e m, contributes t v e = some m → owner m = v ∧ m ∈ all t)
    (next_eq : ∀ s, rule.next s = choose (roster s))
    (canWrite : ∀ s, semantic s → roster s ≠ Finset.univ →
      (∀ t, weightedScore contributes weight s t ≤ L) → ∀ i : Fin Q,
      s (rule.next s) = none ∧ semantic (written rule s i)) :
    ∃ s, roster s = Finset.univ ∧ semantic s ∧ ∀ t, weightedScore contributes weight s t ≤ L := by
  let bin (t : Test) (m : Mark) := dyadicBin W (weight t m)
  let possible := marksInBin (W := W) all weight
  let caps := fun (_ : Test) => dyadicCap (W := W) L
  have count : ∀ v j, Fintype.card (MarkRecord owner possible caps v j) ≤ (2*B)^j := by
    intro v j
    exact markRecord_card_le owner possible caps B B0
      (dyadicCatalogue_ratio all weight W0 margin supply supported mass)
      (dyadicCatalogue_growth all weight owner W0 low localSlots recordSlots) v j
  apply exists_complete_with_weight_limits contributes bin weight
    (R := 2*B) (by omega) (by omega) rule choose owner possible caps dyadicUpper semantic empty restricts identified
    ?_ (marksInBin_weight_le all weight supported) (fun _ => dyadicCap_sum W L) next_eq canWrite count
  intro t v e m entry
  obtain ⟨belongs, there⟩ := catalogued t v e m entry
  exact ⟨belongs, Finset.mem_filter.mpr ⟨there,rfl⟩⟩

end
end WeakTotalColoring.EntropyReplay

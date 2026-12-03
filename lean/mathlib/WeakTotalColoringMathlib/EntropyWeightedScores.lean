import WeakTotalColoringMathlib.EntropyCatalogue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.EntropyReplay

open EntropyCompression
open scoped Classical BigOperators
noncomputable section

universe u v w x y
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Test : Type x} {Bin : Type y}
variable [DecidableEq Variable] [DecidableEq Mark] [Fintype Variable] [Fintype Test] [Fintype Bin]
variable (contributes : Test → Variable → Entry Value Mark → Option Mark) (bin : Test → Mark → Bin)
variable (weight : Test → Mark → Nat)

def assignedMark (s : Assignment Variable Value Mark) (t : Test) (v : Variable) : Option Mark :=
  (s v).bind (contributes t v)

def scoreTerm (s : Assignment Variable Value Mark) (t : Test) (v : Variable) : Nat :=
  (assignedMark contributes s t v).elim 0 (weight t)

def weightedScore (s : Assignment Variable Value Mark) (t : Test) : Nat :=
  ∑ v, scoreTerm contributes weight s t v

omit [DecidableEq Variable] [DecidableEq Mark] [Fintype Test] [Fintype Bin] in
theorem mem_contributors_iff_mark (s : Assignment Variable Value Mark) (t : Test) (b : Bin) (v : Variable) :
    v ∈ contributors contributes bin s t b ↔
      ∃ m, assignedMark contributes s t v = some m ∧ bin t m = b := by
  rw [mem_contributors]
  cases hv : s v <;> simp [assignedMark, hv]

omit [DecidableEq Mark] [Fintype Test] in
theorem weightedScore_by_bins (s : Assignment Variable Value Mark) (t : Test) :
    weightedScore contributes weight s t =
      ∑ b, ∑ v ∈ contributors contributes bin s t b, scoreTerm contributes weight s t v := by
  unfold weightedScore
  calc
    _ = ∑ v : Variable, ∑ b : Bin, if v ∈ contributors contributes bin s t b
        then scoreTerm contributes weight s t v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      cases atMark : assignedMark contributes s t v with
      | none => simp [mem_contributors_iff_mark, scoreTerm, atMark]
      | some m =>
        simp only [mem_contributors_iff_mark, atMark, Option.some.injEq, exists_eq_left', scoreTerm, Option.elim]
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ b : Bin, ∑ v : Variable, if v ∈ contributors contributes bin s t b
        then scoreTerm contributes weight s t v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext v; simp) (by intro _ _; rfl)

omit [DecidableEq Mark] [Fintype Test] in
/-- If each bin has the stated number of contributors, the real
assignment score is at most the sum of the per-bin weight budgets. -/
theorem weightedScore_le_cap (s : Assignment Variable Value Mark) (t : Test)
    (upper : Bin → Nat) (caps : Test → Bin → Nat)
    (weights : ∀ v m, assignedMark contributes s t v = some m → weight t m ≤ upper (bin t m))
    (counts : ∀ b, (contributors contributes bin s t b).card ≤ caps t b) :
    weightedScore contributes weight s t ≤ ∑ b, caps t b * upper b := by
  rw [weightedScore_by_bins contributes bin weight]
  apply Finset.sum_le_sum
  intro b _
  calc
    _ ≤ ∑ _ ∈ contributors contributes bin s t b, upper b := by
      apply Finset.sum_le_sum
      intro v member
      obtain ⟨m, atMark, bucket⟩ := (mem_contributors_iff_mark contributes bin s t b v).mp member
      simpa only [scoreTerm, atMark, Option.elim, bucket] using weights v m atMark
    _ = (contributors contributes bin s t b).card * upper b := by simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (counts b)

theorem exists_complete_with_weight_limits [Fintype Value] {Q R L : Nat}
    (positive : 0 < R) (budget : 4*R < Q)
    (rule : ReplayRule Variable Value Mark (Fin Q)) (choose : Finset Variable → Variable)
    (owner : Mark → Variable) (possible : Test → Bin → Finset Mark) (caps : Test → Bin → Nat)
    (upper : Bin → Nat)
    (semantic : Assignment Variable Value Mark → Prop) (empty : semantic fun _ => none)
    (restricts : ∀ {less more}, semantic more →
      (∀ v entry, less v=some entry → more v=some entry) → semantic less)
    (identified : ∀ t v e m, contributes t v e = some m → e.identifiedBy m)
    (catalogued : ∀ t v e m, contributes t v e = some m → owner m = v ∧ m ∈ possible t (bin t m))
    (weights : ∀ t b m, m ∈ possible t b → weight t m ≤ upper b)
    (total : ∀ t, (∑ b, caps t b * upper b) ≤ L)
    (next_eq : ∀ s, rule.next s = choose (roster s))
    (canWrite : ∀ s, semantic s → roster s ≠ Finset.univ →
      (∀ t, weightedScore contributes weight s t ≤ L) → ∀ i : Fin Q,
      s (rule.next s) = none ∧ semantic (written rule s i))
    (count : ∀ v j, Fintype.card (MarkRecord owner possible caps v j) ≤ R^j) :
    ∃ s, roster s = Finset.univ ∧ semantic s ∧ ∀ t, weightedScore contributes weight s t ≤ L := by
  have sums (s : Assignment Variable Value Mark) (bounds : ∀ t b,
      (contributors contributes bin s t b).card ≤ caps t b) (t : Test) :
      weightedScore contributes weight s t ≤ L := by
    refine (weightedScore_le_cap contributes bin weight s t upper caps ?_ (bounds t)).trans (total t)
    intro v m present
    unfold assignedMark at present
    obtain ⟨entry, _, contributesMark⟩ := Option.bind_eq_some_iff.mp present
    exact weights t (bin t m) m (catalogued t v entry m contributesMark).2
  obtain ⟨s, complete, feasible, bounds⟩ := exists_complete_of_mark_catalogue owner possible caps contributes bin
    positive budget rule choose semantic empty restricts identified catalogued next_eq
    (fun s feasible incomplete bounds => canWrite s feasible incomplete (sums s bounds)) count
  exact ⟨s, complete, feasible, sums s bounds⟩

end
end WeakTotalColoring.EntropyReplay

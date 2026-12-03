import WeakTotalColoringMathlib.OptionScoreAtoms
import WeakTotalColoringMathlib.FiniteScoreIntervals

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators

universe u

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def selectedScore (choice : A.Outcome) (coefficient : A.Id → ℕ) : ℕ :=
  ∑ e ∈ A.selectedFrom choice Finset.univ, coefficient e

theorem selectedScore_le_bucket_caps (choice : A.Outcome) (coefficient : A.Id → ℕ)
    {B : Type u} (bins : Finset B) (bucket : B → Finset A.Id) (count cap : B → ℕ)
    (cover : ∀ e, 0 < coefficient e → ∃ b ∈ bins, e ∈ bucket b ∧ coefficient e ≤ cap b)
    (limits : ∀ b ∈ bins, (A.selectedFrom choice (bucket b)).card < count b) :
    A.selectedScore choice coefficient ≤ ∑ b ∈ bins, (count b-1)*cap b := by
  apply sum_scores_le_interval_caps (A.selectedFrom choice Finset.univ) coefficient bins bucket count cap
    (fun e _ => cover e)
  intro b hb
  have hIntersect :
      (A.selectedFrom choice Finset.univ).filter (fun e => e ∈ bucket b) = A.selectedFrom choice (bucket b) := by
    ext e
    simp [selectedFrom,and_comm]
  rw [hIntersect]
  exact limits b hb

/-- The integer coefficient interval from two consecutive powers of two. -/
def dyadicScoreBucket (coefficient : A.Id → ℕ) (j : ℕ) : Finset A.Id :=
  Finset.univ.filter (fun e => 2^j ≤ coefficient e ∧ coefficient e < 2^(j+1))

theorem dyadicScoreBucket_cover (coefficient : A.Id → ℕ) (e : A.Id) (positive : 0 < coefficient e) :
    e ∈ A.dyadicScoreBucket coefficient (coefficient e).log2 ∧
      coefficient e ≤ 2^((coefficient e).log2+1)-1 := by
  have hLower := Nat.log2_self_le (Nat.ne_of_gt positive)
  have hUpper : coefficient e < 2^((coefficient e).log2+1) := Nat.lt_log2_self
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLower,hUpper⟩, by omega⟩

/-- Simultaneously control selected weighted sums from all score tests.
The weights count only the choices made in the terminal round. -/
theorem exists_terminal_selection_with_scores (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50)
    {I : Type u} (tests : Finset I) (coefficient : I → A.Id → ℕ) (bands : I → Finset ℕ)
    (count : I → ℕ → ℕ) (positive : ∀ i ∈ tests, ∀ j ∈ bands i, 0 < count i j)
    (cover : ∀ i ∈ tests, ∀ e, 0 < coefficient i e → (coefficient i e).log2 ∈ bands i)
    (budget : ∀ x, (∑ i ∈ tests, ∑ j ∈ bands i,
      ∑ s ∈ (A.bucketAtoms (A.dyadicScoreBucket (coefficient i) j) (count i j)).filter
        (fun s => x ∈ A.atomRead s), A.atomWeight s) ≤ 1/100) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ i ∈ tests, A.selectedScore choice (coefficient i) ≤
        ∑ j ∈ bands i, (count i j-1)*(2^(j+1)-1) := by
  let all := tests.sigma bands
  let bucket (p : Σ _ : I, ℕ) := A.dyadicScoreBucket (coefficient p.1) p.2
  let limit (p : Σ _ : I, ℕ) := count p.1 p.2
  have hPositive (p : Σ _ : I, ℕ) (hp : p ∈ all) : 0 < limit p := by
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hp
    exact positive p.1 hi p.2 hj
  have hBudget (x : Fin n) :
      (∑ p ∈ all, ∑ s ∈ (A.bucketAtoms (bucket p) (limit p)).filter
        (fun s => x ∈ A.atomRead s), A.atomWeight s) ≤ 1/100 := by
    rw [Finset.sum_sigma]
    exact budget x
  obtain ⟨choice,valid,limits⟩ := A.exists_terminal_selection_with_buckets J heads colors all bucket limit
    hPositive hBudget
  refine ⟨choice,valid, ?_⟩
  intro i hi
  apply A.selectedScore_le_bucket_caps choice (coefficient i) (bands i)
    (A.dyadicScoreBucket (coefficient i)) (count i) (fun j => 2^(j+1)-1)
  · intro e h
    have hBucket := A.dyadicScoreBucket_cover (coefficient i) e h
    exact ⟨(coefficient i e).log2,cover i hi e h,hBucket⟩
  · intro j hj
    exact limits ⟨i,j⟩ (Finset.mem_sigma.mpr ⟨hi,hj⟩)

end
end WeakTotalColoring.OptionTable

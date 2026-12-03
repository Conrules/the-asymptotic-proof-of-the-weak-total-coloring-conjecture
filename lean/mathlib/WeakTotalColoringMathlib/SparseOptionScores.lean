import WeakTotalColoringMathlib.FractionalOptions
import WeakTotalColoringMathlib.GraphFinsets
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- The boundary incidences eligible to contribute to a sparse score. -/
def sparseBoundary (G : Graph (Fin n)) (sparse block : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (sparse ×ˢ block).filter (fun p => G.Adj p.1 p.2)

private theorem sum_card_le_sparseBoundary (sparse block : Finset (Fin n))
    (supports : A.Id → Finset (Fin n)) (source : ∀ e, A.source e ∈ sparse)
    (boundary : ∀ e y, y ∈ supports e → y ∈ block ∧ G.Adj (A.source e) y)
    (unique : ∀ e f y, y ∈ supports e → y ∈ supports f → A.source e = A.source f → e = f) :
    (∑ e : A.Id, (supports e).card) ≤ (sparseBoundary G sparse block).card := by
  let incidence := (Finset.univ : Finset A.Id).sigma supports
  let edge (p : Σ _ : A.Id, Fin n) := (A.source p.1,p.2)
  have map : Set.MapsTo edge (incidence : Set (Σ _ : A.Id, Fin n)) (sparseBoundary G sparse block) := by
    intro e h
    have mem := (Finset.mem_sigma.mp h).2
    obtain ⟨blockMem,adj⟩ := boundary e.1 e.2 mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨source e.1,blockMem⟩,adj⟩
  have inj : (incidence : Set (Σ _ : A.Id, Fin n)).InjOn edge := by
    intro e he f hf eq
    have sameSite : e.2 = f.2 := congrArg Prod.snd eq
    have src : A.source e.1 = A.source f.1 := congrArg Prod.fst eq
    have sameOption : e.1 = f.1 := unique e.1 f.1 e.2 (Finset.mem_sigma.mp he).2
      (sameSite.symm ▸ (Finset.mem_sigma.mp hf).2) src
    exact Sigma.ext sameOption (heq_of_eq sameSite)
  rw [← Finset.card_sigma]
  exact Finset.card_le_card_of_injOn edge map inj

inductive SparseScore (q : ℕ) where
  | incomingHead
  | lightColor (color : Fin q)
  | missingColor
  deriving DecidableEq

variable (block : Finset (Fin n)) (light : Fin n → Prop) (missing : Fin n → Fin q)

/-- Incidences of a vertex color and its optional erased head. Neutral
assignments still contribute to the two scores which depend on colors. -/
def sparseCellIncidences (G : Graph (Fin n)) (score : SparseScore q)
    (x : Fin n) (color : Fin q) (head : Option (Fin n)) : Finset (Fin n) :=
  match score with
  | .incomingHead => match head with
    | none => ∅
    | some y => if y ∈ block then {y} else ∅
  | .lightColor c => if color = c ∧ light x then neighbors G x ∩ block else ∅
  | .missingColor => (neighbors G x ∩ block).filter (fun y => missing y = color)

/-- Each score is the number of incidences attributable to one option.
For a light-color score only the specified option color contributes. -/
def scoreIncidences (score : SparseScore q) (e : A.Id) : Finset (Fin n) :=
  sparseCellIncidences block light missing G score (A.source e) (A.color e) (some (A.head e))

def sparseScore (score : SparseScore q) (e : A.Id) : ℕ :=
  (A.scoreIncidences block light missing score e).card

theorem incomingHead_score_le_one (e : A.Id) :
    A.sparseScore block light missing .incomingHead e ≤ 1 := by
  by_cases h : A.head e ∈ block <;> simp [sparseScore,scoreIncidences,sparseCellIncidences,h]

theorem lightColor_score_eq_zero (e : A.Id) (c : Fin q) (different : A.color e ≠ c) :
    A.sparseScore block light missing (.lightColor c) e = 0 := by
  simp [sparseScore,scoreIncidences,sparseCellIncidences,different]

theorem lightColor_score_le (e : A.Id) (c : Fin q) (cap : ℕ)
    (bounded : ∀ x, light x → (neighbors G x ∩ block).card ≤ cap) :
    A.sparseScore block light missing (.lightColor c) e ≤ cap := by
  by_cases h : A.color e = c ∧ light (A.source e)
  · exact (by simpa [sparseScore,scoreIncidences,sparseCellIncidences,h] using bounded (A.source e) h.2)
  · simp [sparseScore,scoreIncidences,sparseCellIncidences,h]

theorem missingColor_score_le (e : A.Id) (cap : ℕ)
    (bounded : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ cap) :
    A.sparseScore block light missing .missingColor e ≤ cap := by
  refine (Finset.card_le_card (s := A.scoreIncidences block light missing .missingColor e)
    (t := (neighbors G (A.source e)).filter (fun y => missing y = A.color e)) ?_).trans
    (bounded (A.source e) (A.color e))
  intro y hy
  obtain ⟨hn,hc⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hn).1,hc⟩

/-- The total possible coefficient mass in any sparse score is at most
the number of boundary incidences. For the missing-color score an
incidence fixes the option color via its endpoint's missing color. -/
theorem sum_sparseScore_le_boundary (sparse : Finset (Fin n))
    (sources : ∀ e : A.Id, A.source e ∈ sparse) (score : SparseScore q) :
    (∑ e : A.Id, A.sparseScore block light missing score e) ≤ (sparseBoundary G sparse block).card := by
  apply A.sum_card_le_sparseBoundary sparse block (A.scoreIncidences block light missing score) sources
  · intro e y hy
    cases score with
    | incomingHead =>
      by_cases h : A.head e ∈ block
      · have hY : y = A.head e := by simpa [scoreIncidences,sparseCellIncidences,h] using hy
        exact hY.symm ▸ ⟨h,(A.headCell e).1⟩
      · simp [scoreIncidences,sparseCellIncidences,h] at hy
    | lightColor c =>
      by_cases h : A.color e = c ∧ light (A.source e)
      · have hY : y ∈ neighbors G (A.source e) ∩ block := by
          simpa [scoreIncidences,sparseCellIncidences,h] using hy
        obtain ⟨adj,inBlock⟩ := Finset.mem_inter.mp hY
        exact ⟨inBlock,(mem_neighbors G _ _).mp adj⟩
      · simp [scoreIncidences,sparseCellIncidences,h] at hy
    | missingColor =>
      obtain ⟨hf,_⟩ := Finset.mem_filter.mp hy
      obtain ⟨adj,inBlock⟩ := Finset.mem_inter.mp hf
      exact ⟨inBlock,(mem_neighbors G _ _).mp adj⟩
  · intro e f y he hf same
    cases score with
    | incomingHead =>
      have head (e : A.Id) (h : y ∈ A.scoreIncidences block light missing .incomingHead e) :
          y = A.head e := by
        by_cases listed : A.head e ∈ block
        · simpa [scoreIncidences,sparseCellIncidences,listed] using h
        · simp [scoreIncidences,sparseCellIncidences,listed] at h
      exact A.eq_of_source_head same ((head _ he).symm.trans (head _ hf))
    | lightColor c =>
      have color (e : A.Id) (h : y ∈ A.scoreIncidences block light missing (.lightColor c) e) :
          A.color e = c := by
        by_cases listed : A.color e = c ∧ light (A.source e)
        · exact listed.1
        · simp [scoreIncidences,sparseCellIncidences,listed] at h
      exact A.eq_of_source_color same ((color _ he).trans (color _ hf).symm)
    | missingColor =>
      have color (e : A.Id) (h : y ∈ A.scoreIncidences block light missing .missingColor e) :
          missing y = A.color e := (Finset.mem_filter.mp h).2
      exact A.eq_of_source_color same ((color _ he).symm.trans (color _ hf))

end
end WeakTotalColoring.OptionTable

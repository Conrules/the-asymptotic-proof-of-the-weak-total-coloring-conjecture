import WeakTotalColoringMathlib.OptionTerminalSelection
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

universe u

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def atomRead (options : Finset A.Id) : Finset (Fin n) := options.image A.source

def atomBad (options : Finset A.Id) (choice : A.Outcome) : Bool :=
  decide (∀ e ∈ options, A.Selects choice e)

def atomWeight (options : Finset A.Id) : ℚ :=
  ∏ e ∈ options, 2 * A.weight e

theorem atomWeight_pos (options : Finset A.Id) : 0 < A.atomWeight options :=
  Finset.prod_pos (fun e _ => mul_pos (by norm_num) (A.terminal_weight_pos e))

theorem atomBad_local (options : Finset A.Id) :
    FiniteProbability.DependsOn (A.atomBad options) (fun x => x ∈ A.atomRead options) := by
  intro a b agree
  apply Bool.eq_iff_iff.mpr
  have same (e : A.Id) (he : e ∈ options) : a e.1 = b e.1 :=
    agree e.1 (Finset.mem_image_of_mem _ he)
  constructor
  · intro good
    apply decide_eq_true
    intro e he
    change b e.1 = some e.2
    rw [← same e he]
    exact (show ∀ e ∈ options, A.Selects a e from of_decide_eq_true good) e he
  · intro good
    apply decide_eq_true
    intro e he
    change a e.1 = some e.2
    rw [same e he]
    exact (show ∀ e ∈ options, A.Selects b e from of_decide_eq_true good) e he

private theorem atomBad_insert (e : A.Id) (options : Finset A.Id) :
    A.atomBad (insert e options) = fun choice => A.proposed e choice && A.atomBad options choice := by
  funext choice
  apply Bool.eq_iff_iff.mpr
  simp only [atomBad, proposed, Bool.and_eq_true_iff, decide_eq_true_eq, Finset.mem_insert]
  constructor
  · intro h
    exact ⟨h e (.inl rfl), fun f hf => h f (.inr hf)⟩
  · rintro ⟨he,h⟩ f (rfl | hf)
    · exact he
    · exact h f hf

theorem atomBad_mass (options : Finset A.Id)
    (distinct : (options : Set A.Id).InjOn A.source) :
    (independentTrials A.terminalTrials).mass (A.atomBad options) = ∏ e ∈ options, A.weight e := by
  induction options using Finset.induction_on with
  | empty =>
    have eq : A.atomBad ∅ = fun _ => true := by funext choice; simp [atomBad]
    rw [eq, mass_const, Finset.prod_empty]
    rfl
  | @insert e options fresh ih =>
    have hSame (j : Fin n) (hj : j = A.source e) : j ∉ A.atomRead options := by
      intro listed
      obtain ⟨f,hf,hEq⟩ := Finset.mem_image.mp listed
      have fEq : f = e := distinct (Finset.mem_insert_of_mem hf) (Finset.mem_insert_self _ _) (hEq.trans hj)
      exact fresh (fEq ▸ hf)
    have hRead : FiniteProbability.DependsOn (A.proposed e) (fun j => j = A.source e) := by
      intro a b agree
      unfold proposed
      rw [agree e.1 rfl]
    have hJoint := mass_and_of_disjoint_coordinates A.terminalTrials (A.proposed e) (A.atomBad options)
      (fun j => j = A.source e) (fun j => j ∈ A.atomRead options) hRead (A.atomBad_local options) hSame
    have hSingle := mass_coordinate A.terminalTrials e.1 (fun o => decide (o = some e.2))
    change (independentTrials A.terminalTrials).mass (A.proposed e) = _ at hSingle
    rw [A.atomBad_insert, hJoint, hSingle, A.terminalTrials_mass, Finset.prod_insert fresh]
    exact congrArg (fun z : ℚ => A.weight e * z)
      (ih (fun i hi j hj hij => distinct (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij))

theorem atomBad_mass_eq_parameter (options : Finset A.Id)
    (distinct : (options : Set A.Id).InjOn A.source) :
    (independentTrials A.terminalTrials).mass (A.atomBad options) =
      A.atomWeight options * (1/2:ℚ)^(A.atomRead options).card := by
  rw [A.atomBad_mass options distinct, atomWeight, atomRead, Finset.card_image_of_injOn distinct,
    Finset.prod_mul_distrib, Finset.prod_const]
  rw [mul_right_comm, ← mul_pow, show (2:ℚ)*(1/2) = 1 by norm_num, one_pow, one_mul]

/-- A prescribed number of choices from one score interval. Options must
have distinct sources, so the atom has their exact product probability. -/
def bucketAtoms (bucket : Finset A.Id) (count : ℕ) : Finset (Finset A.Id) :=
  (bucket.powersetCard count).filter (fun options => (options : Set A.Id).InjOn A.source)

theorem mem_bucketAtoms (bucket : Finset A.Id) (count : ℕ) (options : Finset A.Id) :
    options ∈ A.bucketAtoms bucket count ↔
      options ⊆ bucket ∧ options.card = count ∧ (options : Set A.Id).InjOn A.source := by
  simp [bucketAtoms, Finset.mem_powersetCard, and_assoc]

def selectedFrom (choice : A.Outcome) (bucket : Finset A.Id) : Finset A.Id :=
  bucket.filter (A.Selects choice)

theorem source_injOn_selectedFrom (choice : A.Outcome) (bucket : Finset A.Id) :
    (A.selectedFrom choice bucket : Set A.Id).InjOn A.source := by
  intro ⟨x,i⟩ hi ⟨y,j⟩ hj eq
  change x = y at eq
  subst y
  have hi' : choice x = some i := (Finset.mem_filter.mp hi).2
  have hj' : choice x = some j := (Finset.mem_filter.mp hj).2
  exact congrArg (Sigma.mk x) (Option.some.inj (hi'.symm.trans hj'))

theorem selectedFrom_card_lt_of_avoiding (choice : A.Outcome) (bucket : Finset A.Id) (count : ℕ)
    (avoid : ∀ options ∈ A.bucketAtoms bucket count, A.atomBad options choice = false) :
    (A.selectedFrom choice bucket).card < count := by
  by_contra! hMany
  obtain ⟨options,hSubset,hCard⟩ := Finset.exists_subset_card_eq hMany
  have hAtom : options ∈ A.bucketAtoms bucket count := by
    apply (A.mem_bucketAtoms bucket count options).mpr
    refine ⟨hSubset.trans (Finset.filter_subset _ _), hCard, ?_⟩
    intro e he f hf eq
    exact A.source_injOn_selectedFrom choice bucket (hSubset he) (hSubset hf) eq
  have hBad : A.atomBad options choice = true := decide_eq_true (fun e he =>
    (Finset.mem_filter.mp (hSubset he)).2)
  have fail := avoid options hAtom
  rw [hBad] at fail
  exact Bool.noConfusion fail

/-- Terminal option selection with simultaneous count limits on finite
score intervals. The budget includes all atoms touching each source. -/
theorem exists_terminal_selection_with_buckets (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50)
    {B : Type u} (buckets : Finset B) (options : B → Finset A.Id) (count : B → ℕ)
    (positive : ∀ b ∈ buckets, 0 < count b)
    (budget : ∀ x, (∑ b ∈ buckets, ∑ s ∈ (A.bucketAtoms (options b) (count b)).filter (fun s => x ∈ A.atomRead s),
      A.atomWeight s) ≤ 1/100) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ b ∈ buckets, (A.selectedFrom choice (options b)).card < count b := by
  let tests := buckets.sigma (fun b => A.bucketAtoms (options b) (count b))
  let read (t : Σ _ : B, Finset A.Id) := A.atomRead t.2
  let bad (t : Σ _ : B, Finset A.Id) := A.atomBad t.2
  let weight (t : Σ _ : B, Finset A.Id) := A.atomWeight t.2
  have hScope (t : Σ _ : B, Finset A.Id) (ht : t ∈ tests) : (read t).Nonempty := by
    obtain ⟨hb,hs⟩ := Finset.mem_sigma.mp ht
    have hCard := ((A.mem_bucketAtoms (options t.1) (count t.1) t.2).mp hs).2.1
    have hPos : 0 < t.2.card := hCard ▸ positive t.1 hb
    obtain ⟨e,he⟩ := Finset.card_pos.mp hPos
    exact ⟨A.source e,Finset.mem_image_of_mem _ he⟩
  have hBudget (x : Fin n) : (∑ t ∈ tests.filter (fun t => x ∈ read t), weight t) ≤ 1/100 := by
    have hEq : tests.filter (fun t => x ∈ read t) =
        buckets.sigma (fun b => (A.bucketAtoms (options b) (count b)).filter (fun s => x ∈ A.atomRead s)) := by
      ext t
      simp [tests,read,and_assoc]
    rw [hEq, Finset.sum_sigma]
    exact budget x
  obtain ⟨choice,hChoice,hAvoid⟩ := A.exists_terminal_selection_with_auxiliary J heads colors tests
    read bad weight hScope (fun i _ => A.atomBad_local i.2) (fun i _ => A.atomWeight_pos i.2) hBudget
    (fun i hi => (A.atomBad_mass_eq_parameter i.2
      ((A.mem_bucketAtoms _ _ _).mp (Finset.mem_sigma.mp hi).2).2.2).le)
  refine ⟨choice,hChoice,fun b hb => A.selectedFrom_card_lt_of_avoiding choice (options b) (count b) ?_⟩
  intro s hs
  exact hAvoid ⟨b,s⟩ (Finset.mem_sigma.mpr ⟨hb,hs⟩)

end
end WeakTotalColoring.OptionTable

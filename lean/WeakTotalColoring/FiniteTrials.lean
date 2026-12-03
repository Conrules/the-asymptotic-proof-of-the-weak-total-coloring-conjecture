import WeakTotalColoring.LocalLemma

namespace WeakTotalColoring
namespace FiniteProbability

universe u v

variable {A : Type u} {I : Type v}

/-- The distribution of a Bernoulli trial with success probability `p`. -/
def bernoulli (p : Rat) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : FiniteProbability Bool where
  support := [(true, p), (false, 1 - p)]
  nonneg := by
    intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl
    · exact h₀
    · exact (Rat.le_iff_sub_nonneg _ _).mp h₁
  normalized := by
    simp only [weightedSum, Rat.mul_one, Rat.add_zero]
    rw [Rat.add_comm, Rat.sub_add_cancel]

@[simp] theorem mass_bernoulli_true (p : Rat) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (bernoulli p h₀ h₁).mass id = p := by
  simp [bernoulli, mass, expectation, weightedSum, Rat.add_zero]

theorem expectation_bernoulli (p : Rat) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (f : Bool → Rat) :
    (bernoulli p h₀ h₁).expectation f = p * f true + (1 - p) * f false := by
  simp [bernoulli, expectation, weightedSum, Rat.add_zero]

private theorem weightedSum_repeated (choices : List A) (w : Rat) (event : A → Bool) :
    weightedSum (fun a => if event a then 1 else 0) (choices.map fun a => (a, w)) =
      ((choices.filter event).length : Rat) * w := by
  induction choices with
  | nil => simp [weightedSum]
  | cons a choices ih =>
    cases h : event a <;>
      simp [weightedSum, h, ih, Rat.add_zero, Rat.natCast_add, Rat.add_mul, Rat.add_comm]

/-- Uniform distribution on `Fin n`, for a nonempty range. -/
def uniformFin (n : Nat) (hn : 0 < n) : FiniteProbability (Fin n) where
  support := (List.finRange n).map fun a => (a, (n : Rat)⁻¹)
  nonneg := by
    intro row hrow
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn))
  normalized := by
    change weightedSum (fun a : Fin n => if (fun _ : Fin n => true) a then 1 else 0)
      ((List.finRange n).map fun a => (a, (n : Rat)⁻¹)) = 1
    rw [weightedSum_repeated]
    rw [show (List.finRange n).filter (fun _ => true) = List.finRange n from
      List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hn))

theorem uniformFin_mass_eq (n : Nat) (hn : 0 < n) (a : Fin n) :
    (uniformFin n hn).mass (fun b => decide (b = a)) = 1 / (n : Rat) := by
  let chosen := (List.finRange n).filter (fun b => decide (b = a))
  have hperm : chosen.Perm [a] := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (List.nodup_finRange n)) (by simp)).mpr
    intro b
    simp [List.mem_finRange]
  have hlen : chosen.length = 1 := hperm.length_eq
  unfold mass expectation uniformFin
  rw [weightedSum_repeated]
  change (chosen.length : Rat) * (n : Rat)⁻¹ = 1 / (n : Rat)
  simp [hlen, Rat.div_def]

/-- The distribution of independent trials with coordinates indexed by `Fin n`. -/
def independentTrials : {n : Nat} → {domain : Fin n → Type u} →
    ((i : Fin n) → FiniteProbability (domain i)) → FiniteProbability ((i : Fin n) → domain i)
  | 0, _, _ => point (fun i => i.elim0)
  | _ + 1, _, trial =>
    ((trial 0).product (independentTrials (fun i => trial i.succ))).map
      (fun pair => Fin.cases pair.1 pair.2)

theorem expectation_independentTrials_succ {n : Nat} {domain : Fin (n + 1) → Type u}
    (trial : (i : Fin (n + 1)) → FiniteProbability (domain i))
    (f : ((i : Fin (n + 1)) → domain i) → Rat) :
    (independentTrials trial).expectation f = (trial 0).expectation (fun a =>
      (independentTrials (fun i => trial i.succ)).expectation (fun tail => f (Fin.cases a tail))) := by
  rw [independentTrials, expectation_map, expectation_product]

theorem mass_independentTrials_succ {n : Nat} {domain : Fin (n + 1) → Type u}
    (trial : (i : Fin (n + 1)) → FiniteProbability (domain i))
    (event : ((i : Fin (n + 1)) → domain i) → Bool) :
    (independentTrials trial).mass event = (trial 0).expectation (fun a =>
      (independentTrials (fun i => trial i.succ)).mass (fun tail => event (Fin.cases a tail))) := by
  exact expectation_independentTrials_succ trial (fun ω => if event ω then 1 else 0)

/-- Each coordinate in the independent product has its specified marginal law. -/
theorem mass_coordinate {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i)) (i : Fin n) (event : domain i → Bool) :
    (independentTrials trial).mass (fun ω => event (ω i)) = (trial i).mass event := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [mass_independentTrials_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, mass_const, expectation_indicator]
    | succ i =>
      simp only [Fin.cases_succ, ih, expectation_const]

theorem almostSure_independentTrials {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (domain i)) (p : (i : Fin n) → domain i → Prop)
    (h : ∀ i, (trials i).AlmostSure (p i)) : (independentTrials trials).AlmostSure (fun ω => ∀ i, p i (ω i)) := by
  induction n with
  | zero => exact fun _ _ _ i => i.elim0
  | succ n ih =>
    let tailLaw := independentTrials (fun (i : Fin n) => trials i.succ)
    rw [independentTrials]
    apply almostSure_map
    change ((trials 0).bind (fun head => tailLaw.map (fun tail => (head, tail)))).AlmostSure
      (fun pair => ∀ i, p i (Fin.cases pair.1 pair.2 i))
    apply almostSure_bind
    intro row hrow hw
    apply almostSure_map
    have htail := ih (fun i => trials i.succ) (fun i => p i.succ) (fun i => h i.succ)
    exact htail.mono fun tail facts i => by
      cases i using Fin.cases with
      | zero => simpa using h 0 row hrow hw
      | succ i => simpa using facts i

/-- Combining coordinate laws depends only on their expectations against test functions. -/
theorem expectation_independentTrials_congr {n : Nat} {domain : Fin n → Type u}
    (P Q : (i : Fin n) → FiniteProbability (domain i))
    (h : ∀ i (f : domain i → Rat), (P i).expectation f = (Q i).expectation f)
    (g : ((i : Fin n) → domain i) → Rat) :
    (independentTrials P).expectation g = (independentTrials Q).expectation g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expectation_independentTrials_succ]
    rw [h 0]
    apply congrArg (Q 0).expectation
    funext a
    exact ih (fun i => P i.succ) (fun i => Q i.succ) (fun i => h i.succ) (fun tail => g (Fin.cases a tail))

/-- Taking a deterministic function of each coordinate preserves the product law. -/
theorem expectation_independentTrials_map {n : Nat} {domain : Fin n → Type u} {target : Fin n → Type v}
    (P : (i : Fin n) → FiniteProbability (domain i))
    (f : (i : Fin n) → domain i → target i) (g : ((i : Fin n) → target i) → Rat) :
    (independentTrials P).expectation (fun ω => g fun i => f i (ω i)) =
      (independentTrials (fun i => (P i).map (f i))).expectation g := by
  induction n with
  | zero =>
    simp only [independentTrials, expectation_point]
    apply congrArg g
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [expectation_independentTrials_succ, expectation_map]
    apply congrArg (P 0).expectation
    funext head
    rw [← ih (fun i => P i.succ) (fun i => f i.succ) (fun tail => g (Fin.cases (f 0 head) tail))]
    apply congrArg (independentTrials (fun (i : Fin n) => P i.succ)).expectation
    funext tail
    apply congrArg g
    funext i
    cases i using Fin.cases <;> simp

/-- The event is determined by the coordinates in `sites`. -/
def DependsOn {n : Nat} {domain : Fin n → Type u}
    (event : ((i : Fin n) → domain i) → Bool) (sites : Fin n → Prop) : Prop :=
  ∀ a b, (∀ i, sites i → a i = b i) → event a = event b

private theorem dependsOn_tail {n : Nat} {domain : Fin (n + 1) → Type u}
    {event : ((i : Fin (n + 1)) → domain i) → Bool} {sites : Fin (n + 1) → Prop}
    (h : DependsOn event sites) (head : domain 0) :
    DependsOn (fun tail => event (Fin.cases head tail)) (fun i : Fin n => sites i.succ) := by
  intro a b hab
  apply h
  intro i
  cases i using Fin.cases with
  | zero => intro _; simp
  | succ i => simpa using hab i

private theorem same_section_of_head_unused {n : Nat} {domain : Fin (n + 1) → Type u}
    {event : ((i : Fin (n + 1)) → domain i) → Bool} {sites : Fin (n + 1) → Prop}
    (h : DependsOn event sites) (hhead : ¬ sites 0) (a b : domain 0) :
    (fun tail => event (Fin.cases a tail)) = fun tail => event (Fin.cases b tail) := by
  funext tail
  apply h
  intro i
  cases i using Fin.cases with
  | zero => exact fun hi => (hhead hi).elim
  | succ i => intro _; simp

private theorem expectation_mul_of_constant (P : FiniteProbability A) (f g : A → Rat)
    (h : (∃ c, ∀ a, f a = c) ∨ (∃ c, ∀ a, g a = c)) :
    P.expectation (fun x => f x * g x) = P.expectation f * P.expectation g := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [show f = (fun _ => c) from funext hc, expectation_mul_left, expectation_const]
  · rw [show g = (fun _ => c) from funext hc, expectation_mul_right, expectation_const]

/-- Events depending on disjoint sets of independent coordinates are independent. -/
theorem mass_and_of_disjoint_coordinates {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i))
    (a b : ((i : Fin n) → domain i) → Bool) (S T : Fin n → Prop)
    (ha : DependsOn a S) (hb : DependsOn b T) (hST : ∀ i, S i → ¬ T i) :
    (independentTrials trial).mass (fun ω => a ω && b ω) =
      (independentTrials trial).mass a * (independentTrials trial).mass b := by
  induction n with
  | zero =>
    simp only [independentTrials, mass_point]
    let z : (i : Fin 0) → domain i := fun i => i.elim0
    change (if a z && b z then (1 : Rat) else 0) =
      (if a z then 1 else 0) * (if b z then 1 else 0)
    rcases Bool.eq_false_or_eq_true (a z) with haz | haz <;>
      rcases Bool.eq_false_or_eq_true (b z) with hbz | hbz <;> simp [haz, hbz]
  | succ n ih =>
    let tailDistribution := independentTrials (fun (i : Fin n) => trial i.succ)
    let ma (head : domain 0) := tailDistribution.mass (fun tail => a (Fin.cases head tail))
    let mb (head : domain 0) := tailDistribution.mass (fun tail => b (Fin.cases head tail))
    have row (head : domain 0) :
        tailDistribution.mass (fun tail => a (Fin.cases head tail) && b (Fin.cases head tail)) =
          ma head * mb head :=
      ih (fun i => trial i.succ) _ _ (fun i => S i.succ) (fun i => T i.succ)
        (dependsOn_tail ha head) (dependsOn_tail hb head) (fun i => hST i.succ)
    simp only [mass_independentTrials_succ]
    change (trial 0).expectation (fun head => tailDistribution.mass
        (fun tail => a (Fin.cases head tail) && b (Fin.cases head tail))) =
      (trial 0).expectation ma * (trial 0).expectation mb
    rw [funext row]
    apply expectation_mul_of_constant
    obtain ⟨fixed⟩ := (trial 0).nonempty
    by_cases hs : S 0
    · exact Or.inr ⟨mb fixed, fun head =>
        congrArg tailDistribution.mass (same_section_of_head_unused hb (hST 0 hs) head fixed)⟩
    · exact Or.inl ⟨ma fixed, fun head =>
        congrArg tailDistribution.mass (same_section_of_head_unused ha hs head fixed)⟩

/-- Two distinct coordinates have the product of their specified marginal laws. -/
theorem mass_two_coordinates {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i)) {i j : Fin n} (hij : i ≠ j)
    (a : domain i → Bool) (b : domain j → Bool) :
    (independentTrials trial).mass (fun ω => a (ω i) && b (ω j)) =
      (trial i).mass a * (trial j).mass b := by
  rw [mass_and_of_disjoint_coordinates trial (fun ω => a (ω i)) (fun ω => b (ω j))
    (· = i) (· = j) (fun _ _ h => congrArg a (h i rfl)) (fun _ _ h => congrArg b (h j rfl))
    (fun _ hi hj => hij (hi.symm.trans hj)), mass_coordinate, mass_coordinate]

/-- Avoiding a list of events depends on the union of their coordinate sets. -/
theorem dependsOn_avoids {n : Nat} {domain : Fin n → Type u}
    (bad : I → ((i : Fin n) → domain i) → Bool) (indices : List I) (sites : I → Fin n → Prop)
    (hread : ∀ i ∈ indices, DependsOn (bad i) (sites i)) :
    DependsOn (avoids bad indices) (fun k => ∃ i ∈ indices, sites i k) := by
  intro a b hab
  apply Bool.eq_iff_iff.mpr
  simp only [avoids_eq_true]
  have same (i : I) (hi : i ∈ indices) : bad i a = bad i b :=
    hread i hi a b (fun k hk => hab k ⟨i, hi, hk⟩)
  exact ⟨fun h i hi => (same i hi) ▸ h i hi, fun h i hi => (same i hi).symm ▸ h i hi⟩

/-- Factoring the joint event with avoidance of any collection of nonneighbors. -/
theorem occurrence_factors_of_local_dependencies {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i))
    (bad : I → ((i : Fin n) → domain i) → Bool) (indices : List I)
    (adj : I → I → Bool) (sites : I → Fin n → Prop)
    (hread : ∀ i ∈ indices, DependsOn (bad i) (sites i))
    (hdisjoint : ∀ i ∈ indices, ∀ j ∈ indices, j ≠ i → adj i j = false → ∀ k, sites i k → ¬ sites j k)
    (i : I) (hi : i ∈ indices) (S : List I) (hsub : S ⊆ indices) (hiS : i ∉ S)
    (hnon : ∀ j ∈ S, adj i j = false) :
    (independentTrials trial).occurrence bad i S =
      (independentTrials trial).mass (bad i) * (independentTrials trial).avoidance bad S := by
  apply mass_and_of_disjoint_coordinates trial (bad i) (avoids bad S) (sites i)
    (fun k => ∃ j ∈ S, sites j k) (hread i hi)
  · exact dependsOn_avoids bad S sites (fun j hj => hread j (hsub hj))
  · rintro k hk ⟨j, hj, hjk⟩
    have hji : j ≠ i := fun h => hiS (h ▸ hj)
    exact hdisjoint i hi j (hsub hj) hji (hnon j hj) k hk hjk

/-- Simultaneous avoidance from small event probabilities and local coordinate dependence. -/
theorem exists_avoiding_of_bounded_local_dependencies [DecidableEq I]
    {n : Nat} {domain : Fin n → Type u} (trial : (i : Fin n) → FiniteProbability (domain i))
    (bad : I → ((i : Fin n) → domain i) → Bool) (indices : List I)
    (adj : I → I → Bool) (sites : I → Fin n → Prop) (p : Rat) (d : Nat)
    (hnd : indices.Nodup) (hsmall : 4 * p * ((d : Rat) + 1) ≤ 1)
    (hdegree : ∀ i ∈ indices, (indices.filter (adj i)).length ≤ d)
    (hread : ∀ i ∈ indices, DependsOn (bad i) (sites i))
    (hdisjoint : ∀ i ∈ indices, ∀ j ∈ indices, j ≠ i → adj i j = false → ∀ k, sites i k → ¬ sites j k)
    (hbound : ∀ i ∈ indices, (independentTrials trial).mass (bad i) ≤ p) :
    ∃ ω, ∀ i ∈ indices, bad i ω = false := by
  let P := independentTrials trial
  have hpositive : 0 < P.avoidance bad indices := by
    apply P.lovasz_local_lemma_symmetric_of_independent bad indices adj p d hnd hsmall hdegree
    · intro i hi S _ hsub hin hnon
      exact occurrence_factors_of_local_dependencies trial bad indices adj sites hread hdisjoint
        i hi S hsub hin hnon
    · exact hbound
  obtain ⟨row, _, hrow⟩ := P.exists_of_mass_pos (avoids bad indices) hpositive
  exact ⟨row.1, (avoids_eq_true bad indices row.1).mp hrow⟩

end FiniteProbability
end WeakTotalColoring

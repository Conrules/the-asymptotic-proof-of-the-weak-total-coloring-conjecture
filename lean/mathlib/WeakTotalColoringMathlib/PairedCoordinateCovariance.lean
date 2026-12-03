import WeakTotalColoringMathlib.FiniteProductComparison

namespace WeakTotalColoring.RealFiniteProbability

open scoped Classical BigOperators
noncomputable section

universe u
variable {n : Nat} {A : Fin n → Type u}

abbrev Profiles (A : Fin n → Type u) := (i : Fin n) → A i
abbrev PairedProfiles (A : Fin n → Type u) := (i : Fin n) → A i × A i

def pairedTrials (P : (i : Fin n) → RealFiniteProbability (A i)) : RealFiniteProbability (PairedProfiles A) :=
  independentTrials (fun i => independentPair (P i) (P i))

def pairView (s : Finset (Fin n)) (a : PairedProfiles A) : Profiles A :=
  fun i => if i∈s then (a i).1 else (a i).2

def pairSwap (x : Fin n) (a : PairedProfiles A) : PairedProfiles A :=
  fun i => if i=x then (a i).swap else a i

private theorem expectation_subtract {Ω : Type*} (P : RealFiniteProbability Ω) (f g : Ω → ℝ) :
    P.expectation (fun a => f a-g a)=P.expectation f-P.expectation g := by
  have eq : (fun a => f a-g a)=fun a => f a+(-1:ℝ)*g a := by funext a; ring
  rw [eq,expectation_add,expectation_mul]
  ring

private theorem expectation_trials_congr (P Q : (i : Fin n) → RealFiniteProbability (A i))
    (same : ∀ i (f : A i → ℝ), (P i).expectation f=(Q i).expectation f) (f : Profiles A → ℝ) :
    (independentTrials P).expectation f=(independentTrials Q).expectation f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expectation_independentTrials_succ,expectation_independentTrials_succ,same 0]
    apply congrArg (Q 0).expectation
    funext z
    exact ih (fun j => P j.succ) (fun j => Q j.succ) (fun j => same j.succ) _

theorem expectation_pairedTrials (P : (i : Fin n) → RealFiniteProbability (A i))
    (f : Profiles A → Profiles A → ℝ) :
    (pairedTrials P).expectation (fun a => f (fun i => (a i).1) (fun i => (a i).2)) =
      (independentTrials P).expectation (fun left => (independentTrials P).expectation (f left)) := by
  induction n with
  | zero =>
    simp only [pairedTrials,independentTrials,expectation_point]
    congr 1 <;> funext i <;> exact i.elim0
  | succ n ih =>
    simp only [pairedTrials,expectation_independentTrials_succ,expectation_independentPair] at *
    apply congrArg (P 0).expectation
    funext a
    rw [expectation_comm (independentTrials fun j : Fin n => P j.succ) (P 0)]
    apply congrArg (P 0).expectation
    funext b
    have eq := ih (fun j => P j.succ) (fun left right => f (Fin.cases a left) (Fin.cases b right))
    refine Eq.trans ?_ eq
    apply congrArg (independentTrials fun j : Fin n => independentPair (P j.succ) (P j.succ)).expectation
    funext tail
    congr 1 <;> funext j <;> cases j using Fin.cases <;> rfl

theorem pairedTrials_swap_expectation (P : (i : Fin n) → RealFiniteProbability (A i))
    (x : Fin n) (f : PairedProfiles A → ℝ) :
    (pairedTrials P).expectation (fun a => f (pairSwap x a))=(pairedTrials P).expectation f := by
  let Q (i : Fin n) := independentPair (P i) (P i)
  let swap (i : Fin n) (a : A i × A i) := if i=x then a.swap else a
  change (independentTrials Q).expectation (fun a => f (fun i => swap i (a i)))=_
  rw [← expectation_independentTrials_map]
  apply expectation_trials_congr
  intro i g
  rw [expectation_map]
  by_cases site : i=x
  · unfold Q
    simp only [swap,if_pos site,expectation_independentPair,Prod.swap_prod_mk]
    exact expectation_comm _ _ _
  · simp [Q,swap,site]

theorem pairView_swap_self_of_absent (s : Finset (Fin n)) (i : Fin n) (fresh : i∉s) (a : PairedProfiles A) :
    pairView s (pairSwap i a)=pairView (insert i s) a := by
  funext j
  by_cases h : j=i
  · subst j
    simp [pairView,pairSwap,fresh]
  · simp [pairView,pairSwap,h]

theorem pairView_swap_insert (s : Finset (Fin n)) (i : Fin n) (fresh : i∉s) (a : PairedProfiles A) :
    pairView (insert i s) (pairSwap i a)=pairView s a := by
  funext j
  by_cases h : j=i
  · subst j
    simp [pairView,pairSwap,fresh]
  · simp [pairView,pairSwap,h]

/-- A joint change estimate for one coordinate controls the covariance
of two events. The two profiles can share any subset of their coordinates. -/
theorem mass_covariance_le_pair_influence (P : (i : Fin n) → RealFiniteProbability (A i))
    (first second : Profiles A → Prop) (influence : Fin n → PairedProfiles A → Prop)
    (controls : ∀ (i : Fin n) (s : Finset (Fin n)) (a : PairedProfiles A), i∉s →
      ¬(first (pairView Finset.univ a) ↔ first (pairView Finset.univ (pairSwap i a))) →
      ¬(second (pairView (insert i s) a) ↔ second (pairView s a)) → influence i a) :
    let Q := independentTrials P
    |Q.mass (fun a => first a ∧ second a)-Q.mass first*Q.mass second|≤
      ∑ i, (pairedTrials P).mass (influence i) := by
  let Q := independentTrials P
  let S := pairedTrials P
  let f (a : Profiles A) : ℝ := if first a then 1 else 0
  let g (a : Profiles A) : ℝ := if second a then 1 else 0
  let term (s : Finset (Fin n)) (a : PairedProfiles A) := f (pairView Finset.univ a)*g (pairView s a)
  let avg (s : Finset (Fin n)) := S.expectation (term s)
  have leftIs (a : PairedProfiles A) : pairView Finset.univ a=fun i => (a i).1 := by
    funext i; simp [pairView]
  have rightIs (a : PairedProfiles A) : pairView ∅ a=fun i => (a i).2 := by
    funext i; simp [pairView]
  have allLeft : avg Finset.univ=Q.mass (fun a => first a ∧ second a) := by
    unfold avg term
    simp_rw [leftIs]
    change (pairedTrials P).expectation _ = _
    rw [expectation_pairedTrials P (fun a _ => f a*g a)]
    change Q.expectation (fun a => Q.expectation (fun _ => f a*g a))=_
    simp only [expectation_const]
    unfold mass
    apply congrArg Q.expectation
    funext w
    by_cases h : first w <;> by_cases k : second w <;> simp [f,g,h,k]
  have noneLeft : avg ∅=Q.mass first*Q.mass second := by
    unfold avg term
    simp_rw [leftIs,rightIs]
    change (pairedTrials P).expectation _ = _
    rw [expectation_pairedTrials P (fun a b => f a*g b)]
    change Q.expectation (fun a => Q.expectation (fun b => f a*g b))=_
    simp only [expectation_mul]
    have eq : (fun a => f a*Q.expectation g)=fun a => Q.expectation g*f a := by
      funext a; exact mul_comm _ _
    rw [eq,expectation_mul,mul_comm]
    rfl
  have step (s : Finset (Fin n)) (i : Fin n) (fresh : i∉s) :
      |avg (insert i s)-avg s|≤S.mass (influence i) := by
    let df (a : PairedProfiles A) := f (pairView Finset.univ a)-f (pairView Finset.univ (pairSwap i a))
    let dg (a : PairedProfiles A) := g (pairView (insert i s) a)-g (pairView s a)
    let I := S.mass (influence i)
    let h (a : PairedProfiles A) := f (pairView Finset.univ a)*dg a
    let hs (a : PairedProfiles A) := f (pairView Finset.univ (pairSwap i a))*dg a
    have linear : S.expectation h=avg (insert i s)-avg s := by
      have point : h = fun a => term (insert i s) a-term s a := by
        funext a; unfold h term dg; ring
      rw [point,expectation_subtract]
    have mirror : S.expectation hs = -S.expectation h := by
      have swaps := pairedTrials_swap_expectation P i h
      have eq : (fun a => h (pairSwap i a))=fun a => (-1:ℝ)*hs a := by
        funext a
        unfold h hs dg
        rw [pairView_swap_insert s i fresh a,pairView_swap_self_of_absent s i fresh a]
        ring
      change S.expectation (fun a => h (pairSwap i a))=S.expectation h at swaps
      rw [eq,expectation_mul] at swaps
      linarith only [swaps]
    have double : S.expectation (fun a => df a*dg a)=2*S.expectation h := by
      have eq : (fun a => df a*dg a)=fun a => h a-hs a := by
        funext a; unfold df h hs; ring
      rw [eq,expectation_subtract,mirror]
      ring
    have bound (a : PairedProfiles A) : |df a*dg a|≤(if influence i a then (1:ℝ) else 0) := by
      by_cases occurred : influence i a
      · rw [if_pos occurred,abs_mul]
        have leftBound : |df a|≤1 := by unfold df f; split <;> split <;> norm_num
        have rightBound : |dg a|≤1 := by unfold dg g; split <;> split <;> norm_num
        exact (mul_le_mul leftBound rightBound (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      · rw [if_neg occurred]
        by_cases stableF : first (pairView Finset.univ a) ↔ first (pairView Finset.univ (pairSwap i a))
        · have hzero : df a=0 := by unfold df f; rw [propext stableF,sub_self]
          simp [hzero]
        · by_cases stableG : second (pairView (insert i s) a) ↔ second (pairView s a)
          · have hzero : dg a=0 := by unfold dg g; rw [propext stableG,sub_self]
            simp [hzero]
          · exact (occurred (controls i s a fresh stableF stableG)).elim
    have high : S.expectation (fun a => df a*dg a)≤I := by
      unfold I mass
      apply S.expectation_mono_of_almostSure
      intro row _ _
      exact (le_abs_self _).trans (bound row.1)
    have low : (-1:ℝ)*S.expectation (fun a => df a*dg a)≤I := by
      rw [← expectation_mul]
      unfold I mass
      apply S.expectation_mono_of_almostSure
      intro row _ _
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (bound row.1)
    change |avg (insert i s)-avg s|≤I
    rw [← linear]
    apply abs_le.mpr
    have I0 := (mass_interval S (influence i)).1
    rw [double] at high low
    constructor <;> linarith only [high,low,I0]
  have total (s : Finset (Fin n)) : |avg s-avg ∅|≤∑ i ∈ s, S.mass (influence i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s fresh ih =>
      rw [Finset.sum_insert fresh]
      exact (abs_sub_le _ (avg s) _).trans (add_le_add (step s i fresh) ih)
  have h := total Finset.univ
  rw [allLeft,noneLeft] at h
  exact h

end
end WeakTotalColoring.RealFiniteProbability

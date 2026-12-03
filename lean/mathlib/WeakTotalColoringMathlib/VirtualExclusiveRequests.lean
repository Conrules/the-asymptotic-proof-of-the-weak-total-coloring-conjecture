import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.FiniteUniformMass

namespace WeakTotalColoring.VirtualColoring

open scoped Classical BigOperators
open RealFiniteProbability

noncomputable section

variable {I : Type*} [Fintype I]

private def hit (i : I) (x : I → Bool) : Prop := x i = true

private def singleHit (i : I) (x : I → Bool) : Prop := x = fun j => decide (j = i)

private def noneHit (x : I → Bool) : Prop := x = fun _ => false

omit [Fintype I] in
private theorem hit_of_only {i : I} {x : I → Bool} (hi : singleHit i x) : hit i x := by
  simp [hit, singleHit] at hi ⊢
  rw [hi]
  simp

omit [Fintype I] in
private theorem oneHot (x : I → Bool) (i : I) (h : hit i x)
    (unique : ∀ j, hit j x → j = i) : singleHit i x := by
  unfold singleHit
  funext j
  by_cases eq : j = i
  · subst j
    simpa [hit] using h
  · have no : x j = false := by
      cases val : x j
      · rfl
      · exact False.elim (eq (unique j val))
    simp [eq, no]

omit [Fintype I] in
private theorem only_unique {i j : I} {x : I → Bool} (hi : singleHit i x) (hj : singleHit j x) : i = j := by
  have hitI := hit_of_only hi
  unfold hit at hitI
  rw [show x = (fun k => decide (k = j)) from hj] at hitI
  exact of_decide_eq_true hitI

omit [Fintype I] in
private theorem noneHit_iff {x : I → Bool} : noneHit x ↔ ¬ ∃ i, hit i x := by
  constructor
  · rintro hx ⟨i, hi⟩
    unfold noneHit at hx
    rw [hit, hx] at hi
    contradiction
  · intro no
    unfold noneHit
    funext i
    cases h : x i
    · rfl
    · exact False.elim (no ⟨i,h⟩)

private theorem mass_eq_of_almostSure_iff {Ω : Type*} (P : RealFiniteProbability Ω) (a b : Ω → Prop)
    (same : P.AlmostSure (fun x => a x ↔ b x)) : P.mass a = P.mass b := by
  unfold RealFiniteProbability.mass
  apply P.expectation_congr_of_almostSure
  intro row hr hp
  have h := same row hr hp
  simp only [h]

private theorem mass_complement {Ω : Type*} (P : RealFiniteProbability Ω) (a : Ω → Prop) :
    P.mass (fun x => ¬ a x) = 1 - P.mass a := by
  have yes : (fun x => a x ∨ ¬ a x) = fun _ => True := by
    funext x
    exact propext (iff_true_intro (Classical.em (a x)))
  have h := FiniteProbability.real_mass_disjoint_add P a (fun x => ¬ a x) (fun _ ha no => no ha)
  rw [yes, RealFiniteProbability.mass_const, if_pos trivial] at h
  linarith

private theorem event_mass_le_from_atoms (P Q : RealFiniteProbability (I → Bool))
    (exclusive : P.AlmostSure (fun x => ∀ i j, hit i x → hit j x → i = j))
    (none : P.mass noneHit ≤ Q.mass noneHit) (atoms : ∀ i, Q.mass (singleHit i) ≤ P.mass (singleHit i))
    (E : (I → Bool) → Prop) :
    P.mass E ≤ Q.mass E + ∑ i : I, (P.mass (singleHit i) - Q.mass (singleHit i)) := by
  let noHit := fun x => E x ∧ noneHit x
  let oneHit := fun i x => E x ∧ singleHit i x
  let anyOne := fun x => ∃ i ∈ (Finset.univ : Finset (I)), oneHit i x
  let covered := fun x => noHit x ∨ anyOne x
  have covers : P.AlmostSure (fun x => E x ↔ covered x) := by
    refine exclusive.mono (fun x unique => ⟨fun hx => ?_, ?_⟩)
    · by_cases h : ∃ i, hit i x
      · obtain ⟨i,hi⟩ := h
        exact .inr ⟨i, Finset.mem_univ _, hx, oneHot x i hi (fun j hj => unique j i hj hi)⟩
      · exact .inl ⟨hx, noneHit_iff.mpr h⟩
    · rintro (a | ⟨_,_,a⟩) <;> exact a.1
  have split (R : RealFiniteProbability (I → Bool)) :
      R.mass covered = R.mass noHit + ∑ i : I, R.mass (oneHit i) := by
    rw [FiniteProbability.real_mass_disjoint_add R noHit anyOne
      (fun x h ⟨i,_,one⟩ => (noneHit_iff.mp h.2) ⟨i, hit_of_only one.2⟩)]
    rw [FiniteProbability.real_mass_union_unique R Finset.univ oneHit
      (fun _ _ _ _ _ a b => only_unique a.2 b.2)]
  have noneBound : P.mass noHit ≤ Q.mass noHit := by
    by_cases empty : E (fun _ => false)
    · have eq : noHit = noneHit := by
        funext x; apply propext
        exact ⟨And.right, fun h => ⟨(show x = fun _ => false from h).symm ▸ empty,h⟩⟩
      rwa [eq]
    · have eq : noHit = fun _ => False := by
        funext x; apply propext
        exact ⟨fun h => empty ((show x = fun _ => false from h.2) ▸ h.1), False.elim⟩
      rw [eq]
      simp
  have oneBound (i : I) :
      P.mass (oneHit i) ≤ Q.mass (oneHit i) + (P.mass (singleHit i) - Q.mass (singleHit i)) := by
    by_cases good : E (fun j => decide (j = i))
    · have eq : oneHit i = singleHit i := by
        funext x; apply propext
        exact ⟨And.right, fun h => ⟨(show x = fun j => decide (j = i) from h).symm ▸ good,h⟩⟩
      rw [eq]
      linarith
    · have eq : oneHit i = fun _ => False := by
        funext x; apply propext
        exact ⟨fun h => good ((show x = fun j => decide (j = i) from h.2) ▸ h.1), False.elim⟩
      rw [eq]
      simpa using sub_nonneg.mpr (atoms i)
  have qCovered : Q.mass covered ≤ Q.mass E :=
    Q.mass_mono_of_event_imp (fun _ h => by rcases h with a | ⟨_,_,a⟩ <;> exact a.1)
  have pEq := mass_eq_of_almostSure_iff P E covered covers
  rw [split] at qCovered pEq
  have sumBound := Finset.sum_le_sum (s := (Finset.univ : Finset (I))) (fun i _ => oneBound i)
  rw [Finset.sum_add_distrib] at sumBound
  linarith


/-- Replacing a row of mutually exclusive requests by independent hits
preserves the probability of every event up to the sum of ordered
two-hit probabilities. The conclusion also applies to any comparison
law with the same single-request masses. -/
theorem exclusive_request_approximation (P Q : RealFiniteProbability (I → Bool))
    (exclusive : P.AlmostSure (fun x => ∀ i j, x i = true → x j = true → i = j))
    (marginal : ∀ i, P.mass (fun x => x i = true) = Q.mass (fun x => x i = true))
    (E : (I → Bool) → Prop) :
    |P.mass E - Q.mass E| ≤
      ∑ i : I, ∑ j ∈ Finset.univ.erase i, Q.mass (fun x => x i = true ∧ x j = true) := by
  have agree (i : I) : P.mass (hit i) = Q.mass (hit i) := marginal i
  have onlyP (i : I) : P.mass (singleHit i) = P.mass (hit i) := by
    apply mass_eq_of_almostSure_iff
    exact exclusive.mono (fun x unique => ⟨hit_of_only, fun h =>
      oneHot x i h (fun j hj => unique j i hj h)⟩)
  have onlyQ (i : I) : Q.mass (singleHit i) ≤ Q.mass (hit i) :=
    Q.mass_mono_of_event_imp (fun _ => hit_of_only)
  have atoms (i : I) : Q.mass (singleHit i) ≤ P.mass (singleHit i) :=
    (onlyQ i).trans_eq ((agree i).symm.trans (onlyP i).symm)
  let anyHit := fun x : I → Bool => ∃ i, hit i x
  have anyP : P.mass anyHit = ∑ i : I, P.mass (hit i) := by
    have same : P.AlmostSure (fun x => anyHit x ↔ ∃ i ∈ (Finset.univ : Finset (I)), singleHit i x) := by
      refine exclusive.mono fun x unique => ⟨?_, ?_⟩
      · rintro ⟨i,hi⟩
        exact ⟨i, Finset.mem_univ _, oneHot x i hi (fun j hj => unique j i hj hi)⟩
      · rintro ⟨i,_,hi⟩
        exact ⟨i,hit_of_only hi⟩
    rw [mass_eq_of_almostSure_iff P _ _ same,
      FiniteProbability.real_mass_union_unique P Finset.univ singleHit (fun _ _ _ _ _ => only_unique)]
    simp_rw [onlyP]
  have anyQ : Q.mass anyHit ≤ ∑ i : I, Q.mass (hit i) := by
    have eq : anyHit = (fun x => ∃ i ∈ (Finset.univ : Finset (I)), hit i x) := by
      funext x; simp [anyHit]
    rw [eq]
    exact Q.mass_exists_finset_le Finset.univ hit
  have below : Q.mass anyHit ≤ P.mass anyHit := by
    rw [anyP]
    simpa only [agree] using anyQ
  have none : P.mass noneHit ≤ Q.mass noneHit := by
    have eq : noneHit = fun x => ¬ anyHit x := by funext x; exact propext noneHit_iff
    rw [eq, mass_complement, mass_complement]
    linarith
  have deficit (i : I) : P.mass (singleHit i) - Q.mass (singleHit i) ≤
      ∑ j ∈ Finset.univ.erase i, Q.mass (fun x => hit i x ∧ hit j x) := by
    let excess := fun x => hit i x ∧ ¬ singleHit i x
    have split : (fun x => singleHit i x ∨ excess x) = hit i := by
      funext x
      apply propext
      exact ⟨fun h => h.elim hit_of_only And.left, fun h => by
        by_cases ho : singleHit i x
        · exact .inl ho
        · exact .inr ⟨h,ho⟩⟩
    have parts := FiniteProbability.real_mass_disjoint_add Q (singleHit i) excess (fun _ unique extra => extra.2 unique)
    rw [split] at parts
    have upper : Q.mass excess ≤ ∑ j ∈ Finset.univ.erase i, Q.mass (fun x => hit i x ∧ hit j x) := by
      have implies (x : I → Bool) (bad : excess x) : ∃ j ∈ Finset.univ.erase i, hit i x ∧ hit j x := by
        by_contra absent
        apply bad.2
        apply oneHot _ _ bad.1
        intro j hj
        by_contra different
        exact absent ⟨j, Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩, bad.1, hj⟩
      exact (Q.mass_mono_of_event_imp implies).trans (Q.mass_exists_finset_le _ _)
    rw [onlyP i, agree i, parts]
    linarith
  have first := event_mass_le_from_atoms P Q exclusive none atoms E
  have second := event_mass_le_from_atoms P Q exclusive none atoms (fun x => ¬ E x)
  rw [mass_complement, mass_complement] at second
  have sumBound := Finset.sum_le_sum (s := (Finset.univ : Finset (I))) (fun i _ => deficit i)
  change |P.mass E - Q.mass E| ≤ ∑ i : I, ∑ j ∈ Finset.univ.erase i,
    Q.mass (fun x => hit i x ∧ hit j x)
  apply abs_le.mpr
  constructor <;> linarith only [first, second, sumBound]

end

end WeakTotalColoring.VirtualColoring


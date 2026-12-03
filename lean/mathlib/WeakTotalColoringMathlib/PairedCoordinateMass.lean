import WeakTotalColoringMathlib.PairedCoordinateCovariance

namespace WeakTotalColoring.RealFiniteProbability

open scoped Classical BigOperators
noncomputable section

universe u
variable {n : Nat} {A : Fin n → Type u}

theorem mass_trials_on_finset (P : (i : Fin n) → RealFiniteProbability (A i))
    (s : Finset (Fin n)) (tests : (i : Fin n) → A i → Prop) :
    (independentTrials P).mass (fun a => ∀ i ∈ s, tests i (a i)) =
      ∏ i ∈ s, (P i).mass (tests i) := by
  rw [mass_all_coordinates P (fun i a => i∈s → tests i a)]
  calc
    _ = ∏ i ∈ s, (P i).mass (fun a => i∈s → tests i a) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ absent
      simp [absent]
    _ = _ := Finset.prod_congr rfl (fun i inside => by simp [inside])

private def testAt (i : Fin n) (f : A i → Prop) (j : Fin n) (a : A j) : Prop :=
  ∀ e : j=i, f (e ▸ a)

private theorem testAt_hit (i : Fin n) (f : A i → Prop) (a : A i) : testAt i f i a ↔ f a :=
  ⟨fun h => h rfl,by intro hf e; exact hf⟩

private theorem testAt_absent (i j : Fin n) (f : A i → Prop) (a : A j) (h : j≠i) : testAt i f j a :=
  fun eq => (h eq).elim

theorem mass_real_trial_coordinate (P : (i : Fin n) → RealFiniteProbability (A i))
    {i : Fin n} (event : A i → Prop) :
    (independentTrials P).mass (fun a => event (a i))=(P i).mass event := by
  have h := mass_trials_on_finset P {i} (testAt i event)
  simp only [Finset.mem_singleton,forall_eq,Finset.prod_singleton,testAt_hit] at h
  exact h.trans (mass_congr_event _ (testAt_hit i event))

theorem mass_real_trial_coordinates_two (P : (i : Fin n) → RealFiniteProbability (A i))
    {i j : Fin n} (ne : i≠j) (e : A i → Prop) (f : A j → Prop) :
    (independentTrials P).mass (fun a => e (a i) ∧ f (a j))=(P i).mass e*(P j).mass f := by
  let tests (l : Fin n) (w : A l) := testAt i e l w ∧ testAt j f l w
  have ownI (a : A i) : tests i a ↔ e a := by simp [tests,testAt_hit,testAt_absent j i f a ne]
  have ownJ (a : A j) : tests j a ↔ f a := by simp [tests,testAt_hit,testAt_absent i j e a ne.symm]
  have all (a : Profiles A) : (∀ l ∈ ({i,j}:Finset (Fin n)), tests l (a l)) ↔ e (a i) ∧ f (a j) := by
    simp [Finset.mem_insert,forall_eq_or_imp,ownI,ownJ]
  have eq := mass_trials_on_finset P {i,j} tests
  simp_rw [all] at eq
  rw [Finset.prod_insert (by simp [ne]),Finset.prod_singleton,
    mass_congr_event _ ownI,mass_congr_event _ ownJ] at eq
  exact eq

theorem mass_real_trial_coordinates_three (P : (i : Fin n) → RealFiniteProbability (A i))
    {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (e : A i → Prop) (f : A j → Prop) (g : A k → Prop) :
    (independentTrials P).mass (fun a => e (a i) ∧ f (a j) ∧ g (a k))=
      (P i).mass e*((P j).mass f*(P k).mass g) := by
  let tests (l : Fin n) (w : A l) := testAt i e l w ∧ testAt j f l w ∧ testAt k g l w
  have ownI (a : A i) : tests i a ↔ e a :=
    by simp [tests,testAt_hit,testAt_absent j i f a ij,testAt_absent k i g a ik]
  have ownJ (a : A j) : tests j a ↔ f a :=
    by simp [tests,testAt_hit,testAt_absent i j e a ij.symm,testAt_absent k j g a jk]
  have ownK (a : A k) : tests k a ↔ g a :=
    by simp [tests,testAt_hit,testAt_absent i k e a ik.symm,testAt_absent j k f a jk.symm]
  have all (a : Profiles A) :
      (∀ l ∈ ({i,j,k}:Finset (Fin n)), tests l (a l)) ↔ e (a i) ∧ f (a j) ∧ g (a k) := by
    simp [Finset.mem_insert,forall_eq_or_imp,ownI,ownJ,ownK]
  have eq := mass_trials_on_finset P {i,j,k} tests
  simp_rw [all] at eq
  rw [Finset.prod_insert (by simp [ij,ik]),Finset.prod_insert (by simp [jk]),Finset.prod_singleton,
    mass_congr_event _ ownI,mass_congr_event _ ownJ,mass_congr_event _ ownK] at eq
  exact eq

theorem mass_pairHits_le {Ω : Type*} (P : RealFiniteProbability Ω) (event : Ω → Prop) :
    (independentPair P P).mass (fun a => event a.1 ∨ event a.2)≤2*P.mass event := by
  have a := mass_independentPair_fst P P event
  have b : (independentPair P P).mass (fun a => event a.2)=P.mass event := by
    simpa using mass_independentPair P P (fun _ => True) event
  have h := (independentPair P P).mass_or_le (fun a => event a.1) (fun a => event a.2)
  rw [a,b] at h
  linarith only [h]

theorem mass_pairHits_both_of_disjoint {Ω : Type*} (P : RealFiniteProbability Ω) (e f : Ω → Prop)
    (disjoint : ∀ a, e a → f a → False) :
    (independentPair P P).mass (fun a => (e a.1 ∨ e a.2) ∧ (f a.1 ∨ f a.2))≤
      2*(P.mass e*P.mass f) := by
  have split := (independentPair P P).mass_mono_of_event_imp
    (first := fun a => (e a.1 ∨ e a.2) ∧ (f a.1 ∨ f a.2))
    (second := fun a => (e a.1 ∧ f a.2) ∨ (f a.1 ∧ e a.2)) (by
      intro a h
      rcases h with ⟨he | he,hf | hf⟩
      · exact (disjoint a.1 he hf).elim
      · exact .inl ⟨he,hf⟩
      · exact .inr ⟨hf,he⟩
      · exact (disjoint a.2 he hf).elim)
  refine split.trans (((independentPair P P).mass_or_le _ _).trans_eq ?_)
  rw [mass_independentPair,mass_independentPair]
  ring

end
end WeakTotalColoring.RealFiniteProbability

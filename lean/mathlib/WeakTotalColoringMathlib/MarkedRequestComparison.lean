import WeakTotalColoringMathlib.VirtualExclusiveRequests
import WeakTotalColoringMathlib.RealFiniteBlockTrials
import WeakTotalColoringMathlib.FiniteProbabilityProducts

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability

universe u
variable {T I : Type u} [Fintype T] [Fintype I]

private def encodeRequests (z : Option T × (I → Bool)) : T ⊕ I → Bool
  | .inl t => decide (z.1 = some t)
  | .inr i => z.2 i

omit [Fintype T] [Fintype I] in
private theorem encodeRequests_injective : Function.Injective (@encodeRequests T I) := by
  intro a b h
  apply Prod.ext
  · cases first : a.1 <;> cases second : b.1
    · rfl
    · rename_i t
      have e := congrFun h (.inl t)
      simp [encodeRequests,first,second] at e
    · rename_i t
      have e := congrFun h (.inl t)
      simp [encodeRequests,first,second] at e
    · rename_i t u
      have e := congrFun h (.inl t)
      simpa [encodeRequests,first,second,eq_comm] using e
  · funext i
    exact congrFun h (.inr i)

variable (P : RealFiniteProbability (Option T × (I → Bool)))

def requestProbability (i : I) : ℝ := P.mass (fun z => z.2 i = true)

def requestCoin (i : I) : RealFiniteProbability Bool :=
  RealFiniteProbability.bernoulli (requestProbability P i)
    (P.mass_nonneg _) (P.mass_le_one _)

omit [Fintype T] [Fintype I] in
theorem requestCoin_mass (i : I) : (requestCoin P i).mass (fun b => b = true) = requestProbability P i := by
  simp [requestCoin,RealFiniteProbability.bernoulli,RealFiniteProbability.mass,RealFiniteProbability.expectation,
    RealFiniteProbability.weightedSum]

def independentMarkedRequests : RealFiniteProbability (Option T × (I → Bool)) :=
  independentPair (P.map Prod.fst) (finiteTrials (requestCoin P))

omit [Fintype I] in
private theorem markTime_sum :
    (∑ t : T, P.mass (fun z => z.1 = some t)) = P.mass (fun z => z.1.isSome = true) := by
  have event : (fun z : Option T × (I → Bool) => z.1.isSome = true) =
      fun z => ∃ t ∈ (Finset.univ : Finset T), z.1 = some t := by
    funext z
    cases z.1 <;> simp
  rw [event,FiniteProbability.real_mass_union_unique P Finset.univ _]
  intro z t u _ _ ht hu
  exact Option.some.inj (ht.symm.trans hu)

/-- In each row, the complete color record can be kept intact while
substituting independent head requests. The error counts the ideal
collisions between the color record and heads and among distinct heads. -/
theorem markedRequest_approximation
    (exclusive : P.AlmostSure (fun z =>
      (∀ i j, z.2 i = true → z.2 j = true → i = j) ∧
        ∀ i, z.1.isSome = true → z.2 i = false))
    (event : Option T × (I → Bool) → Prop) :
    |P.mass event-(independentMarkedRequests P).mass event| ≤
      (2*P.mass (fun z => z.1.isSome = true)+∑ i : I, requestProbability P i) *
        (∑ i : I, requestProbability P i) := by
  let _ : DecidableEq (T ⊕ I) := fun x y => Classical.propDecidable (x = y)
  let E (flags : T ⊕ I → Bool) := ∃ z : Option T × (I → Bool), encodeRequests z = flags ∧ event z
  let Q := independentMarkedRequests P
  have read (z : Option T × (I → Bool)) : E (encodeRequests z) ↔ event z :=
    ⟨fun ⟨_,eq,good⟩ => encodeRequests_injective eq ▸ good,fun h => ⟨z,rfl,h⟩⟩
  have pRead : (P.map encodeRequests).mass E = P.mass event := by
    rw [mass_map]
    exact mass_congr_event P read
  have qRead : (Q.map encodeRequests).mass E = Q.mass event := by
    rw [mass_map]
    exact mass_congr_event Q read
  have lawExclusive : (P.map encodeRequests).AlmostSure
      (fun r => ∀ a b, r a = true → r b = true → a = b) := by
    apply P.almostSure_map
    refine exclusive.mono ?_
    intro z h a b ha hb
    cases a with
    | inl t =>
      change decide (z.1 = some t) = true at ha
      have mark := of_decide_eq_true ha
      cases b with
      | inl u =>
        change decide (z.1 = some u) = true at hb
        exact congrArg Sum.inl (Option.some.inj (mark.symm.trans (of_decide_eq_true hb)))
      | inr j =>
        exact Bool.noConfusion (hb.symm.trans (h.2 j (by simp [mark])))
    | inr i =>
      cases b with
      | inl t =>
        change decide (z.1 = some t) = true at hb
        exact Bool.noConfusion (ha.symm.trans (h.2 i (by simp [of_decide_eq_true hb])))
      | inr j => exact congrArg Sum.inr (h.1 i j ha hb)
  let mark (t : T) := P.mass (fun z => z.1 = some t)
  let head := requestProbability P
  let H := ∑ i : I, head i
  let C := P.mass (fun z => z.1.isSome = true)
  have h0 (i : I) : 0 ≤ head i := P.mass_nonneg _
  have c0 (t : T) : 0 ≤ mark t := P.mass_nonneg _
  have cSum : (∑ t : T, mark t) = C := markTime_sum P
  have markLaw (t : T) : Q.mass (fun z => z.1 = some t) = mark t := by
    unfold Q independentMarkedRequests
    rw [mass_independentPair_fst _ _ (fun a => a = some t),mass_map]
  have headLaw (i : I) : Q.mass (fun z => z.2 i = true) = head i := by
    unfold Q independentMarkedRequests
    calc
      _ = (finiteTrials (requestCoin P)).mass (fun z => z i = true) := by
        simpa only [true_and,mass_const,if_true,one_mul] using
          (mass_independentPair (P.map Prod.fst) (finiteTrials (requestCoin P)) (fun _ => True) (fun z => z i = true))
      _ = _ := (mass_finiteTrials_coordinate (requestCoin P) i (fun b => b = true)).trans (requestCoin_mass P i)
  have marginals (i : T ⊕ I) : (P.map encodeRequests).mass (fun z => z i = true) =
      (Q.map encodeRequests).mass (fun z => z i = true) := by
    rw [mass_map,mass_map]
    cases i with
    | inl t => simpa only [encodeRequests,decide_eq_true_eq] using (markLaw t).symm
    | inr i => exact (headLaw i).symm
  let pair (a b : T ⊕ I) := (Q.map encodeRequests).mass (fun z => z a = true ∧ z b = true)
  have twoMarks {t u : T} (different : t ≠ u) : pair (.inl t) (.inl u) = 0 := by
    unfold pair
    rw [mass_map]
    refine (mass_congr_event Q (b := fun _ => False) ?_).trans (by simp)
    intro z
    simp only [encodeRequests,decide_eq_true_eq]
    exact ⟨fun h => different (Option.some.inj (h.1.symm.trans h.2)),False.elim⟩
  have markHead (t : T) (i : I) : pair (.inl t) (.inr i) = mark t * head i := by
    unfold pair Q independentMarkedRequests
    simp only [mass_map,encodeRequests,decide_eq_true_eq]
    rw [mass_independentPair (P.map Prod.fst) (finiteTrials (requestCoin P)) (fun z => z = some t) (fun z => z i = true),
      mass_map,mass_finiteTrials_coordinate (requestCoin P) i (fun b => b = true),requestCoin_mass]
  have headMark (i : I) (t : T) : pair (.inr i) (.inl t) = head i * mark t := by
    simpa only [pair,and_comm,mul_comm] using markHead t i
  have twoHeads {i j : I} (different : i ≠ j) : pair (.inr i) (.inr j) = head i * head j := by
    unfold pair Q independentMarkedRequests
    rw [mass_map]
    simp only [encodeRequests]
    rw [show (fun z : Option T × (I → Bool) => z.2 i = true ∧ z.2 j = true) =
        (fun z => True ∧ (z.2 i = true ∧ z.2 j = true)) by funext z; simp only [true_and],
      mass_independentPair (P.map Prod.fst) (finiteTrials (requestCoin P)) (fun _ => True) (fun z => z i = true ∧ z j = true),
      mass_const,if_true,one_mul,
      mass_finiteTrials_coordinates (requestCoin P) different (fun b => b = true) (fun b => b = true),
      requestCoin_mass, requestCoin_mass]
  have markRow (t : T) : (∑ j ∈ Finset.univ.erase (Sum.inl t : T ⊕ I), pair (.inl t) j) ≤ mark t * H := by
    let cap : T ⊕ I → ℝ := fun j => match j with
      | .inl _ => 0
      | .inr k => mark t * head k
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase (Sum.inl t : T ⊕ I), cap j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        cases j with
        | inl u => exact (twoMarks (fun eq => (Finset.mem_erase.mp hj).1 (congrArg Sum.inl eq.symm))).le
        | inr i => exact (markHead t i).le
      _ ≤ ∑ j : T ⊕ I, cap j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => by cases j <;> dsimp [cap]; exacts [le_rfl,mul_nonneg (c0 _) (h0 _)])
      _ = _ := by simp [Fintype.sum_sum_type,cap,H,Finset.mul_sum]
  have headRow (i : I) : (∑ j ∈ Finset.univ.erase (Sum.inr i : T ⊕ I), pair (.inr i) j) ≤ head i*(C+H) := by
    let cap : T ⊕ I → ℝ := fun j => match j with
      | .inl t => head i * mark t
      | .inr k => head i * head k
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase (Sum.inr i : T ⊕ I), cap j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        cases j with
        | inl t => exact (headMark i t).le
        | inr j => exact (twoHeads (fun eq => (Finset.mem_erase.mp hj).1 (congrArg Sum.inr eq.symm))).le
      _ ≤ ∑ j : T ⊕ I, cap j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => by cases j <;> dsimp [cap]; exacts [mul_nonneg (h0 _) (c0 _),mul_nonneg (h0 _) (h0 _)])
      _ = _ := by simp only [Fintype.sum_sum_type,cap,← Finset.mul_sum,cSum,H,mul_add]
  have collision := exclusive_request_approximation (P.map encodeRequests) (Q.map encodeRequests) lawExclusive marginals E
  rw [pRead,qRead] at collision
  refine collision.trans ?_
  change (∑ i : T ⊕ I, ∑ j ∈ Finset.univ.erase i, pair i j) ≤ (2*C+H)*H
  rw [Fintype.sum_sum_type]
  calc
    _ ≤ (∑ t : T, mark t * H) + ∑ i : I, head i*(C+H) :=
      add_le_add (Finset.sum_le_sum (fun t _ => markRow t)) (Finset.sum_le_sum (fun i _ => headRow i))
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,cSum]; change C*H+H*(C+H) = _; ring

end
end WeakTotalColoring.VirtualColoring

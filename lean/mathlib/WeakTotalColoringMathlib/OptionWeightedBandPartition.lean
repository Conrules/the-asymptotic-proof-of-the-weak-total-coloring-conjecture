import WeakTotalColoringMathlib.OptionWeightedPartition
import WeakTotalColoringMathlib.OptionTerminalWeighted

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def coefficientSupport (coeff : A.Id → Nat) : Finset A.Id :=
  Finset.univ.filter (fun e => 0 < coeff e)

theorem coefficient_zero_of_not_supported (coeff : A.Id → Nat) (e : A.Id) (h : e ∉ A.coefficientSupport coeff) :
    coeff e = 0 := by
  by_contra different
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero different⟩)

theorem coefficientSupport_card_le (coeff : A.Id → Nat) :
    (A.coefficientSupport coeff).card ≤ ∑ e : A.Id, coeff e := by
  calc
    _ = ∑ _e ∈ A.coefficientSupport coeff, (1 : Nat) := by simp
    _ ≤ ∑ e ∈ A.coefficientSupport coeff, coeff e :=
      Finset.sum_le_sum (fun e em => (Finset.mem_filter.mp em).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem nat_div_rat_le (a : Nat) {b : Nat} (b0 : 0 < b) :
    ((a/b : Nat) : ℚ) ≤ (a : ℚ)/(b : ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast b0)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

/-- A uniform coefficient cap needs at most a linear number of
matching pieces when the tested support has quadratic cardinality. -/
theorem exists_light_weighted_partition (coeff : A.Id → Nat) {D L H : Nat}
    (D0 : 0 < D) (L0 : 0 < L) (H0 : 0 < H)
    (degrees : ∀ x, G.degree x ≤ D) (coefficientCap : ∀ e, coeff e ≤ H)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length) :
    ∃ (P : A.WeightedPartition (A.coefficientSupport coeff) D) (β : Fin P.count → ℚ),
      (∀ j, 0 < β j) ∧
      (∀ j e, e ∈ (P.piece A j).options → (coeff e : ℚ)*A.weight e ≤ β j) ∧
      (∑ j : Fin P.count, β j) ≤
        (((∑ e : A.Id, coeff e : Nat) : ℚ)/(D : ℚ)+(2*(D : ℚ)+1))*((H : ℚ)/(L : ℚ)) := by
  obtain ⟨P,hCount⟩ := A.exists_weighted_matching_partition (A.coefficientSupport coeff) D0 degrees
  have hH : (0 : ℚ) < H := by exact_mod_cast H0
  have hL : (0 : ℚ) < L := by exact_mod_cast L0
  refine ⟨P,fun _ => (H : ℚ)/(L : ℚ),fun _ => div_pos hH hL,?_,?_⟩
  · intro j e em
    simpa only [mul_one_div] using mul_le_mul (show (coeff e : ℚ) ≤ H by exact_mod_cast coefficientCap e)
      (A.option_weight_le_inverse L0 sizes e) (by unfold weight; positivity) hH.le
  · have hCountR : (P.count : ℚ) ≤ ((A.coefficientSupport coeff).card/D : Nat)+(2*(D : ℚ)+1) := by
      exact_mod_cast hCount
    have cardSum : ((A.coefficientSupport coeff).card : ℚ) ≤ ((∑ e : A.Id, coeff e : Nat) : ℚ) := by
      exact_mod_cast A.coefficientSupport_card_le coeff
    have divided := (nat_div_rat_le (A.coefficientSupport coeff).card D0).trans
      (div_le_div_of_nonneg_right cardSum (by exact_mod_cast D0.le))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hCountR.trans (add_le_add divided le_rfl)) (div_nonneg hH.le hL.le)

/-- In one old color the source and head are injective. Splitting
dyadic coefficient bands separately bounds the sum of their piece caps. -/
theorem exists_single_color_weighted_bands (coeff : A.Id → Nat) {D L H : Nat}
    (D0 : 0 < D) (L0 : 0 < L) (H0 : 0 < H) (c : Fin q)
    (color : ∀ e, 0 < coeff e → A.color e = c) (coefficientCap : ∀ e, coeff e ≤ H)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length) :
    ∃ (P : A.WeightedPartition (A.coefficientSupport coeff) D) (β : Fin P.count → ℚ),
      (∀ j, 0 < β j) ∧
      (∀ j e, e ∈ (P.piece A j).options → (coeff e : ℚ)*A.weight e ≤ β j) ∧
      (∑ j : Fin P.count, β j) ≤
        (2*((∑ e : A.Id, coeff e : Nat) : ℚ)/(D : ℚ)+2*((H.log2 : ℚ)+1)*(H : ℚ))/(L : ℚ) := by
  let S := A.coefficientSupport coeff
  let K := H.log2+1
  let group := fun e : A.Id => (⟨(coeff e).log2, by
    by_cases z : coeff e = 0
    · simp [z,K]
    · exact (Nat.log2_lt z).mpr ((coefficientCap e).trans_lt Nat.lt_log2_self)⟩ : Fin K)
  let C := fun i : Fin K => S.filter (fun e => group e = i)
  let a := fun i : Fin K => (2 : ℚ)^(i.val)
  let Q := fun i : Fin K => ∑ e ∈ C i, (coeff e : ℚ)
  have proper (e : A.Id) (em : e ∈ S) (f : A.Id) (fm : f ∈ S) (_ : group e = group f) :
      (A.source e = A.source f → e = f) ∧ (A.head e = A.head f → e = f) := by
    have same := (color e (Finset.mem_filter.mp em).2).trans (color f (Finset.mem_filter.mp fm).2).symm
    exact ⟨fun h => A.eq_of_source_color h same, fun h => A.eq_of_head_color h same⟩
  obtain ⟨P,owner,_,belongs,sumOwners⟩ := A.exists_weighted_partition_with_groups S D0 group proper
  let β := fun j : Fin P.count => 2*a (owner j)/(L : ℚ)
  have hL : (0 : ℚ) < L := by exact_mod_cast L0
  have hD : (0 : ℚ) < D := by exact_mod_cast D0
  have apos (i : Fin K) : 0 < a i := by dsimp [a]; positivity
  have less (i : Fin K) : a i ≤ H := by
    have h := (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show i.val ≤ H.log2 by have := i.isLt; dsimp [K] at this; omega)).trans (Nat.log2_self_le H0.ne')
    dsimp [a]
    exact_mod_cast h
  refine ⟨P,β,fun j => div_pos (mul_pos (by norm_num) (apos _)) hL,?_,?_⟩
  · intro j e em
    have upper := Nat.lt_log2_self (n := coeff e)
    have eq : (coeff e).log2 = (owner j).val := congrArg Fin.val (belongs j e em)
    rw [eq,pow_succ] at upper
    have cap : (coeff e : ℚ) ≤ 2*a (owner j) := by
      dsimp [a]
      rw [mul_comm]
      exact_mod_cast upper.le
    simpa only [β,mul_one_div] using mul_le_mul cap (A.option_weight_le_inverse L0 sizes e)
      (by unfold weight; positivity) (by positivity)
  · have qsum : (∑ i : Fin K, Q i) ≤ ((∑ e : A.Id, coeff e : Nat) : ℚ) := by
      change (∑ i : Fin K, ∑ e ∈ C i, (coeff e : ℚ)) ≤ _
      rw [show (∑ i : Fin K, ∑ e ∈ C i, (coeff e : ℚ)) = ∑ e ∈ S, (coeff e : ℚ) from
        Finset.sum_fiberwise S group (fun e => (coeff e : ℚ)), Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have lower (i : Fin K) : (C i).card*a i ≤ Q i := by
      rw [show ((C i).card : ℚ)*a i = ∑ _e ∈ C i, a i by simp]
      apply Finset.sum_le_sum
      intro e em
      obtain ⟨inS,idx⟩ := Finset.mem_filter.mp em
      have positive : 0 < coeff e := (Finset.mem_filter.mp inS).2
      have lo := Nat.log2_self_le positive.ne'
      have eq : (coeff e).log2 = i.val := congrArg Fin.val idx
      rw [eq] at lo
      dsimp [a]
      exact_mod_cast lo
    change (∑ j : Fin P.count, (fun i : Fin K => 2*a i/(L : ℚ)) (owner j)) ≤ _
    rw [sumOwners (fun i : Fin K => 2*a i/(L : ℚ))]
    calc
      _ ≤ ∑ i : Fin K, (2*(Q i)/(D : ℚ)+2*(H : ℚ))/(L : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        change (((C i).card/D+1 : Nat) : ℚ)*(2*a i/(L : ℚ)) ≤ _
        have cad := nat_div_rat_le (C i).card D0
        have comp : (((C i).card/D : Nat) : ℚ)*a i ≤ Q i/(D : ℚ) := by
          refine (mul_le_mul_of_nonneg_right cad (apos i).le).trans ?_
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (lower i) hD.le
        have caps := add_le_add (mul_le_mul_of_nonneg_left comp (by norm_num : (0:ℚ) ≤ 2))
          (mul_le_mul_of_nonneg_left (less i) (by norm_num : (0:ℚ) ≤ 2))
        apply (le_div_iff₀ hL).mpr
        rw [Nat.cast_succ]
        calc
          _ = 2*(((C i).card/D : Nat) : ℚ)*a i + 2*a i := by field_simp [hL.ne']
          _ ≤ _ := by simpa only [mul_div_assoc, mul_assoc] using caps
      _ = (2*(∑ i : Fin K,Q i)/(D : ℚ)+2*((H.log2 : ℚ)+1)*(H : ℚ))/(L : ℚ) := by
        simp only [div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
          Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,K,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qsum (by norm_num)) hD.le)
          le_rfl) hL.le

end

end WeakTotalColoring.OptionTable

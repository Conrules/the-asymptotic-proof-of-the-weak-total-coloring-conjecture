import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace WeakTotalColoring.AtomicWitnessBudget

noncomputable section
open scoped Classical BigOperators

universe u v
variable {X : Type u} {S : Type v} [DecidableEq X] [DecidableEq S]

def atomRead (slot : X → S) (options : Finset X) : Finset S := options.image slot

def atomWeight (weight : X → ℚ) (options : Finset X) : ℚ :=
  ∏ e ∈ options, 2 * weight e

def bucketAtoms (slot : X → S) (bucket : Finset X) (count : ℕ) : Finset (Finset X) :=
  (bucket.powersetCard count).filter (fun options => (options : Set X).InjOn slot)

omit [DecidableEq X] in
theorem mem_bucketAtoms (slot : X → S) (bucket : Finset X) (count : ℕ) (options : Finset X) :
    options ∈ bucketAtoms slot bucket count ↔
      options ⊆ bucket ∧ options.card = count ∧ (options : Set X).InjOn slot := by
  simp [bucketAtoms, Finset.mem_powersetCard, and_assoc]

variable (slot : X → S) (weight : X → ℚ) (weight_nonneg : ∀ x, 0 ≤ weight x)

include weight_nonneg in
omit [DecidableEq X] in
private theorem atomWeight_nonneg (options : Finset X) : 0 ≤ atomWeight weight options :=
  Finset.prod_nonneg (fun x _ => mul_nonneg (by norm_num) (weight_nonneg x))

include weight_nonneg in
omit [DecidableEq X] in
/-- A finite product bounds the weighted sum of subsets of fixed size,
with any positive rational multiplier. -/
theorem subset_atomWeight_le (bucket : Finset X) (k : ℕ) (t : ℚ) (positive : 0 < t) :
    (∑ s ∈ bucket.powersetCard k, atomWeight weight s) ≤
      (∏ e ∈ bucket, (1 + t * (2 * weight e))) / t^k := by
  apply (le_div_iff₀ (pow_pos positive k)).mpr
  rw [Finset.sum_mul, Finset.prod_one_add]
  calc
    _ = ∑ s ∈ bucket.powersetCard k, ∏ e ∈ s, t*(2*weight e) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2,atomWeight,mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
      · intro s _ _
        exact Finset.prod_nonneg (fun e _ => mul_nonneg positive.le (mul_nonneg (by norm_num)
          (weight_nonneg e)))

private theorem sum_subsets_containing (bucket : Finset X) (k : ℕ) (e : X) (he : e ∈ bucket) :
    (∑ s ∈ (bucket.powersetCard (k+1)).filter (fun s => e ∈ s), atomWeight weight s) =
      (2 * weight e) * (∑ s ∈ (bucket.erase e).powersetCard k, atomWeight weight s) := by
  let layer := (bucket.erase e).powersetCard k
  have fresh (s : Finset X) (hs : s ∈ layer) : e ∉ s :=
    fun h => Finset.notMem_erase e bucket ((Finset.mem_powersetCard.mp hs).1 h)
  have hLayer : (bucket.powersetCard (k+1)).filter (fun s => e ∈ s) =
      layer.image (insert e) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hs,yes⟩
      obtain ⟨hSub,hCard⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨s.erase e, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase e hSub,?_⟩,
        Finset.insert_erase yes⟩
      rw [Finset.card_erase_of_mem yes,hCard]
      omega
    · rintro ⟨r,hr,rfl⟩
      have ⟨hSub,hCard⟩ := Finset.mem_powersetCard.mp hr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset he (hSub.trans (Finset.erase_subset _ _)),?_⟩,
        Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem (fresh r hr),hCard]
  have inj : (layer : Set (Finset X)).InjOn (insert e) := by
    intro s hs u hu eq
    have hErase := congrArg (fun v : Finset X => v.erase e) eq
    simpa only [Finset.erase_insert (fresh s hs),Finset.erase_insert (fresh u hu)] using hErase
  rw [hLayer, Finset.sum_image inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact Finset.prod_insert (fresh s hs)

include weight_nonneg in
private theorem atom_budget_le_rooted_sum (bucket : Finset X) (k : ℕ) (x : S) :
    (∑ s ∈ (bucketAtoms slot bucket k).filter (fun s => x ∈ atomRead slot s), atomWeight weight s) ≤
      ∑ e ∈ bucket.filter (fun e => slot e = x),
        ∑ s ∈ (bucketAtoms slot bucket k).filter (fun s => e ∈ s), atomWeight weight s := by
  let atoms := bucketAtoms slot bucket k
  calc
    _ ≤ ∑ s ∈ atoms, ∑ e ∈ bucket, if e ∈ s ∧ slot e = x then atomWeight weight s else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro s hs
      have hNonneg (e : X) (_ : e ∈ bucket) :
          0 ≤ if e ∈ s ∧ slot e = x then atomWeight weight s else 0 := by
        split
        · exact atomWeight_nonneg weight weight_nonneg s
        · exact le_rfl
      split
      · rename_i reads
        obtain ⟨e,he,hEq⟩ := Finset.mem_image.mp reads
        have hBucket := ((mem_bucketAtoms slot bucket k s).mp hs).1 he
        have hBoth : e ∈ s ∧ slot e = x := ⟨he,hEq⟩
        simpa only [if_pos hBoth] using Finset.single_le_sum hNonneg hBucket
      · exact Finset.sum_nonneg hNonneg
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_filter]
      by_cases he : slot e = x <;> simp [he,atoms]

include weight_nonneg in
/-- Per-source budget for score atoms, with the distinguished source's
chosen option separated out. The product contains the other k choices. -/
theorem bucket_atom_budget_le (bucket : Finset X) (k : ℕ) (x : S) (t : ℚ) (positive : 0 < t) :
    (∑ s ∈ (bucketAtoms slot bucket (k+1)).filter (fun s => x ∈ atomRead slot s), atomWeight weight s) ≤
      (∑ e ∈ bucket.filter (fun e => slot e = x), 2*weight e) *
      ((∏ e ∈ bucket, (1 + t*(2*weight e))) / t^k) := by
  apply (atom_budget_le_rooted_sum slot weight weight_nonneg bucket (k+1) x).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  have hSub : (bucketAtoms slot bucket (k+1)).filter (fun s => e ∈ s) ⊆
      (bucket.powersetCard (k+1)).filter (fun s => e ∈ s) := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1,(Finset.mem_filter.mp hs).2⟩
  have hProds : (∏ f ∈ bucket.erase e, (1 + t*(2*weight f))) ≤
      ∏ f ∈ bucket, (1 + t*(2*weight f)) := by
    have h (f : X) : 1 ≤ 1+t*(2*weight f) :=
      le_add_of_nonneg_right (mul_nonneg positive.le (mul_nonneg (by norm_num) (weight_nonneg f)))
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _)
      (fun f _ => (by norm_num : (0 : ℚ) ≤ 1).trans (h f)) (fun f _ _ => h f)
  calc
    _ ≤ ∑ s ∈ (bucket.powersetCard (k+1)).filter (fun s => e ∈ s), atomWeight weight s :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun s _ _ => atomWeight_nonneg weight weight_nonneg s)
    _ = (2*weight e) * (∑ s ∈ (bucket.erase e).powersetCard k, atomWeight weight s) :=
      sum_subsets_containing weight bucket k e (Finset.mem_filter.mp he).1
    _ ≤ _ := mul_le_mul_of_nonneg_left ((subset_atomWeight_le weight weight_nonneg (bucket.erase e) k t positive).trans
      (div_le_div_of_nonneg_right hProds (pow_nonneg positive.le k)))
      (mul_nonneg (by norm_num) (weight_nonneg e))


end
end WeakTotalColoring.AtomicWitnessBudget

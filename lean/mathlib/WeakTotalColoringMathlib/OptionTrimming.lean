import WeakTotalColoringMathlib.FractionalOptions
import WeakTotalColoringMathlib.OptionLoadRecurrence

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (keep : A.Id → Bool) (quota : Fin n → Nat)

/-- Indices whose options survive the tests at a specified source. -/
def survivingIndices (x : Fin n) : List (Fin (A.row x).length) :=
  (List.finRange _).filter (fun i => keep ⟨x,i⟩)

private def trimIndices (x : Fin n) : List (Fin (A.row x).length) :=
  (A.survivingIndices keep x).take (quota x)

private theorem trimIndices_nodup (x : Fin n) : (A.trimIndices keep quota x).Nodup :=
  ((List.nodup_finRange _).filter _).take

/-- Trim each surviving list to its specified new length, with the same
options and old-edge incidences. A quota of zero removes that source. -/
def trim : OptionTable old where
  row := fun x => (A.trimIndices keep quota x).map (A.row x).get
  distinct := by
    intro x
    apply List.Nodup.map
    · intro i j same
      exact Fin.ext ((A.distinct x).getElem_inj_iff.mp same)
    · exact A.trimIndices_nodup keep quota x
  oldCell := by
    intro x c y h
    obtain ⟨i, _, eq⟩ := List.mem_map.mp h
    exact A.oldCell x c y (List.mem_iff_get.mpr ⟨i,eq⟩)

theorem trim_size (x : Fin n) (h : quota x ≤ (A.survivingIndices keep x).length) :
    ((A.trim keep quota).row x).length = quota x := by
  simp [trim, trimIndices, min_eq_left h]

private def indexInTrim (e : (A.trim keep quota).Id) :
    Fin (A.trimIndices keep quota e.1).length :=
  ⟨e.2.val, by simpa [trim] using e.2.isLt⟩

private def liftTrim (e : (A.trim keep quota).Id) : A.Id :=
  ⟨e.1, (A.trimIndices keep quota e.1).get (A.indexInTrim keep quota e)⟩

theorem liftTrim_survives (e : (A.trim keep quota).Id) : keep (A.liftTrim keep quota e) = true := by
  have h := List.mem_iff_get.mpr ⟨A.indexInTrim keep quota e, rfl⟩
  have sub : (A.trimIndices keep quota e.1).Sublist (A.survivingIndices keep e.1) :=
    List.take_sublist (quota e.1) (A.survivingIndices keep e.1)
  exact (List.mem_filter.mp (sub.subset h)).2

private theorem liftTrim_inj : Function.Injective (A.liftTrim keep quota) := by
  intro e f same
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := f
  have xy : x = y := congrArg Sigma.fst same
  subst y
  have indexEq : (A.trimIndices keep quota x).get (A.indexInTrim keep quota ⟨x,i⟩) =
      (A.trimIndices keep quota x).get (A.indexInTrim keep quota ⟨x,j⟩) :=
    Sigma.mk.inj_iff.mp same |>.2 |> eq_of_heq
  have equalVal := (A.trimIndices_nodup keep quota x).getElem_inj_iff.mp indexEq
  exact congrArg (Sigma.mk x) (Fin.ext equalVal)

def trimEmbedding : (A.trim keep quota).Id ↪ A.Id :=
  ⟨A.liftTrim keep quota, A.liftTrim_inj keep quota⟩

theorem trimEmbedding_source (e : (A.trim keep quota).Id) :
    A.source (A.trimEmbedding keep quota e) = (A.trim keep quota).source e := rfl

theorem trimEmbedding_data (e : (A.trim keep quota).Id) :
    A.data (A.trimEmbedding keep quota e) = (A.trim keep quota).data e := by
  exact (List.getElem_map (A.row e.1).get (l := A.trimIndices keep quota e.1) (i := e.2.val)
    (h := by simpa [trim] using e.2.isLt)).symm

theorem trimEmbedding_head (e : (A.trim keep quota).Id) :
    A.head (A.trimEmbedding keep quota e) = (A.trim keep quota).head e :=
  congrArg Prod.snd (A.trimEmbedding_data keep quota e)

theorem trimEmbedding_color (e : (A.trim keep quota).Id) :
    A.color (A.trimEmbedding keep quota e) = (A.trim keep quota).color e :=
  congrArg Prod.fst (A.trimEmbedding_data keep quota e)

variable {minSize : Nat} {factor : ℚ}

/-- Every retained option's new weight is bounded by its old weight
divided by the common row retention factor, including integer rounding. -/
theorem trimEmbedding_weight (minPos : 0 < minSize) (minLe : ∀ x, 0 < quota x → minSize ≤ (A.row x).length)
    (candidateEnough : ∀ x, quota x ≤ (A.survivingIndices keep x).length)
    (quotaEq : ∀ x, 0 < quota x → quota x = ⌊((A.row x).length : ℚ) * factor⌋₊)
    (positive : 0 < factor - 1 / (minSize : ℚ)) (e : (A.trim keep quota).Id) :
    (A.trim keep quota).weight e ≤ A.weight (A.trimEmbedding keep quota e) / (factor - 1 / (minSize : ℚ)) := by
  have size := A.trim_size keep quota e.1 (candidateEnough e.1)
  have xq : 0 < quota e.1 := size ▸ Nat.zero_lt_of_lt e.2.isLt
  have h := trim_weight_upper minPos (minLe e.1 xq) positive
  unfold weight
  change 1 / (((A.trim keep quota).row e.1).length : ℚ) ≤
    (1 / ((A.row e.1).length : ℚ)) / (factor - 1 / (minSize : ℚ))
  rw [size, quotaEq e.1 xq]
  exact h.2

private theorem trimmed_sum_upper (minPos : 0 < minSize) (minLe : ∀ x, 0 < quota x → minSize ≤ (A.row x).length)
    (candidateEnough : ∀ x, quota x ≤ (A.survivingIndices keep x).length)
    (quotaEq : ∀ x, 0 < quota x → quota x = ⌊((A.row x).length : ℚ) * factor⌋₊)
    (positive : 0 < factor - 1 / (minSize : ℚ))
    (newSet : Finset (A.trim keep quota).Id) (oldSet : Finset A.Id)
    (contain : newSet.map (A.trimEmbedding keep quota) ⊆ oldSet.filter (fun e => keep e = true)) :
    (∑ e ∈ newSet, (A.trim keep quota).weight e) ≤
      (∑ e ∈ oldSet.filter (fun e => keep e = true), A.weight e) / (factor - 1 / (minSize : ℚ)) := by
  let denom := factor - 1 / (minSize : ℚ)
  calc
    _ ≤ ∑ e ∈ newSet, A.weight (A.trimEmbedding keep quota e) / denom :=
      Finset.sum_le_sum (fun e _ => A.trimEmbedding_weight keep quota minPos minLe candidateEnough quotaEq positive e)
    _ = ∑ e ∈ newSet.map (A.trimEmbedding keep quota), A.weight e / denom := by rw [Finset.sum_map]
    _ ≤ ∑ e ∈ oldSet.filter (fun e => keep e = true), A.weight e / denom :=
      Finset.sum_le_sum_of_subset_of_nonneg contain (fun e _ _ => by unfold weight; positivity)
    _ = _ := by unfold denom; simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Reweighting the trimmed rows increases a surviving head load by
at most the common reciprocal row factor. -/
theorem trim_headLoad_upper (minPos : 0 < minSize) (minLe : ∀ x, 0 < quota x → minSize ≤ (A.row x).length)
    (candidateEnough : ∀ x, quota x ≤ (A.survivingIndices keep x).length)
    (quotaEq : ∀ x, 0 < quota x → quota x = ⌊((A.row x).length : ℚ) * factor⌋₊)
    (positive : 0 < factor - 1 / (minSize : ℚ)) (y : Fin n) :
    (A.trim keep quota).headLoad y ≤
      (∑ e ∈ (A.headOptions y).filter (fun e => keep e = true), A.weight e) / (factor - 1 / (minSize : ℚ)) := by
  unfold headLoad
  apply A.trimmed_sum_upper keep quota minPos minLe candidateEnough quotaEq positive
  intro e h
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp h
  exact Finset.mem_filter.mpr ⟨A.mem_headOptions.mpr
    ((A.trimEmbedding_head keep quota f).trans ((A.trim keep quota).mem_headOptions.mp hf)),
    A.liftTrim_survives keep quota f⟩

/-- The identical reweighting comparison for a color-conflict load. -/
theorem trim_conflictLoad_upper (minPos : 0 < minSize) (minLe : ∀ x, 0 < quota x → minSize ≤ (A.row x).length)
    (candidateEnough : ∀ x, quota x ≤ (A.survivingIndices keep x).length)
    (quotaEq : ∀ x, 0 < quota x → quota x = ⌊((A.row x).length : ℚ) * factor⌋₊)
    (positive : 0 < factor - 1 / (minSize : ℚ)) (J : Graph (Fin n)) (x : Fin n) (c : Fin q) :
    (A.trim keep quota).conflictLoad J x c ≤
      (∑ e ∈ (A.colorNeighbors J x c).filter (fun e => keep e = true), A.weight e) / (factor - 1 / (minSize : ℚ)) := by
  unfold conflictLoad
  apply A.trimmed_sum_upper keep quota minPos minLe candidateEnough quotaEq positive
  intro e h
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp h
  obtain ⟨adj, color⟩ := (A.trim keep quota).mem_colorNeighbors.mp hf
  exact Finset.mem_filter.mpr ⟨A.mem_colorNeighbors.mpr ⟨adj,
    (A.trimEmbedding_color keep quota f).trans color⟩, A.liftTrim_survives keep quota f⟩

end

end WeakTotalColoring.OptionTable


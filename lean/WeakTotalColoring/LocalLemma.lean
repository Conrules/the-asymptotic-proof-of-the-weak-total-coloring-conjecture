import WeakTotalColoring.FiniteProbability

namespace WeakTotalColoring
namespace FiniteProbability

universe u v

variable {Ω : Type u} {I : Type v}

/-! The conditional Lovász local lemma from the manuscript. -/

/-- Indicator of the intersection of the complements of the indexed events. -/
def avoids (bad : I → Ω → Bool) (indices : List I) (ω : Ω) : Bool :=
  indices.all (fun i => !bad i ω)

@[simp] theorem avoids_eq_true (bad : I → Ω → Bool) (indices : List I) (ω : Ω) :
    avoids bad indices ω = true ↔ ∀ i ∈ indices, bad i ω = false := by
  simp [avoids]

/-- Mass of outcomes avoiding all listed events. -/
def avoidance (P : FiniteProbability Ω) (bad : I → Ω → Bool) (indices : List I) : Rat :=
  P.mass (avoids bad indices)

/-- Mass of event `i` intersected with the complements of the listed events. -/
def occurrence (P : FiniteProbability Ω) (bad : I → Ω → Bool) (i : I)
    (indices : List I) : Rat :=
  P.mass (fun ω => bad i ω && avoids bad indices ω)

@[simp] theorem avoidance_nil (P : FiniteProbability Ω) (bad : I → Ω → Bool) :
    P.avoidance bad [] = 1 := P.mass_univ

theorem avoidance_cons_add (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    (i : I) (indices : List I) :
    P.avoidance bad (i :: indices) + P.occurrence bad i indices = P.avoidance bad indices :=
  P.mass_partition (avoids bad indices) (bad i)

private theorem avoidance_perm (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    {S T : List I} (h : S.Perm T) : P.avoidance bad S = P.avoidance bad T := by
  unfold avoidance
  apply congrArg P.mass
  funext ω
  apply Bool.eq_iff_iff.mpr
  simp only [avoids_eq_true]
  exact ⟨fun ha i hi => ha i (h.mem_iff.mpr hi), fun ha i hi => ha i (h.mem_iff.mp hi)⟩

private theorem avoidance_antitone (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    {S T : List I} (h : S ⊆ T) : P.avoidance bad T ≤ P.avoidance bad S := by
  apply P.mass_mono
  intro ω hω
  exact (avoids_eq_true bad S ω).mpr fun i hi => (avoids_eq_true bad T ω).mp hω i (h hi)

private theorem occurrence_antitone (P : FiniteProbability Ω) (bad : I → Ω → Bool) (i : I)
    {S T : List I} (h : S ⊆ T) : P.occurrence bad i T ≤ P.occurrence bad i S := by
  apply P.mass_mono
  intro ω hω
  have hω := Bool.and_eq_true_iff.mp hω
  exact Bool.and_eq_true_iff.mpr
    ⟨hω.1, (avoids_eq_true bad S ω).mpr fun j hj => (avoids_eq_true bad T ω).mp hω.2 j (h hj)⟩

/-- The product of the local-lemma weights `(1 - x i)` over the listed indices. -/
def avoidanceWeight (x : I → Rat) : List I → Rat
  | [] => 1
  | i :: S => (1 - x i) * avoidanceWeight x S

private theorem avoidanceWeight_perm (x : I → Rat) {S T : List I} (h : S.Perm T) :
    avoidanceWeight x S = avoidanceWeight x T := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [avoidanceWeight, ih]
  | swap i j S =>
    simp only [avoidanceWeight, ← Rat.mul_assoc]
    rw [Rat.mul_comm (1 - x j) (1 - x i)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem factor_pos (x : I → Rat) {i : I} (hi : x i < 1) : 0 < 1 - x i := by
  apply Rat.lt_sub_right_iff_add_lt.mpr
  simpa [Rat.zero_add] using hi

private theorem factor_le_one (x : I → Rat) {i : I} (hi : 0 ≤ x i) : 1 - x i ≤ 1 := by
  apply Rat.sub_right_le_iff_le_add.mpr
  simpa [Rat.add_zero] using (Rat.add_le_add_left (c := (1 : Rat))).mpr hi

private theorem avoidanceWeight_le_one (x : I → Rat) {S : List I}
    (hx : ∀ i ∈ S, 0 < x i ∧ x i < 1) : avoidanceWeight x S ≤ 1 := by
  induction S with
  | nil => exact Rat.le_refl
  | cons i S ih =>
    have hxi := hx i List.mem_cons_self
    have htail := ih fun j hj => hx j (List.mem_cons_of_mem _ hj)
    calc
      avoidanceWeight x (i :: S) = (1 - x i) * avoidanceWeight x S := rfl
      _ ≤ (1 - x i) * 1 := Rat.mul_le_mul_of_nonneg_left htail
        (Rat.le_of_lt (factor_pos x hxi.2))
      _ ≤ 1 := by simpa using factor_le_one x (Rat.le_of_lt hxi.1)

private theorem avoidanceWeight_antitone [DecidableEq I] (x : I → Rat) {S T : List I}
    (hS : S.Nodup) (hsub : S ⊆ T) (hx : ∀ i ∈ T, 0 < x i ∧ x i < 1) :
    avoidanceWeight x T ≤ avoidanceWeight x S := by
  induction S generalizing T with
  | nil => exact avoidanceWeight_le_one x hx
  | cons i S ih =>
    have hi : i ∈ T := hsub List.mem_cons_self
    have hnd := List.nodup_cons.mp hS
    have htail : S ⊆ T.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hnd.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub (List.mem_cons_of_mem _ hj))
    rw [avoidanceWeight_perm x (List.perm_cons_erase hi)]
    exact Rat.mul_le_mul_of_nonneg_left (ih hnd.2 htail fun j hj => hx j (List.erase_subset hj))
      (Rat.le_of_lt (factor_pos x (hx i hi).2))

private theorem avoidance_cons_bound (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    (x : I → Rat) (S : List I) (i : I)
    (h : P.occurrence bad i S ≤ x i * P.avoidance bad S) :
    (1 - x i) * P.avoidance bad S ≤ P.avoidance bad (i :: S) := by
  apply (Rat.add_le_add_right (c := P.occurrence bad i S)).mp
  calc
    (1 - x i) * P.avoidance bad S + P.occurrence bad i S ≤
        (1 - x i) * P.avoidance bad S + x i * P.avoidance bad S := Rat.add_le_add_left.mpr h
    _ = P.avoidance bad S := by rw [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul]
    _ = P.avoidance bad (i :: S) + P.occurrence bad i S := (P.avoidance_cons_add bad i S).symm

/-- The paper's conditional hypothesis with the positive denominator cleared. -/
def LocalLemmaHypothesis (P : FiniteProbability Ω) (bad : I → Ω → Bool) (indices : List I)
    (adj : I → I → Bool) (x : I → Rat) : Prop :=
  ∀ i ∈ indices, ∀ S : List I, S.Nodup → S ⊆ indices → i ∉ S →
    (∀ j ∈ S, adj i j = false) → 0 < P.avoidance bad S →
    P.occurrence bad i S ≤ x i * avoidanceWeight x (indices.filter (adj i)) * P.avoidance bad S

private theorem div_le_iff_of_pos {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  rw [← Rat.not_lt, Rat.lt_div_iff hb, Rat.not_lt]

theorem localLemmaHypothesis_iff_conditional (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    (indices : List I) (adj : I → I → Bool) (x : I → Rat) :
    P.LocalLemmaHypothesis bad indices adj x ↔
      ∀ i ∈ indices, ∀ S : List I, S.Nodup → S ⊆ indices → i ∉ S →
        (∀ j ∈ S, adj i j = false) → 0 < P.avoidance bad S →
        P.occurrence bad i S / P.avoidance bad S ≤ x i * avoidanceWeight x (indices.filter (adj i)) := by
  constructor <;> intro h i hi S hnd hsub hin hnon hpos
  · exact (div_le_iff_of_pos hpos).mpr (h i hi S hnd hsub hin hnon hpos)
  · exact (div_le_iff_of_pos hpos).mp (h i hi S hnd hsub hin hnon hpos)

private theorem extend_avoidance (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    (indices : List I) (x : I → Rat) (T N : List I)
    (hx : ∀ i ∈ indices, 0 < x i ∧ x i < 1)
    (hnd : (T ++ N).Nodup) (hsub : T ++ N ⊆ indices)
    (lower : ∀ S : List I, S.length < (T ++ N).length → S.Nodup → S ⊆ indices →
      ∀ i ∈ indices, i ∉ S → (1 - x i) * P.avoidance bad S ≤ P.avoidance bad (i :: S)) :
    avoidanceWeight x T * P.avoidance bad N ≤ P.avoidance bad (T ++ N) := by
  induction T with
  | nil => simp [avoidanceWeight]
  | cons i T ih =>
    have hnd := List.nodup_cons.mp hnd
    have hi : i ∈ indices := hsub List.mem_cons_self
    have hsubTail : T ++ N ⊆ indices := fun _ hj => hsub (List.mem_cons_of_mem _ hj)
    have hlen : (T ++ N).length < ((i :: T) ++ N).length := Nat.lt_succ_self _
    have step := lower (T ++ N) hlen hnd.2 hsubTail i hi hnd.1
    have htail := ih hnd.2 hsubTail (fun S hs => lower S (Nat.lt_trans hs hlen))
    calc
      avoidanceWeight x (i :: T) * P.avoidance bad N =
          (1 - x i) * (avoidanceWeight x T * P.avoidance bad N) := Rat.mul_assoc ..
      _ ≤ (1 - x i) * P.avoidance bad (T ++ N) := Rat.mul_le_mul_of_nonneg_left htail
        (Rat.le_of_lt (factor_pos x (hx i hi).2))
      _ ≤ P.avoidance bad ((i :: T) ++ N) := step

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr hab (Rat.le_trans hbc hca)

private theorem localLemma_induction [DecidableEq I] (P : FiniteProbability Ω)
    (bad : I → Ω → Bool) (indices : List I) (adj : I → I → Bool) (x : I → Rat)
    (hx : ∀ i ∈ indices, 0 < x i ∧ x i < 1) (hlocal : P.LocalLemmaHypothesis bad indices adj x)
    (k : Nat) :
    (∀ S : List I, S.length = k → S.Nodup → S ⊆ indices → 0 < P.avoidance bad S) ∧
    (∀ S : List I, S.length = k → S.Nodup → S ⊆ indices → ∀ i ∈ indices, i ∉ S →
      (1 - x i) * P.avoidance bad S ≤ P.avoidance bad (i :: S)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have positive : ∀ S : List I, S.length = k → S.Nodup → S ⊆ indices →
        0 < P.avoidance bad S := by
      intro S hlen hnd hsub
      cases S with
      | nil => simpa using (show (0 : Rat) < 1 by decide)
      | cons j S =>
        have hnd := List.nodup_cons.mp hnd
        have hj : j ∈ indices := hsub List.mem_cons_self
        have hsubTail : S ⊆ indices := fun _ h => hsub (List.mem_cons_of_mem _ h)
        have earlier := ih S.length (by simp at hlen; omega)
        exact rat_lt_of_lt_of_le
          (Rat.mul_pos (factor_pos x (hx j hj).2) (earlier.1 S rfl hnd.2 hsubTail))
          (earlier.2 S rfl hnd.2 hsubTail j hj hnd.1)
    refine ⟨positive, ?_⟩
    intro S hlen hnd hsub i hi hiS
    let T := S.filter (adj i)
    let N := S.filter (fun j => !adj i j)
    have hperm : (T ++ N).Perm S := List.filter_append_perm (adj i) S
    have hNsub : N ⊆ S := List.filter_sublist.subset
    have hNpos : 0 < P.avoidance bad N :=
      rat_lt_of_lt_of_le (positive S hlen hnd hsub) (P.avoidance_antitone bad hNsub)
    have hw : avoidanceWeight x (indices.filter (adj i)) ≤ avoidanceWeight x T := by
      apply avoidanceWeight_antitone x (List.filter_sublist.nodup hnd)
      · intro j hj
        rcases List.mem_filter.mp hj with ⟨hj, hadd⟩
        exact List.mem_filter.mpr ⟨hsub hj, hadd⟩
      · intro j hj
        exact hx j (List.mem_filter.mp hj).1
    have extend : avoidanceWeight x T * P.avoidance bad N ≤ P.avoidance bad S := by
      rw [← P.avoidance_perm bad hperm]
      apply extend_avoidance P bad indices x T N hx (hperm.symm.nodup hnd)
        (fun _ hj => hsub (hperm.mem_iff.mp hj))
      intro U hU hUnd hUsub j hj hjU
      have hk : U.length < k := by rw [← hlen, ← hperm.length_eq]; exact hU
      exact (ih U.length hk).2 U rfl hUnd hUsub j hj hjU
    have nonneighbors : ∀ j ∈ N, adj i j = false := by
      intro j hj
      simpa using (List.mem_filter.mp hj).2
    apply P.avoidance_cons_bound bad x S i
    have hxi := Rat.le_of_lt (hx i hi).1
    calc
      P.occurrence bad i S ≤ P.occurrence bad i N := P.occurrence_antitone bad i hNsub
      _ ≤ x i * avoidanceWeight x (indices.filter (adj i)) * P.avoidance bad N :=
        hlocal i hi N (List.filter_sublist.nodup hnd) (fun _ hj => hsub (hNsub hj))
          (fun hj => hiS (hNsub hj)) nonneighbors hNpos
      _ ≤ x i * avoidanceWeight x T * P.avoidance bad N :=
        Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hw hxi) (Rat.le_of_lt hNpos)
      _ ≤ x i * P.avoidance bad S := by
        rw [Rat.mul_assoc]
        exact Rat.mul_le_mul_of_nonneg_left extend hxi

/-- Lemma 3.3 for finite rational probability distributions, with its conditional hypothesis. -/
theorem lovasz_local_lemma [DecidableEq I] (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    (indices : List I) (adj : I → I → Bool) (x : I → Rat)
    (hnd : indices.Nodup) (hx : ∀ i ∈ indices, 0 < x i ∧ x i < 1)
    (hlocal : P.LocalLemmaHypothesis bad indices adj x) : 0 < P.avoidance bad indices :=
  (localLemma_induction P bad indices adj x hx hlocal indices.length).1 indices rfl hnd
    (fun _ h => h)

/-- Quantitative form of the local lemma, bounding the avoidance probability from below. -/
theorem avoidanceWeight_le_avoidance [DecidableEq I] (P : FiniteProbability Ω)
    (bad : I → Ω → Bool) (indices : List I) (adj : I → I → Bool) (x : I → Rat)
    (hnd : indices.Nodup) (hx : ∀ i ∈ indices, 0 < x i ∧ x i < 1)
    (hlocal : P.LocalLemmaHypothesis bad indices adj x) :
    avoidanceWeight x indices ≤ P.avoidance bad indices := by
  have h := extend_avoidance P bad indices x indices [] hx (by simpa using hnd)
    (by simp) (by
      intro S _ hS hsub i hi hin
      exact (localLemma_induction P bad indices adj x hx hlocal S.length).2 S rfl hS hsub i hi hin)
  simpa using h

/-- The independence case of Lemma 3.3, expressed by the requisite event factorizations. -/
theorem lovasz_local_lemma_of_independent [DecidableEq I] (P : FiniteProbability Ω)
    (bad : I → Ω → Bool) (indices : List I) (adj : I → I → Bool) (x : I → Rat)
    (hnd : indices.Nodup) (hx : ∀ i ∈ indices, 0 < x i ∧ x i < 1)
    (hind : ∀ i ∈ indices, ∀ S : List I, S.Nodup → S ⊆ indices → i ∉ S →
      (∀ j ∈ S, adj i j = false) → P.occurrence bad i S = P.mass (bad i) * P.avoidance bad S)
    (hbound : ∀ i ∈ indices, P.mass (bad i) ≤ x i * avoidanceWeight x (indices.filter (adj i))) :
    0 < P.avoidance bad indices := by
  apply P.lovasz_local_lemma bad indices adj x hnd hx
  intro i hi S hS hsub hin hnon hpos
  rw [hind i hi S hS hsub hin hnon]
  exact Rat.mul_le_mul_of_nonneg_right (hbound i hi) (Rat.le_of_lt hpos)

private theorem avoidanceWeight_constant_lower (x : Rat) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (S : List I) :
    1 - (S.length : Rat) * x ≤ avoidanceWeight (fun _ => x) S := by
  induction S with
  | nil =>
    change (1 : Rat) - (0 : Nat) * x ≤ 1
    grind
  | cons i S ih =>
    have hr := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := S.length)) h₀) h₀
    calc
      1 - ((i :: S).length : Rat) * x ≤ (1 - x) * (1 - (S.length : Rat) * x) := by
        simp only [List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
        grind
      _ ≤ avoidanceWeight (fun _ => x) (i :: S) :=
        Rat.mul_le_mul_of_nonneg_left ih ((Rat.le_iff_sub_nonneg _ _).mp h₁)

private theorem symmetric_weight (p : Rat) (d : Nat) (hsmall : 4 * p * ((d : Rat) + 1) ≤ 1) :
    ∃ x : Rat, 0 < x ∧ x < 1 ∧ ∀ S : List I, S.length ≤ d →
      p ≤ x * avoidanceWeight (fun _ => x) S := by
  let D : Rat := (d : Rat) + 1
  let x : Rat := 1 / (2 * D)
  have hd : 0 ≤ (d : Rat) := Rat.natCast_nonneg
  have hD : 0 < D := by dsimp [D]; grind
  have h2D : 0 < 2 * D := Rat.mul_pos (by decide) hD
  have hx : x * (2 * D) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt h2D)
  have hxPos : 0 < x := (Rat.lt_div_iff h2D).mpr (by simpa using (show (0 : Rat) < 1 by decide))
  have hxLt : x < 1 := (Rat.div_lt_iff h2D).mpr (by dsimp [D]; grind)
  refine ⟨x, hxPos, hxLt, ?_⟩
  intro S hS
  have hmult : 2 * p ≤ x := by
    apply Rat.le_of_mul_le_mul_left _ h2D
    calc
      (2 * D) * (2 * p) = 4 * p * D := by grind
      _ ≤ 1 := hsmall
      _ = (2 * D) * x := by rw [Rat.mul_comm, hx]
  have hcast : (S.length : Rat) ≤ D := by
    have h := Rat.natCast_le_natCast.mpr hS
    dsimp [D]
    grind
  have hhead := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt hxPos)
  have hhalf : (1 : Rat) / 2 ≤ avoidanceWeight (fun _ => x) S := by
    apply Rat.le_trans _ (avoidanceWeight_constant_lower x (Rat.le_of_lt hxPos) (Rat.le_of_lt hxLt) S)
    grind
  calc
    p ≤ x * ((1 : Rat) / 2) := by grind
    _ ≤ x * avoidanceWeight (fun _ => x) S := Rat.mul_le_mul_of_nonneg_left hhalf (Rat.le_of_lt hxPos)

/-- A rational symmetric local-lemma criterion: `4 * p * (d + 1) ≤ 1` suffices. -/
theorem lovasz_local_lemma_symmetric_of_independent [DecidableEq I] (P : FiniteProbability Ω)
    (bad : I → Ω → Bool) (indices : List I) (adj : I → I → Bool) (p : Rat) (d : Nat)
    (hnd : indices.Nodup) (hsmall : 4 * p * ((d : Rat) + 1) ≤ 1)
    (hdegree : ∀ i ∈ indices, (indices.filter (adj i)).length ≤ d)
    (hind : ∀ i ∈ indices, ∀ S : List I, S.Nodup → S ⊆ indices → i ∉ S →
      (∀ j ∈ S, adj i j = false) → P.occurrence bad i S = P.mass (bad i) * P.avoidance bad S)
    (hbound : ∀ i ∈ indices, P.mass (bad i) ≤ p) : 0 < P.avoidance bad indices := by
  obtain ⟨x, hxPos, hxLt, hweight⟩ := symmetric_weight (I := I) p d hsmall
  apply P.lovasz_local_lemma_of_independent bad indices adj (fun _ => x) hnd
    (fun _ _ => ⟨hxPos, hxLt⟩) hind
  exact fun i hi => Rat.le_trans (hbound i hi) (hweight _ (hdegree i hi))

/-- A supporting outcome simultaneously avoiding every bad event. -/
theorem exists_avoiding [DecidableEq I] (P : FiniteProbability Ω) (bad : I → Ω → Bool)
    (indices : List I) (adj : I → I → Bool) (x : I → Rat)
    (hnd : indices.Nodup) (hx : ∀ i ∈ indices, 0 < x i ∧ x i < 1)
    (hlocal : P.LocalLemmaHypothesis bad indices adj x) : ∃ ω, ∀ i ∈ indices, bad i ω = false := by
  obtain ⟨row, _, hrow⟩ := P.exists_of_mass_pos (avoids bad indices)
    (P.lovasz_local_lemma bad indices adj x hnd hx hlocal)
  exact ⟨row.1, (avoids_eq_true bad indices row.1).mp hrow⟩

end FiniteProbability
end WeakTotalColoring

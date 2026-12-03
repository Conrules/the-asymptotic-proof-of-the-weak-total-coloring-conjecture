import WeakTotalColoringMathlib.VirtualProposalMarginals

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)

theorem retainedAt_iff_no_blockDraw (ω : (x : Fin n) → RawDraw G bits M x) (x : Fin n) :
    retainedAt old bits ω x ↔ ∀ y, ¬ blocksDraw old bits x y (ω x) (ω y) := by
  constructor
  · intro h y blocker
    by_cases same : x = y
    · subst y
      have falseTime : ¬ earlierDraw bits (ω x) (ω x) := by simp [earlierDraw]
      exact falseTime blocker.2
    · apply h y _ blocker.2
      rcases blocker.1 with ⟨near,color⟩ | head
      · exact .inl ⟨near,color.symm⟩
      · exact .inr ⟨same,head.symm⟩
  · intro noBlock y conflict earlier
    apply noBlock y
    refine ⟨?_,earlier⟩
    rcases conflict with ⟨adj,color⟩ | ⟨_,head⟩
    · exact .inl ⟨adj,color.symm⟩
    · exact .inr head.symm

theorem no_blockDraw_of_distinct_color_head {x y : Fin n} (a : RawDraw G bits M x) (b : RawDraw G bits M y)
    (distinctColor : drawnColor old bits x a ≠ drawnColor old bits y b)
    (distinctHead : drawnHead bits x a ≠ drawnHead bits y b) :
    ¬ blocksDraw old bits x y a b := by
  intro clash
  exact clash.1.elim (fun same => distinctColor same.2.symm) (fun same => distinctHead same.symm)

variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

def pairSurvivalKernel {x y : Fin n} (a : RawDraw G bits M x) (b : RawDraw G bits M y) : ℝ :=
  ∏ w ∈ (Finset.univ.erase x).erase y,
    (1-(rowTrials bits nonempty timePositive w).toReal.mass
      (fun draw => blocksDraw old bits x w a draw ∨ blocksDraw old bits y w b draw))

/-- Condition on the two nominated draws. If they do not block one
another, joint retention is the product of the no-blocker probabilities
over the remaining sites. -/
theorem nominated_retention_pair_mass {x y : Fin n} (distinct : x ≠ y)
    (a : RawDraw G bits M x) (b : RawDraw G bits M y)
    (noAB : ¬ blocksDraw old bits x y a b) (noBA : ¬ blocksDraw old bits y x b a) :
    (proposalLaw bits nonempty timePositive).mass
      (fun ω => ω x = a ∧ ω y = b ∧ retainedAt old bits ω x ∧ retainedAt old bits ω y) =
      (rowTrials bits nonempty timePositive x).toReal.mass (fun z => z = a) *
        (rowTrials bits nonempty timePositive y).toReal.mass (fun z => z = b) *
          pairSurvivalKernel old bits nonempty timePositive a b := by
  let required (w : Fin n) (draw : RawDraw G bits M w) : Prop :=
    if isX : w = x then isX ▸ draw = a
    else if isY : w = y then isY ▸ draw = b
    else ¬ (blocksDraw old bits x w a draw ∨ blocksDraw old bits y w b draw)
  have layout : (fun ω : (w : Fin n) → RawDraw G bits M w =>
      ω x = a ∧ ω y = b ∧ retainedAt old bits ω x ∧ retainedAt old bits ω y) =
      fun ω => ∀ w, required w (ω w) := by
    funext ω
    apply propext
    constructor
    · rintro ⟨hx,hy,liveX,liveY⟩ w
      by_cases isX : w = x
      · subst w
        simpa [required] using hx
      by_cases isY : w = y
      · subst w
        simpa [required,distinct.symm] using hy
      simp only [required,dif_neg isX,dif_neg isY]
      intro blocks
      rcases blocks with blockA | blockB
      · exact (retainedAt_iff_no_blockDraw old bits ω x).mp liveX w (hx.symm ▸ blockA)
      · exact (retainedAt_iff_no_blockDraw old bits ω y).mp liveY w (hy.symm ▸ blockB)
    · intro req
      have hx : ω x = a := by simpa [required] using req x
      have hy : ω y = b := by simpa [required,distinct.symm] using req y
      refine ⟨hx,hy,(retainedAt_iff_no_blockDraw old bits ω x).mpr ?_,(retainedAt_iff_no_blockDraw old bits ω y).mpr ?_⟩
      · intro w
        by_cases isX : w = x
        · subst w
          exact fun impossible => (show ¬ earlierDraw bits (ω x) (ω x) from by simp [earlierDraw]) impossible.2
        by_cases isY : w = y
        · subst w; simpa only [hx,hy] using noAB
        intro hit
        exact (by simpa only [required,dif_neg isX,dif_neg isY] using req w :
          ¬ (blocksDraw old bits x w a (ω w) ∨ blocksDraw old bits y w b (ω w))) (.inl (hx ▸ hit))
      · intro w
        by_cases isY : w = y
        · subst w
          exact fun impossible => (show ¬ earlierDraw bits (ω y) (ω y) from by simp [earlierDraw]) impossible.2
        by_cases isX : w = x
        · subst w; simpa only [hx,hy] using noBA
        intro hit
        exact (by simpa only [required,dif_neg isX,dif_neg isY] using req w :
          ¬ (blocksDraw old bits x w a (ω w) ∨ blocksDraw old bits y w b (ω w))) (.inr (hy ▸ hit))
  rw [layout,proposalLaw,mass_all_coordinates]
  let piece (w : Fin n) := (rowTrials bits nonempty timePositive w).toReal.mass (required w)
  change (∏ w, piece w) = _
  rw [← Finset.mul_prod_erase Finset.univ piece (Finset.mem_univ x),
    ← Finset.mul_prod_erase (Finset.univ.erase x) piece (Finset.mem_erase.mpr ⟨distinct.symm,Finset.mem_univ y⟩),
    ← mul_assoc]
  have first : piece x = (rowTrials bits nonempty timePositive x).toReal.mass (fun draw => draw = a) := by
    unfold piece
    congr 1
    funext draw
    simp [required]
  have second : piece y = (rowTrials bits nonempty timePositive y).toReal.mass (fun draw => draw = b) := by
    unfold piece
    congr 1
    funext draw
    simp [required,distinct.symm]
  rw [first,second,pairSurvivalKernel]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  have wNotY := (Finset.mem_erase.mp hw).1
  have wNotX := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  simpa only [piece,required,dif_neg wNotX,dif_neg wNotY] using
    (real_mass_compl (rowTrials bits nonempty timePositive w)
      (fun draw => blocksDraw old bits x w a draw ∨ blocksDraw old bits y w b draw))

end
end WeakTotalColoring.VirtualColoring

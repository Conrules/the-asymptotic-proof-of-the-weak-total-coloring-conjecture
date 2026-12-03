import WeakTotalColoringMathlib.SparseStartupHandoff
import WeakTotalColoringMathlib.SparseStartupFootprintScopes

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability PointChoices OptionTable VirtualColoring NarrowCells

universe u
variable {B : Type u} [DecidableEq B] [Fintype B] {n D M P : ℕ} {G : Graph (Fin n)}
    (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D) (missing : Fin n → Fin (D+1))
    (bits : Fin n → Bool) (absent : ∀ x, old.IsMissing x (missing x)) (owner : Fin n → Option B)
    (quota : Fin n → ℕ) (slack : Rat) (L : Layout B (Fin n) (Fin (D+1)))

def footprintScores (D : ℕ) : Finset (SparseScore (D+1)) :=
  insert .incomingHead (insert .missingColor (Finset.univ.image .lightColor))

theorem mem_footprintScores (score : SparseScore (D+1)) : score ∈ footprintScores D := by
  cases score <;> simp [footprintScores]

theorem footprintScores_card (D : ℕ) : (footprintScores D).card = D+3 := by
  have inj : Function.Injective (SparseScore.lightColor : Fin (D+1) → SparseScore (D+1)) :=
    fun _ _ e => SparseScore.lightColor.inj e
  simp [footprintScores,Finset.card_insert_of_notMem,Finset.card_image_of_injective _ inj]

/-- Simultaneously obtain the prescribed sparse lists, the narrow-cell
scores, and all three initial sparse footprint bounds. -/
theorem exists_startup_with_footprints
    (trials : (x : Fin n) → FiniteProbability (StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x))
    (ownerSparse : ∀ x ∈ R.sparse, owner x = none)
    (margin : Fin n → ℕ) (width : B → ℕ) (d K Kmiss Amax Cmax U Jdegree : ℕ) (mass : Rat)
    (geo : L.NarrowGeometry old R.sparse missing width d K Kmiss Amax Cmax)
    (augDegree : ∀ x, (R.augmented G).degree x ≤ Jdegree)
    (blockSize : ∀ b, (L.block b).card ≤ U)
    (quotaPos : ∀ x ∈ R.sparse, 0 < quota x)
    (scoreMargin : ∀ x ∈ R.sparse,
      16*Real.exp 1*(2/(d:ℝ))*(Cmax:ℝ)*((∑ b, L.degreeInto (G := G) b x : ℕ):ℝ) +
        8*((Layout.scoreWitnessSize (Amax*(4*D)):ℝ)+1) ≤ (margin x : ℝ))
    (light : B → Fin n → Prop) (threshold : B → SparseScore (D+1) → ℝ)
    (rawLossTail : ∀ b, 0 < L.need b → ∀ kind,
      (independentTrials trials).mass (fun ω => rawLossBad old bits L R.sparse missing kind b (fun x => (ω x).1)) ≤ mass)
    (initialTail : ∀ t : InitialTest n D,
      (independentTrials trials).mass (initialBad old R missing bits absent owner quota margin slack t) ≤ mass)
    (footprintTail : ∀ b score, (independentTrials trials).mass
      (fun ω => footprintBad old bits R.sparse (L.block b) (light b) missing score (threshold b score) (fun x => (ω x).1)) ≤ mass)
    (small : 4*mass*((max (U*D) ((Jdegree+1)^5)*
      (3*D+((Jdegree+1)^5)*(D+3)+D*(D+3)) : ℕ) + 1 : Rat) ≤ 1) :
    ∃ startup : PreparedStartup old R missing bits absent owner quota slack L (M := M) (P := P) d K Kmiss Amax Cmax,
      ∀ b score,
        (sparseSelectionScore (startupSelection old R missing bits startup.ω absent) (L.block b) (light b) missing score : ℝ) <
          threshold b score := by
  let first : Finset (InitialTest n D) := Finset.univ
  let second : Finset (B × SparseScore (D+1)) := Finset.univ ×ˢ footprintScores D
  let tests := first.disjSum second
  let scopes : InitialTest n D ⊕ (B × SparseScore (D+1)) → Finset (Fin n) :=
    Sum.elim (initialScope (G := G) R) (fun i => rawLossScope (G := G) L R.sparse i.1)
  let bad : InitialTest n D ⊕ (B × SparseScore (D+1)) → OptionSample G bits D M P → Bool :=
    Sum.elim (initialBad old R missing bits absent owner quota margin slack)
      (fun i ω => footprintBad old bits R.sparse (L.block i.1) (light i.1) missing i.2
        (threshold i.1 i.2) (fun x => (ω x).1))
  let rows := max (U*D) ((Jdegree+1)^5)
  let cols := ((Jdegree+1)^5)*(D+3)+D*(D+3)
  have rowsBound : ∀ t ∈ tests, (scopes t).card ≤ rows := by
    rintro (t | t) _
    · exact (initialScope_card_le R Jdegree augDegree t).trans (le_max_right ..)
    · exact (rawLossScope_card_le L R.sparse t.1 geo.degree).trans
        ((Nat.mul_le_mul_right D (blockSize t.1)).trans (le_max_left ..))
  have colsBound (x : Fin n) : (tests.filter (fun t => x ∈ scopes t)).card ≤ cols := by
    let readInitial := first.filter (fun t => x ∈ initialScope (G := G) R t)
    let readBlocks := (Finset.univ : Finset B).filter (fun b => x ∈ rawLossScope (G := G) L R.sparse b)
    have eq : tests.filter (fun t => x ∈ scopes t) = readInitial.disjSum (readBlocks ×ˢ footprintScores D) := by
      ext t
      cases t with
      | inl t => simp [tests,scopes,readInitial,Finset.mem_filter]
      | inr t =>
        simp only [tests,scopes,readBlocks,second,Finset.mem_filter,Finset.inr_mem_disjSum,Finset.mem_product,
          Sum.elim_inr,Finset.mem_univ,true_and]
        exact and_comm
    rw [eq,Finset.card_disjSum,Finset.card_product,footprintScores_card]
    exact Nat.add_le_add (initialScope_sites_le R Jdegree augDegree x)
      (Nat.mul_le_mul_right _ (rawLossScope_sites_le L R.sparse Finset.univ x (geo.degree x)))
  have localRead : ∀ t ∈ tests, FiniteProbability.DependsOn (bad t) (fun x => x ∈ scopes t) := by
    rintro (t | t) _
    · exact initialBad_dependsOn old R missing bits absent owner quota margin slack t
    · intro ω η agree
      exact footprintBad_dependsOn old bits R.sparse L light missing t.1 t.2 (threshold t.1 t.2) _ _
        (fun x hx => congrArg Prod.fst (agree x hx))
  have probabilities : ∀ t ∈ tests, (independentTrials trials).mass (bad t) ≤ mass := by
    rintro (t | t) _
    · exact initialTail t
    · exact footprintTail t.1 t.2
  have small' : 4*mass*(((max (U*D) rows)*(3*D+cols) : ℕ) + 1 : Rat) ≤ 1 := by
    rw [max_eq_right (le_max_left ..)]
    simpa only [rows,cols,Nat.add_assoc] using small
  obtain ⟨ω,hAux,cells,hScores⟩ := L.exists_joint_narrow_result old R.sparse missing bits trials (fun _ r => r.1)
    tests scopes bad U rows cols mass (fun b _ => blockSize b) rowsBound colsBound localRead rawLossTail probabilities small'
    (fun ω => startupSelection old R missing bits ω absent) (fun ω _ => startupSelection_origins old R missing bits ω absent)
    width d K Kmiss Amax Cmax geo
  have initialGood (t : InitialTest n D) : initialBad old R missing bits absent owner quota margin slack t ω = false :=
    hAux (.inl t) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ t))
  refine ⟨preparedStartup_of_avoids old R missing bits absent owner quota slack L ownerSparse margin d K Kmiss Amax Cmax
    quotaPos geo.sparse_outside scoreMargin ω cells hScores initialGood, ?_⟩
  intro b score
  exact sparseSelectionScore_lt_of_avoids_footprint old bits R.sparse L light missing b score (threshold b score)
    (startupSelection old R missing bits ω absent) (fun x => (ω x).1) (startupSelection_origins old R missing bits ω absent)
    (hAux (.inr (b,score)) (Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_footprintScores score⟩)))

end
end WeakTotalColoring.SparseStartup

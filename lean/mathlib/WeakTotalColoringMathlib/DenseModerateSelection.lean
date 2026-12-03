import WeakTotalColoringMathlib.DenseModerateScores

namespace WeakTotalColoring.DenseAssignments.ModerateLayout

open PointChoices EntropyReplay GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a}
variable [DecidableEq V] [DecidableEq C] [DecidableEq U]
variable [Fintype U] [Fintype V] [Fintype C] [Fintype B]
variable {G : Graph V} {old : EdgeColoring G C}
variable (m : ModerateLayout U B V C) (earlier : Selection old)
variable (missing : V → C) (light : B → V → Prop)

omit [Fintype V] [Fintype C] [Fintype B] in
private theorem enough_candidates {Q L : Nat} {s : U → Option V} (valid : (m.plan old).Valid earlier s)
    (lightRows : ∀ u x, x ∈ m.rows (m.owner u) → ∀ b, x ∉ m.blocks b → light b x)
    (scores : ∀ t, optionScore (columnWeight G m.blocks missing light m.columns) s t ≤ L)
    (u : U)
    (support : Q+2*((m.fixed (m.owner u)).card+2*(m.blockColumns (m.owner u)).card)+
      (m.occupied (m.owner u)).card+m.exteriorScore earlier (m.owner u) (m.color u)+L ≤
      (rawColumn old (m.blocks (m.owner u)) (m.rows (m.owner u)) (m.color u)).card) :
    Q ≤ (m.candidates earlier s u).card := by
  have size := m.candidates_card earlier s u valid
  have rowCap : (m.blockedRows (old := old) s u).card ≤
      (m.fixed (m.owner u)).card+2*(m.blockColumns (m.owner u)).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (m.usedEndpoints_card s (m.owner u)) _)
  have headCap : (m.blockedHeads (old := old) s u).card ≤
      (m.fixed (m.owner u)).card+2*(m.blockColumns (m.owner u)).card+(m.occupied (m.owner u)).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right rowCap _)
  have exterior := m.merge_exteriorScore_le earlier valid (m.owner u) (m.color u)
  rw [m.chosen_exteriorScore_eq earlier valid missing light lightRows] at exterior
  have budget : m.exteriorScore ((m.plan old).merge earlier valid) (m.owner u) (m.color u) ≤
      m.exteriorScore earlier (m.owner u) (m.color u)+L :=
    exterior.trans (Nat.add_le_add_left (scores _) _)
  change _ ≤ (m.candidates earlier s u).card + (m.blockedRows (old := old) s u).card +
    (m.blockedHeads (old := old) s u).card +
    m.exteriorScore ((m.plan old).merge earlier valid) (m.owner u) (m.color u) at size
  omega

/-- The moderate-column stage assigns one actual old edge of each
unused moderate column. It checks the maintained footprint scores
before each state-dependent choice. -/
theorem exists_moderate_assignment [Nonempty U] {Q W L M R J A : Nat}
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < Q)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (recordSlots : A ≤ 2^(J+1))
    (rowFresh : ∀ b x, x ∈ m.rows b → ¬earlier.Domain x)
    (colorFresh : ∀ v x, x ∈ m.blocks (m.owner v) → earlier.colors.color x ≠ some (m.color v))
    (headBan : ∀ b z, z ∈ m.blocks b → ∀ y, earlier.HasArc y z → z ∈ m.occupied b)
    (lightRows : ∀ u x, x ∈ m.rows (m.owner u) → ∀ b, x ∉ m.blocks b → light b x)
    (support : ∀ u, Q+2*((m.fixed (m.owner u)).card+2*(m.blockColumns (m.owner u)).card)+
      (m.occupied (m.owner u)).card+m.exteriorScore earlier (m.owner u) (m.color u)+L ≤
      (rawColumn old (m.blocks (m.owner u)) (m.rows (m.owner u)) (m.color u)).card)
    (lightCap : ∀ b x, light b x → exteriorWeight G (m.blocks b) x ≤ W)
    (missingCap : ∀ b x c, (insideMissingRow G missing (m.blocks b) x c).card ≤ W)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (m.blocks b) x) ≤ M)
    (localSlots : ∀ u, (∑ key : UnitTest B C × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (optionMarks (columnWeight G m.blocks missing light m.columns))
        (columnWeight G m.blocks missing light m.columns)) u key).card) ≤ A) :
    ∃ s : U → Option V, (∀ u, ∃ x, s u=some x) ∧
      (m.plan old).Valid earlier s ∧ ∀ t, optionScore (columnWeight G m.blocks missing light m.columns) s t ≤ L := by
  let plan := m.plan old
  let weight := columnWeight G m.blocks missing light m.columns
  let first : U := Classical.choice inferInstance
  let empty : U → Option V := fun _ => none
  have initial : plan.Valid earlier empty := plan.valid_empty earlier
  have enough0 : Q ≤ (m.candidates earlier empty first).card :=
    m.enough_candidates earlier missing light initial lightRows (by simp [optionScore,empty]) first (support first)
  obtain ⟨fallback,_⟩ := exists_paletteEmbedding _ enough0
  exact exists_weighted_palette_assignment weight W0 R0 budget margin supply low recordSlots
    (nextUnassigned U) (nextUnassigned_fresh U) fallback
    (plan.Valid earlier) initial (fun valid keeps => plan.valid_restrict earlier valid keeps) (m.candidates earlier)
    (fun _ valid scores u _ => m.enough_candidates earlier missing light valid lightRows scores u (support u))
    (fun s u x valid free listed => m.valid_write_candidate earlier s u x valid free rowFresh colorFresh headBan listed)
    (columnWeight_le G m.blocks missing light m.columns W lightCap missingCap)
    (fun t => (total_columnWeight_le_boundary G m.blocks missing light m.columns (fun ne => m.apart ne) t).trans (boundary _))
    localSlots

end
end WeakTotalColoring.DenseAssignments.ModerateLayout

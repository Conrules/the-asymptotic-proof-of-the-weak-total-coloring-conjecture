import WeakTotalColoring.ReserveRestriction
import WeakTotalColoringMathlib.WeightedStarCandidates

namespace WeakTotalColoring

open StarTrialLayout MainOperationExperiment

universe u v w

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
variable {I : Type w} {n r : Nat} {main : MainMatchingData old missing I}

namespace ReserveGeometry

/-- The role, mark and orientation coordinates of the §11 sample. -/
abbrev sampledLayout (G : Graph V) (bits : SamplingBits (size G.vertices.length) n) :
    Bits G.vertices.length := fun j => bits (ambientIndex _ _ j)

/-- Turn the sampled six-bit masks into the reserve eligibility used in §12. -/
noncomputable def eligibilityOfBits (base : ReserveGeometry old missing r)
    (bits : SamplingBits (size G.vertices.length) n)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    (markCompatible : ∀ z,
      sampledLayout G bits (role G.vertices.length (G.vertexIndex z)) = true →
      sampledLayout G bits (mark G.vertices.length (G.vertexIndex z)) = true → main.marked z)
    (directionCompatible : ∀ x y, G.Adj x y →
      sampledLayout G bits (orientation (G.vertexIndex x) (G.vertexIndex y)) =
        direction (G.vertexIndex x) (G.vertexIndex y) → main.forward x y)
    (palette : ∀ x i, reserveOnBits (base.legalityMask G.vertexIndex ⟨x, i⟩ absent) bits = true →
      ¬ main.ordinary (base.options.color x i)) : ReserveEligibility main base where
  legal x i := reserveOnBits (base.legalityMask G.vertexIndex ⟨x, i⟩ absent) bits
  center_marked x i h := by
    have legal := (base.legality_iff G.vertexIndex ⟨x, i⟩ absent (sampledLayout G bits)).mp h
    exact markCompatible _ legal.1 legal.2.2.1
  terminal_marked x i h := by
    have legal := (base.legality_iff G.vertexIndex ⟨x, i⟩ absent (sampledLayout G bits)).mp h
    exact markCompatible _ legal.2.1 legal.2.2.2.1
  target_directed x i h := directionCompatible _ _ (base.target_adj x i)
    ((base.legality_iff G.vertexIndex ⟨x, i⟩ absent (sampledLayout G bits)).mp h).2.2.2.2.1
  terminal_directed x i h := directionCompatible _ _ (base.terminal_adj x i)
    ((base.legality_iff G.vertexIndex ⟨x, i⟩ absent (sampledLayout G bits)).mp h).2.2.2.2.2
  reserve_color := palette

end ReserveGeometry

namespace ReserveEligibility

/-- The §12 legal index row counts the same options as the §11 candidate test. -/
theorem legalIndices_length_eq_candidate (family : WeightedStars old missing n)
    (base : ReserveGeometry old missing r) (eligibility : ReserveEligibility main base)
    (ambient : Fin (size G.vertices.length) → FiniteProbability Bool)
    (theta : Rat) (theta_nonneg : 0 ≤ theta) (proposal_le_one : ∀ i, theta * family.weight i ≤ 1)
    (bits : SamplingBits (size G.vertices.length) n)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)
    (agrees : ∀ x i, eligibility.legal x i = reserveOnBits (base.legalityMask G.vertexIndex ⟨x, i⟩ absent) bits)
    (x : Fin r) :
    (eligibility.legalIndices x).length =
      (family.candidateData ambient theta theta_nonneg proposal_le_one base absent).legalReserveCount x bits := by
  classical
  let data := family.candidateData ambient theta theta_nonneg proposal_le_one base absent
  let atTarget : Fin (base.count x) ↪ base.options.Choice :=
    ⟨fun i => ⟨x, i⟩, fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have legalNodup : (eligibility.legalIndices x).Nodup := (List.nodup_finRange _).filter _
  change _ = ((data.reserveRow x).filter (fun o => reserveOnBits (data.legality o) bits = true)).card
  rw [← List.toFinset_card_of_nodup legalNodup, ← Finset.card_map atTarget]
  congr 1
  ext o
  rcases o with ⟨z, j⟩
  constructor
  · intro found
    obtain ⟨i, member, eq⟩ := Finset.mem_map.mp found
    change (⟨x, i⟩ : base.options.Choice) = ⟨z, j⟩ at eq
    cases eq
    have legalBit := (List.mem_filter.mp (List.mem_toFinset.mp member)).2
    have row : (⟨x, i⟩ : base.options.Choice) ∈ data.reserveRow x := by
      simp [data, CandidateHostData.reserveRow, WeightedStars.candidateData]
    apply Finset.mem_filter.mpr
    exact ⟨row, (agrees x i).symm ▸ legalBit⟩
  · intro found
    obtain ⟨row, legalBit⟩ := Finset.mem_filter.mp found
    have hx : z = x := by
      simpa [data, CandidateHostData.reserveRow, WeightedStars.candidateData] using row
    subst z
    apply Finset.mem_map.mpr
    exact ⟨j, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_finRange j, (agrees x j).trans legalBit⟩), rfl⟩

end ReserveEligibility

end WeakTotalColoring

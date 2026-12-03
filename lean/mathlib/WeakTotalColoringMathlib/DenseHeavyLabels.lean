import WeakTotalColoringMathlib.DensePairOutput
import WeakTotalColoringMathlib.NeutralLightScores

namespace WeakTotalColoring.DenseAssignments

open PointChoices GraphFinsets NeutralSelection
open scoped Classical BigOperators
noncomputable section

universe u w a
variable {V : Type u} {B : Type w} {U : Type a} [DecidableEq V]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}

/-- Heavy exterior sources use distinct labels at each block and avoid
that block's initially moderate palette. -/
structure HeavyColorPolicy (selection : Selection old) (blocks : B → Finset V)
    (lightCap initialLoss : Nat) : Prop where
  avoid : ∀ b x c, lightCap < exteriorWeight G (blocks b) x →
    selection.colors.color x=some c → c ∉ initiallyModerate old (blocks b) initialLoss
  unique : ∀ b x y c, lightCap < exteriorWeight G (blocks b) x →
    lightCap < exteriorWeight G (blocks b) y →
    selection.colors.color x=some c → selection.colors.color y=some c → x=y

theorem HeavyColorPolicy.merge_light {first next : Selection old}
    {blocks : B → Finset V} {lightCap initialLoss : Nat}
    (prior : HeavyColorPolicy first blocks lightCap initialLoss)
    (compatible : first.Compatibility next)
    (light : ∀ b x, next.Domain x → exteriorWeight G (blocks b) x ≤ lightCap) :
    HeavyColorPolicy (first.merge next compatible) blocks lightCap initialLoss := by
  have earlier (b : B) (x : V) (c : Fin (D+1)) (heavy : lightCap < exteriorWeight G (blocks b) x)
      (given : (first.merge next compatible).colors.color x=some c) : first.colors.color x=some c := by
    change (first.colors.color x).or (next.colors.color x)=some c at given
    cases h : first.colors.color x with
    | none =>
      have current : next.colors.color x=some c := by simpa [h] using given
      exact (Nat.not_le_of_gt heavy (light b x ⟨c,current⟩)).elim
    | some k => simpa [h] using given
  exact ⟨fun b x c heavy h => prior.avoid b x c heavy (earlier b x c heavy h),
    fun b x y c hx hy a d => prior.unique b x y c hx hy (earlier b x c hx a) (earlier b y c hy d)⟩

variable (P : PairLayout G B U (Fin (D+1))) (earlier : Selection old) (lightCap initialLoss : Nat)
variable {s : U → Option (Fin (D+1))}

theorem PairLayout.merge_heavyColorPolicy
    (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s)
    (prior : HeavyColorPolicy earlier P.blocks lightCap initialLoss)
    (oneEndpoint : ∀ u b x y, x ∈ P.sources u → y ∈ P.sources u →
      lightCap < exteriorWeight G (P.blocks b) x → lightCap < exteriorWeight G (P.blocks b) y → x=y) :
    HeavyColorPolicy ((P.plan old earlier lightCap initialLoss).merge earlier valid) P.blocks lightCap initialLoss := by
  let plan := P.plan old earlier lightCap initialLoss
  let joined := plan.merge earlier valid
  have labeled (x : V) (c : Fin (D+1)) (given : joined.colors.color x=some c) :
      earlier.colors.color x=some c ∨ ∃ u, s u=some c ∧ x ∈ P.sources u := by
    rcases (plan.merge_color earlier valid x c).mp given with before | after
    · exact .inl before
    · obtain ⟨u,d,picked,col⟩ := after
      obtain ⟨src,rfl⟩ := (P.part_color old earlier lightCap initialLoss (valid.allowed u d picked).1 x c).mp col
      exact .inr ⟨u,picked,src⟩
  have pairAvoid (b : B) (u : U) (x : V) (c : Fin (D+1))
      (p : s u=some c) (src : x ∈ P.sources u) (heavy : lightCap < exteriorWeight G (P.blocks b) x) :
      c ∉ initiallyModerate old (P.blocks b) initialLoss ∪ heavyLabels earlier (P.blocks b) lightCap :=
    (valid.allowed u c p).1.2.2 b ⟨x,src,heavy⟩
  have priorMember (b : B) (x : V) (c : Fin (D+1)) (heavy : lightCap < exteriorWeight G (P.blocks b) x)
      (given : earlier.colors.color x=some c) : c ∈ heavyLabels earlier (P.blocks b) lightCap :=
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices x),heavy⟩,by simp [given]⟩
  constructor
  · intro b x c heavy given
    rcases labeled x c given with before | ⟨u,h,src⟩
    · exact prior.avoid b x c heavy before
    · exact fun m => pairAvoid b u x c h src heavy (Finset.mem_union_left _ m)
  · intro b x y c hx hy first second
    rcases labeled x c first with a | ⟨u,pu,sx⟩ <;> rcases labeled y c second with d | ⟨v,pv,sy⟩
    · exact prior.unique b x y c hx hy a d
    · exact (pairAvoid b v y c pv sy hy (Finset.mem_union_right _ (priorMember b x c hx a))).elim
    · exact (pairAvoid b u x c pu sx hx (Finset.mem_union_right _ (priorMember b y c hy d))).elim
    · by_cases eq : u=v
      · subst v
        exact oneEndpoint u b x y sx sy hx hy
      · exact ((valid.pairwise eq pu pv).2 (.inr ⟨b,⟨x,sx,hx⟩,⟨y,sy,hy⟩⟩) rfl).elim

theorem exteriorScore_le_light_plus_heavy (selection : Selection old) (blocks : B → Finset V)
    (lightCap initialLoss : Nat) (policy : HeavyColorPolicy selection blocks lightCap initialLoss)
    (b : B) (c : Fin (D+1)) (cap : Nat)
    (siteBound : ∀ x, exteriorWeight G (blocks b) x ≤ cap) :
    (∑ x ∈ exteriorColorSources selection (blocks b) c, (neighbors G x ∩ blocks b).card) ≤
      selectionLightScore selection (blocks b) (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c +
        if c ∈ initiallyModerate old (blocks b) initialLoss then 0 else cap := by
  let exterior := exteriorColorSources selection (blocks b) c
  let heavy := exterior.filter (fun x => lightCap < exteriorWeight G (blocks b) x)
  let light := exterior.filter (fun x => exteriorWeight G (blocks b) x ≤ lightCap)
  have count : heavy.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    have a := Finset.mem_filter.mp hx
    have d := Finset.mem_filter.mp hy
    exact policy.unique b x y c a.2 d.2 (Finset.mem_filter.mp a.1).2.2 (Finset.mem_filter.mp d.1).2.2
  have hOnly : (∑ x ∈ heavy, (neighbors G x ∩ blocks b).card) ≤
      if c ∈ initiallyModerate old (blocks b) initialLoss then 0 else cap := by
    by_cases initiallyMod : c ∈ initiallyModerate old (blocks b) initialLoss
    · rw [if_pos initiallyMod]
      apply (Finset.sum_eq_zero fun x hx => ?_).le
      have atHeavy := Finset.mem_filter.mp hx
      exact (policy.avoid b x c atHeavy.2 (Finset.mem_filter.mp atHeavy.1).2.2 initiallyMod).elim
    · rw [if_neg initiallyMod]
      calc
        _ ≤ ∑ _ ∈ heavy, cap := by
          apply Finset.sum_le_sum
          intro x hx
          have outside := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
          simpa [exteriorWeight,outside] using siteBound x
        _ ≤ _ := by simpa using Nat.mul_le_mul_right cap count
  have lOnly : (∑ x ∈ light, (neighbors G x ∩ blocks b).card) =
      selectionLightScore selection (blocks b) (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c := by
    unfold light exterior exteriorColorSources selectionLightScore
    rw [Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    cases color : selection.colors.color x with
    | none => simp
    | some d =>
      by_cases out : x ∉ blocks b <;> by_cases same : d=c <;>
        by_cases low : exteriorWeight G (blocks b) x ≤ lightCap <;> simp [out,same,low,exteriorWeight]
  have split : (∑ x ∈ light, (neighbors G x ∩ blocks b).card)+
      (∑ x ∈ heavy, (neighbors G x ∩ blocks b).card) = ∑ x ∈ exterior, (neighbors G x ∩ blocks b).card := by
    have eq : heavy = exterior.filter (fun x => ¬exteriorWeight G (blocks b) x ≤ lightCap) := by
      ext x
      simp [heavy,not_le]
    rw [eq]
    exact Finset.sum_filter_add_sum_filter_not exterior
      (fun x => exteriorWeight G (blocks b) x ≤ lightCap) (fun x => (neighbors G x ∩ blocks b).card)
  rw [← split,lOnly]
  exact Nat.add_le_add_left hOnly _

end
end WeakTotalColoring.DenseAssignments

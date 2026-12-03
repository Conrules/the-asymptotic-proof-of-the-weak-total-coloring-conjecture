import WeakTotalColoringMathlib.DenseStageData

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection GraphFinsets Rainbow ComplementMatching
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : Graph V} {old : EdgeColoring G C}
variable (earlier : Selection old) (T rows fixed : Finset V) (colors : Finset C)
variable (balance : colors.card = rows.card)

local notation "stage" => stageBlockData earlier T rows fixed colors balance

/-- A wide column retains its degree after missing positions, removed
rows, occupied heads, and exterior colors have been accounted for. -/
theorem stageColumn_degree_loss (c : (stage).Column)
    (earlyInside : ∀ y ∈ T, earlier.colors.color y ≠ some c.val) :
    (columnRows old T T c.val).card ≤ Matrix.columnDegree (stage).shape ((stage).matrix old) c +
      (T \ rows).card + (T \ (stage).heads).card +
      (T.filter (fun x => old.IsMissing x c.val)).card +
      ∑ y ∈ G.vertices.toFinset.filter (fun y => y ∉ T ∧ earlier.colors.color y = some c.val),
        (neighbors G y ∩ T).card := by
  let allowed := legalColumn old T T (T \ rows) (T \ (stage).heads) earlier.colors.color c.val
  have map : allowed.card ≤ Matrix.columnDegree (stage).shape ((stage).matrix old) c := by
    rw [BlockData.matrix_columnDegree]
    have inj : Set.InjOn Prod.fst (allowed : Set (V×V)) :=
      (rawColumn_injOn_row old T T c.val).mono (fun _ hx => (Finset.mem_filter.mp hx).1)
    apply Finset.card_le_card_of_injOn Prod.fst _ inj
    intro e he
    obtain ⟨raw,newRow,newHead,exterior⟩ := Finset.mem_filter.mp he
    obtain ⟨location,head⟩ := Finset.mem_filter.mp raw
    obtain ⟨insideR,insideH⟩ := Finset.mem_product.mp location
    have atRow : e.1 ∈ rows := by by_contra no; exact newRow (Finset.mem_sdiff.mpr ⟨insideR,no⟩)
    have atHead : e.2 ∈ (stage).heads := by by_contra no; exact newHead (Finset.mem_sdiff.mpr ⟨insideH,no⟩)
    have allowedBy : allowedBy earlier e.1 c.val := by
      intro y edge label
      by_cases inside : y ∈ T
      · exact earlyInside y inside label
      · exact exterior ((mem_exteriorBlocks T _ _ _).mpr ⟨insideR,y,inside,label,G.adj_symm edge⟩)
    exact Finset.mem_filter.mpr ⟨atRow,allowedBy,e.2,atHead,head⟩
  have loss := legalColumn_card old T T (T \ rows) (T \ (stage).heads) earlier.colors.color c.val
  have missing := raw_column_loses_only_missing old T T c.val
  change _ ≤ allowed.card + _ + _ + _ at loss
  omega

variable {D : Nat} (oldD : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

include regular

omit [DecidableEq C] in
theorem stageRow_missing_positions_le (earlier : Selection oldD) (T rows fixed : Finset V)
    (colors : Finset (Fin (D+1))) (balance : colors.card = rows.card) (x : V)
    (earlyInside : ∀ y ∈ T, ∀ c ∈ colors, earlier.colors.color y ≠ some c) :
    let data := stageBlockData earlier T rows fixed colors balance
    (colors.filter (fun c => ¬data.supported oldD x c)).card ≤
      2*(neighbors G x \ T).card+(T \ data.heads).card+1 := by
  intro data
  let exterior := neighbors G x \ T
  let exteriorColors := exterior.biUnion (fun y => (earlier.colors.color y).toList.toFinset)
  let badHeads := neighbors G x \ data.heads
  let blocked := colorsAtBlockedHeads oldD x badHeads
  have subset : colors.filter (fun c => ¬data.supported oldD x c) ⊆
      insert (oldD.missingColor regular x) (blocked ∪ exteriorColors) := by
    intro c hc
    obtain ⟨listed,absent⟩ := Finset.mem_filter.mp hc
    by_cases legal : allowedBy earlier x c
    · by_cases missing : oldD.IsMissing x c
      · exact Finset.mem_insert.mpr (.inl (oldD.eq_missingColor_of_isMissing regular missing))
      · obtain ⟨z,edge,label,_⟩ := oldD.unique_neighbor_of_not_missing missing
        have cell : oldD.HeadCell x c z := ⟨edge,label⟩
        have outside : z ∉ data.heads := fun hz => absent ⟨legal,z,hz,cell⟩
        have blocked : c ∈ blocked := (mem_colorsAtBlockedHeads _ _ _ _).mpr
          ⟨z,Finset.mem_sdiff.mpr ⟨(mem_neighbors G x z).mpr edge,outside⟩,cell⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ blocked)
    · unfold allowedBy at legal
      push Not at legal
      obtain ⟨y,edge,label⟩ := legal
      have outside : y ∉ T := fun hy => earlyInside y hy c listed label
      have inExterior : y ∈ exterior := Finset.mem_sdiff.mpr ⟨(mem_neighbors G x y).mpr (G.adj_symm edge),outside⟩
      have atColor : c ∈ exteriorColors := Finset.mem_biUnion.mpr ⟨y,inExterior,by simp [label]⟩
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ atColor)
  have cover : badHeads ⊆ exterior ∪ (T \ data.heads) := by
    intro y hy
    obtain ⟨edge,missing⟩ := Finset.mem_sdiff.mp hy
    by_cases inside : y ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inside,missing⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨edge,inside⟩)
  have headCount : blocked.card ≤ exterior.card+(T \ data.heads).card :=
    (blocked_colors_card_le oldD x _).trans ((Finset.card_le_card cover).trans (Finset.card_union_le _ _))
  have exteriorCount : exteriorColors.card ≤ exterior.card := by
    have count := Finset.card_biUnion_le_card_mul exterior (fun y => (earlier.colors.color y).toList.toFinset) 1
      (by intro y _; cases earlier.colors.color y <;> simp)
    simpa using count
  have total := (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)
  have union := Finset.card_union_le blocked exteriorColors
  change _ ≤ 2*exterior.card+(T \ data.heads).card+1
  omega

end
end WeakTotalColoring.DenseAssignments

import WeakTotalColoringMathlib.BinnedAssignments

namespace WeakTotalColoring.EntropyReplay

universe u w
variable {Variable : Type u} {Mark : Type w} [DecidableEq Variable] [DecidableEq Mark]

noncomputable section
open scoped Classical

/-- Recover a canonically ordered erasure list from its set of marks.
An identifying mark specifies which variable was erased. -/
def erasuresFromMarks (owner : Mark → Variable) (marks : Finset Mark) : Erasures Variable Mark :=
  (marks.image owner).toList.attach.map fun v =>
    (v.val, (Finset.mem_image.mp (Finset.mem_toList.mp v.property)).choose)

omit [DecidableEq Mark] in
theorem erasuresFromMarks_variables (owner : Mark → Variable) (marks : Finset Mark) :
    (erasuresFromMarks owner marks).map Prod.fst = (marks.image owner).toList := by
  simpa only [erasuresFromMarks, List.map_map, Function.comp_def] using
    List.attach_map_subtype_val (marks.image owner).toList

omit [DecidableEq Mark] in
theorem mem_erasuresFromMarks {owner : Mark → Variable} {marks : Finset Mark}
    {pair : Variable × Mark} (present : pair ∈ erasuresFromMarks owner marks) :
    pair.2 ∈ marks ∧ owner pair.2 = pair.1 := by
  unfold erasuresFromMarks at present
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp present
  exact (Finset.mem_image.mp (Finset.mem_toList.mp v.property)).choose_spec

omit [DecidableEq Variable] [DecidableEq Mark] in
private theorem pair_eq_of_same_variable {event : Erasures Variable Mark}
    (nodup : (event.map Prod.fst).Nodup) {a b : Variable × Mark}
    (one : a ∈ event) (two : b ∈ event) (same : a.1=b.1) : a=b := by
  obtain ⟨i, iLt, aAt⟩ := List.getElem_of_mem one
  obtain ⟨j, jLt, bAt⟩ := List.getElem_of_mem two
  have aMapped : (event.map Prod.fst)[i]'(by simpa using iLt) = a.1 := by
    simp [aAt]
  have bMapped : (event.map Prod.fst)[j]'(by simpa using jLt) = b.1 := by
    simp [bAt]
  have index := (List.getElem_inj nodup).mp (aMapped.trans (same.trans bMapped.symm))
  subst j
  exact aAt.symm.trans bAt

theorem markSet_replays_event (owner : Mark → Variable) (event : Erasures Variable Mark)
    (owners : ∀ e ∈ event, owner e.2 = e.1) (distinct : (event.map Prod.fst).Nodup)
    (canonicalOrder : event.map Prod.fst = ((event.map Prod.snd).toFinset.image owner).toList) :
    erasuresFromMarks owner (event.map Prod.snd).toFinset = event := by
  let decoded := erasuresFromMarks owner (event.map Prod.snd).toFinset
  have sameVariables : decoded.map Prod.fst = event.map Prod.fst :=
    (erasuresFromMarks_variables owner _).trans canonicalOrder.symm
  have length : decoded.length = event.length := by
    simpa only [List.length_map] using congrArg List.length sameVariables
  apply List.ext_getElem length
  intro i left right
  let a := decoded[i]
  let b := event[i]
  have first : a.1=b.1 := by
    have e := congrArg (fun xs : List Variable => xs[i]?) sameVariables
    rw [List.getElem?_eq_getElem (by simpa using left), List.getElem?_eq_getElem (by simpa using right),
      List.getElem_map, List.getElem_map] at e
    exact Option.some.inj e
  have atA : a ∈ decoded := List.getElem_mem left
  have atB : b ∈ event := List.getElem_mem right
  have info := mem_erasuresFromMarks atA
  have mark : a.2 ∈ event.map Prod.snd := List.mem_toFinset.mp info.1
  obtain ⟨c, atC, rightEq⟩ := List.mem_map.mp mark
  have leftEq : c.1=a.1 := (owners c atC).symm.trans ((congrArg owner rightEq).trans info.2)
  have same : c=a := Prod.ext leftEq rightEq
  have originally : a ∈ event := same ▸ atC
  exact pair_eq_of_same_variable distinct originally atB first

end
end WeakTotalColoring.EntropyReplay

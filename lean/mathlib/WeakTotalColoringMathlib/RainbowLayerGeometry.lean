import WeakTotalColoringMathlib.RainbowLayerHost

namespace WeakTotalColoring.Rainbow.Layered

open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color] [Fintype Head]
variable {M : Matrix Row Color Head} {Q : Nat}

theorem row_degree (i : Fin Q) (r : Row) :
    (host M Q).degree (.row i r) = PartialMatching.rowDegree M r := by
  rw [degree_eq_card]
  unfold PartialMatching.rowDegree
  apply Finset.card_bij (fun item _ => CellSite.column M item.2)
  · intro item itemPresent
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have rowEq : CellSite.row M item.2 = r := (Finset.mem_filter.mp itemPresent).2.2
      exact rowEq ▸ item.2.property⟩
  · intro x hx y hy columnEq
    obtain ⟨xi, xr⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨yi, yr⟩ := (Finset.mem_filter.mp hy).2
    exact Prod.ext (xi.trans yi.symm) (CellSite.eq_of_row_column M (xr.trans yr.symm) columnEq)
  · intro c hc
    let e : CellSite M := ⟨(r, c), (Finset.mem_filter.mp hc).2⟩
    exact ⟨(i,e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩, rfl⟩

theorem column_degree (i : Fin Q) (c : Color) :
    (host M Q).degree (.column i c) = PartialMatching.columnDegree M c := by
  rw [degree_eq_card]
  unfold PartialMatching.columnDegree
  apply Finset.card_bij (fun item _ => CellSite.row M item.2)
  · intro item hit
    have columnEq : CellSite.column M item.2 = c := (Finset.mem_filter.mp hit).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, columnEq ▸ item.2.property⟩
  · intro x hx y hy rowEq
    obtain ⟨xi, xc⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨yi, yc⟩ := (Finset.mem_filter.mp hy).2
    exact Prod.ext (xi.trans yi.symm) (CellSite.eq_of_row_column M rowEq (xc.trans yc.symm))
  · intro r hr
    let e : CellSite M := ⟨(r, c), (Finset.mem_filter.mp hr).2⟩
    exact ⟨(i,e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩, rfl⟩

def headCount (M : Matrix Row Color Head) [DecidableEq Head] (h : Head) : Nat :=
  (Finset.univ.filter (fun p : Row × Color => M.Cell p.1 p.2 h)).card

theorem head_degree [DecidableEq Head] (i : Fin Q) (h : Head) :
    (host M Q).degree (.head i h) = headCount M h := by
  rw [degree_eq_card]
  unfold headCount
  apply Finset.card_bij (fun item _ => item.2.val)
  · intro item hit
    have headEq : CellSite.head M item.2 = h := (Finset.mem_filter.mp hit).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, headEq ▸ CellSite.cell M item.2⟩
  · intro x hx y hy eq
    obtain ⟨xi, _⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨yi, _⟩ := (Finset.mem_filter.mp hy).2
    exact Prod.ext (xi.trans yi.symm) (Subtype.ext eq)
  · intro p hp
    have cell := (Finset.mem_filter.mp hp).2
    let e : CellSite M := ⟨p, by simp [Matrix.Cell] at cell; simp [cell]⟩
    have eq : CellSite.head M e = h := Option.some.inj ((CellSite.cell M e).symm.trans cell)
    exact ⟨(i,e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, eq⟩⟩, rfl⟩

theorem site_degree (e : CellSite M) :
    (host M Q).degree (.site e) = Q := by
  rw [degree_eq_card]
  calc
    _ = (Finset.univ : Finset (Fin Q)).card := by
      apply Finset.card_bij (fun item _ => item.1)
      · exact fun _ _ => Finset.mem_univ _
      · intro x hx y hy eq
        exact Prod.ext eq (((Finset.mem_filter.mp hx).2 : x.2 = e).trans ((Finset.mem_filter.mp hy).2 : y.2 = e).symm)
      · intro j _
        exact ⟨(j,e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    _ = Q := by simp

private theorem sum_map_eq_of_nodup {A : Type a} [DecidableEq A] (xs : List A) (nd : xs.Nodup) (w : A → Nat) :
    (xs.map w).sum = ∑ a ∈ xs.toFinset, w a := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp nd
    simp [Finset.sum_insert, absent, ih nd]

omit [Fintype Head] in
theorem headCount_eq [DecidableEq Head] (shape : Shape Row Color) (h : Head) :
    headCount M h = Matrix.headMultiplicity shape M h := by
  let marked (r : Row) := (Finset.univ.filter (fun c => M.Cell r c h)).card
  have rowEval (r : Row) : shape.colors.countP (fun c => decide (M.Cell r c h)) = marked r := by
    have all : shape.colors.toFinset = Finset.univ := Finset.eq_univ_of_forall
      (fun c => List.mem_toFinset.mpr (shape.mem_colors c))
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (shape.colors_nodup.filter _),
      List.toFinset_filter, all]
    congr 1
    ext c
    simp
  have rowSum : Matrix.headMultiplicity shape M h = ∑ r : Row, marked r := by
    unfold Matrix.headMultiplicity
    simp only [rowEval]
    rw [sum_map_eq_of_nodup _ shape.rows_nodup]
    congr 1
    exact Finset.eq_univ_of_forall (fun r => List.mem_toFinset.mpr (shape.mem_rows r))
  rw [rowSum, headCount, Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r _
  exact (Finset.card_filter (s := (Finset.univ : Finset Color)) (fun c => M.Cell r c h)).symm

end
end WeakTotalColoring.Rainbow.Layered

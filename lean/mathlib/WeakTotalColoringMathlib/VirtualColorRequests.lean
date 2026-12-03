import WeakTotalColoringMathlib.VirtualQuietJoint
import WeakTotalColoringMathlib.ObservedProductTrials

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (c : Fin (D+1))

def colorTime (w : Fin n) (draw : RawDraw G bits M w) : Option (Fin M) :=
  if drawnColor old bits w draw = c then some draw.2 else none

theorem colorTime_eq_some_iff (w : Fin n) (draw : RawDraw G bits M w) (t : Fin M) :
    colorTime old bits c w draw = some t ↔ drawnColor old bits w draw = c ∧ draw.2 = t := by
  by_cases h : drawnColor old bits w draw = c <;> simp [colorTime,h]

theorem colorTime_eq_none_iff (w : Fin n) (draw : RawDraw G bits M w) :
    colorTime old bits c w draw = none ↔ drawnColor old bits w draw ≠ c := by
  by_cases h : drawnColor old bits w draw = c <;> simp [colorTime,h]

theorem drawnColor_eq_of_index {w : Fin n} (a b : RawDraw G bits M w) (h : a.1 = b.1) :
    drawnColor old bits w a = drawnColor old bits w b := by
  obtain ⟨ai,atime⟩ := a
  obtain ⟨bi,bt⟩ := b
  change ai = bi at h
  subst bi
  rfl

theorem drawnIndex_eq_of_color {w : Fin n} (a b : RawDraw G bits M w)
    (h : drawnColor old bits w a = drawnColor old bits w b) : a.1 = b.1 := by
  have head : drawnHead bits w a = drawnHead bits w b :=
    old.headCell_unique_head (h ▸ drawnCell old bits w a) (drawnCell old bits w b)
  exact (crossingHeads_nodup bits w).get_inj_iff.mp head

theorem eligible_iff_exists_draw (w : Fin n) (t : Fin M) :
    ColorCut.Eligible old bits w c ↔ ∃ i, drawnColor old bits w (i,t) = c := by
  constructor
  · rintro ⟨y,cell,cross⟩
    obtain ⟨i,head⟩ := List.mem_iff_get.mp ((mem_crossingHeads bits w y).mpr ⟨cell.choose,cross⟩)
    have own := drawnCell old bits w (i,t)
    change drawnHead bits w (i,t) = y at head
    rw [head] at own
    exact ⟨i,old.headCell_unique_color own cell⟩
  · rintro ⟨i,h⟩
    exact ⟨_,h ▸ drawnCell old bits w (i,t),((mem_crossingHeads bits w _).mp (drawnHead_mem bits w (i,t))).2⟩

variable (root : Fin n)

/-- Stage one exposes the tested color and its priority only at
neighbors of the vertex being tested. -/
def neighborColorTime (w : Fin n) (draw : RawDraw G bits M w) : Option (Fin M) :=
  if G.Adj root w then colorTime old bits c w draw else none

variable (outer : (w : Fin n) → RawDraw G bits M w)

def colorCarriers : Finset (Fin n) :=
  (neighbors G root).filter (fun w => drawnColor old bits w (outer w) = c)

abbrev ColorCarrier := {w : Fin n // w ∈ colorCarriers old bits c root outer}

local notation "carriers" => colorCarriers old bits c root outer
local notation "Carrier" => ColorCarrier old bits c root outer

theorem mem_colorCarriers (w : Fin n) :
    w ∈ carriers ↔ G.Adj root w ∧ drawnColor old bits w (outer w) = c := by
  simp only [colorCarriers,Finset.mem_filter,mem_neighbors]

theorem carrier_has_fixed_draw (raw : (w : Fin n) → RawDraw G bits M w)
    (observed : ∀ w, neighborColorTime old bits c root w (raw w) = neighborColorTime old bits c root w (outer w))
    (a : Carrier) : raw a.1 = outer a.1 := by
  obtain ⟨edge,color⟩ := (mem_colorCarriers old bits c root outer a.1).mp a.2
  have eq := observed a.1
  rw [neighborColorTime,neighborColorTime,if_pos edge,if_pos edge,
    (colorTime_eq_some_iff old bits c a.1 (outer a.1) (outer a.1).2).mpr ⟨color,rfl⟩] at eq
  obtain ⟨newColor,time⟩ := (colorTime_eq_some_iff old bits c a.1 (raw a.1) (outer a.1).2).mp eq
  exact Prod.ext (drawnIndex_eq_of_color old bits _ _ (newColor.trans color.symm)) time

theorem carrier_of_observed_draw (raw : (w : Fin n) → RawDraw G bits M w)
    (observed : ∀ w, neighborColorTime old bits c root w (raw w) = neighborColorTime old bits c root w (outer w))
    (w : Fin n) (edge : G.Adj root w) (color : drawnColor old bits w (raw w) = c) : w ∈ carriers := by
  have eq := (observed w).symm
  rw [neighborColorTime,neighborColorTime,if_pos edge,if_pos edge,
    (colorTime_eq_some_iff old bits c w (raw w) (raw w).2).mpr ⟨color,rfl⟩] at eq
  exact (mem_colorCarriers old bits c root outer w).mpr
    ⟨edge,((colorTime_eq_some_iff old bits c w (outer w) (raw w).2).mp eq).1⟩

theorem carrier_head_injective :
    Function.Injective (fun a : Carrier => drawnHead bits a.1 (outer a.1)) := by
  intro a b head
  have ap := ((mem_colorCarriers old bits c root outer a.1).mp a.2).2
  have bp := ((mem_colorCarriers old bits c root outer b.1).mp b.2).2
  have first : old.HeadCell a.1 c (drawnHead bits b.1 (outer b.1)) := by
    simpa only [ap,head] using drawnCell old bits a.1 (outer a.1)
  have second : old.HeadCell b.1 c (drawnHead bits b.1 (outer b.1)) := by
    simpa only [bp] using drawnCell old bits b.1 (outer b.1)
  exact Subtype.ext (old.headCell_unique_row first second)

/-- At a row only one among the head requests can succeed, and the
tested color is disjoint from all of those requests. -/
def carrierHeadRequest (a : Carrier) (w : Fin n) (draw : RawDraw G bits M w) : Prop :=
  w ≠ a.1 ∧ drawnHead bits w draw = drawnHead bits a.1 (outer a.1) ∧ earlierDraw bits draw (outer a.1)

theorem carrierHeadRequest_unique (a b : Carrier) (w : Fin n) (draw : RawDraw G bits M w)
    (ha : carrierHeadRequest old bits c root outer a w draw)
    (hb : carrierHeadRequest old bits c root outer b w draw) : a = b :=
  carrier_head_injective old bits c root outer (ha.2.1.symm.trans hb.2.1)

theorem carrierHeadRequest_not_color (a : Carrier) (w : Fin n) (draw : RawDraw G bits M w)
    (ha : carrierHeadRequest old bits c root outer a w draw) : drawnColor old bits w draw ≠ c := by
  intro h
  have color := ((mem_colorCarriers old bits c root outer a.1).mp a.2).2
  exact blockers_color_head_disjoint old bits ha.1 (outer a.1) draw (h.trans color.symm) ha.2.1

def colorRecordBlocks (a : Carrier) (w : Fin n) (record : Option (Fin M)) : Prop :=
  G.Adj a.1 w ∧ ∃ t, record = some t ∧ t.val < earlierCount a.1 w (outer a.1).2

theorem colorRecordBlocks_iff (a : Carrier) (w : Fin n) (draw : RawDraw G bits M w) :
    colorRecordBlocks old bits c root outer a w (colorTime old bits c w draw) ↔
      G.Adj a.1 w ∧ drawnColor old bits w draw = c ∧ earlierDraw bits draw (outer a.1) := by
  unfold colorRecordBlocks
  constructor
  · rintro ⟨edge,t,rec,early⟩
    obtain ⟨color,time⟩ := (colorTime_eq_some_iff old bits c w draw t).mp rec
    exact ⟨edge,color,(earlierDraw_iff_time_bound bits draw (outer a.1)).mpr (time.symm ▸ early)⟩
  · rintro ⟨edge,color,early⟩
    exact ⟨edge,draw.2,(colorTime_eq_some_iff old bits c w draw draw.2).mpr ⟨color,rfl⟩,
      (earlierDraw_iff_time_bound bits draw (outer a.1)).mp early⟩

def profileQuiet (record : Fin n → Option (Fin M)) (headApproved : Carrier → Prop) : Prop :=
  ∀ a : Carrier, headApproved a → ∃ w, colorRecordBlocks old bits c root outer a w (record w)

theorem quiet_iff_color_profile (raw : (w : Fin n) → RawDraw G bits M w)
    (observed : ∀ w, neighborColorTime old bits c root w (raw w) = neighborColorTime old bits c root w (outer w)) :
    neighborColorQuiet old bits root c raw ↔ profileQuiet old bits c root outer (fun w => colorTime old bits c w (raw w))
      (fun a => ∀ w, ¬ carrierHeadRequest old bits c root outer a w (raw w)) := by
  have kept (a : Carrier) : retainedAt old bits raw a.1 ↔
      (∀ w, ¬ carrierHeadRequest old bits c root outer a w (raw w)) ∧
        ∀ w, ¬ colorRecordBlocks old bits c root outer a w (colorTime old bits c w (raw w)) := by
    rw [retainedAt_iff_no_blockDraw,carrier_has_fixed_draw old bits c root outer raw observed a]
    have color := ((mem_colorCarriers old bits c root outer a.1).mp a.2).2
    simp only [colorRecordBlocks_iff,carrierHeadRequest,blocksDraw,color]
    constructor
    · intro h
      exact ⟨fun w hw => h w ⟨Or.inr hw.2.1,hw.2.2⟩,fun w hw => h w ⟨Or.inl ⟨hw.1,hw.2.1⟩,hw.2.2⟩⟩
    · intro h w block
      rcases block.1 with ⟨edge,matchC⟩ | matchH
      · exact h.2 w ⟨edge,matchC,block.2⟩
      · by_cases eq : w = a.1
        · subst w
          have fixed := carrier_has_fixed_draw old bits c root outer raw observed a
          rw [fixed] at block
          exact (show ¬ earlierDraw bits (outer a.1) (outer a.1) by simp [earlierDraw]) block.2
        · exact h.1 w ⟨eq,matchH,block.2⟩
  constructor
  · intro quiet a head
    by_contra! none
    obtain ⟨edge,color⟩ := (mem_colorCarriers old bits c root outer a.1).mp a.2
    exact quiet a.1 edge ((kept a).mpr ⟨head,none⟩)
      ((carrier_has_fixed_draw old bits c root outer raw observed a) ▸ color)
  · intro profile w edge keep color
    let a : Carrier := ⟨w,carrier_of_observed_draw old bits c root outer raw observed w edge color⟩
    obtain ⟨head,quiet⟩ := (kept a).mp keep
    obtain ⟨z,blocked⟩ := profile a head
    exact quiet z blocked

end
end WeakTotalColoring.VirtualColoring

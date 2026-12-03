import WeakTotalColoringMathlib.RainbowCutTests

namespace WeakTotalColoring.Rainbow.CutSampling

open FiniteProbability BinaryCoordinateMixing

universe u v w a
variable {n : Nat}

def pinnedCount (prescribed : Fin n → Option Bool) : Nat :=
  (Finset.univ.filter (fun j => (prescribed j).isSome = true)).card

private theorem pinned_reads {A : Type u} (T : CountTest A n) (prescribed : Fin n → Option Bool) :
    T.terms.countP (T.touches (fun j => (prescribed j).isSome)) ≤ 3 * pinnedCount prescribed :=
  (T.count_touches_le_reads _).trans (T.reads_le_selected _)

@[simp] private theorem used_empty {A : Type u} (test : Fin n → Bool) (x : A) :
    (ReadRole.empty : ReadRole A n).used test x = false := rfl

@[simp] private theorem used_injective {A : Type u} (f : A → Fin n) (inj : Function.Injective f)
    (test : Fin n → Bool) (x : A) :
    (ReadRole.ofInjective f inj).used test x = test (f x) := rfl

private theorem touches_fun {A : Type u} (T : CountTest A n) (test : Fin n → Bool) :
    T.touches test = fun x => T.first.used test x || (T.second.used test x || T.third.used test x) := rfl

variable {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (layout : Layout V Color n) (shape : Shape Row Color)
variable (prescribed : Fin n → Option Bool)

@[simp] private theorem row_used_pinned (r : Row) (c : Color) :
    (headAcrossRow P layout r).used (fun j => (prescribed j).isSome) c =
      blockedHead layout prescribed M r c := by
  cases h : M r c <;> simp [ReadRole.used, headAcrossRow, blockedHead, h]

@[simp] private theorem column_used_pinned (r : Row) (c : Color) :
    (headAcrossColumn P layout c).used (fun j => (prescribed j).isSome) r =
      blockedHead layout prescribed M r c := by
  cases h : M r c <;> simp [ReadRole.used, headAcrossColumn, blockedHead, h]

private theorem single_free_mass (i : Fin n) (b : Bool) (free : prescribed i = none) :
    ((law prescribed).mass (fun bits => decide (bits i = b)) : ℝ) = 1 / 2 := by
  have event : (fun (bits : Fin n → Bool) => decide (bits i = b)) = require [(i, b)] := by
    funext bits
    simp [require]
  rw [event, mass_require_free prescribed [(i, b)] (by simp) (by simpa using free)]
  norm_num [remainingWeight]

variable [DecidableEq V]

theorem mean_rows (b : Bool) :
    |mean P layout shape prescribed (.rows b) - (shape.rows.length : ℝ) / 2| ≤
      3 * (pinnedCount prescribed : ℝ) := by
  let pinned (r : Row) := (prescribed (layout.vertex (P.vertex r))).isSome
  have exceptions : shape.rows.countP pinned ≤ 3 * pinnedCount prescribed := by
    simpa [rowSizeTest, touches_fun, rowRead, pinned] using
      pinned_reads (rowSizeTest P layout shape b) prescribed
  have raw := expectation_countP_window (law prescribed) shape.rows (fun _ => true) pinned
    (fun r bits => decide (bits (layout.vertex (P.vertex r)) = b)) (1 / 2)
    (by norm_num) (by norm_num) (by simp)
    (fun r _ _ free => single_free_mass prescribed _ b (by simpa [pinned] using free))
  have cap : (shape.rows.countP pinned : ℝ) ≤ 3 * (pinnedCount prescribed : ℝ) := by exact_mod_cast exceptions
  rw [List.countP_true] at raw
  rw [show (shape.rows.length : ℝ) / 2 = (1 / 2 : ℝ) * (shape.rows.length : ℝ) by ring]
  exact raw.trans cap

theorem mean_colors (b : Bool) (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    mean P layout shape prescribed (.colors b) = (shape.colors.length : ℝ) / 2 := by
  have raw := expectation_countP_window (law prescribed) shape.colors (fun _ => true) (fun _ => false)
    (fun c bits => decide (bits (layout.color c) = b)) (1 / 2)
    (by norm_num) (by norm_num) (by simp)
    (fun c _ _ _ => single_free_mass prescribed _ b (colorsFree c))
  simp only [List.countP_true, List.countP_false, Function.const_apply, Nat.cast_zero,
    abs_nonpos_iff, sub_eq_zero] at raw
  rw [show (shape.colors.length : ℝ) / 2 = (1 / 2 : ℝ) * (shape.colors.length : ℝ) by ring]
  exact raw

theorem mean_row_degree (r : Row) (b : Bool) (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    |mean P layout shape prescribed (.rowDegree r b) - (1 / 4 : ℝ) * Matrix.rowDegree shape M r| ≤
      3 * (pinnedCount prescribed : ℝ) := by
  have count : shape.colors.countP (blockedHead layout prescribed M r) ≤ 3 * pinnedCount prescribed := by
    simpa [rowTest, touches_fun, colorRead, colorsFree] using
      pinned_reads (rowTest P layout shape r b) prescribed
  exact (expectation_row_degree layout prescribed shape r b colorsFree).trans (by exact_mod_cast count)

theorem mean_column_degree (c : Color) (b : Bool) :
    |mean P layout shape prescribed (.columnDegree c b) - (1 / 4 : ℝ) * Matrix.columnDegree shape M c| ≤
      3 * (pinnedCount prescribed : ℝ) := by
  have count : shape.rows.countP (fun r => (prescribed (layout.vertex (P.vertex r))).isSome ||
      blockedHead layout prescribed M r c) ≤ 3 * pinnedCount prescribed := by
    simpa [columnTest, touches_fun, rowRead] using
      pinned_reads (columnTest P layout shape c b) prescribed
  exact (expectation_column_degree P layout prescribed shape c b).trans (by exact_mod_cast count)

theorem mean_row_codegree {r s : Row} (different : r ≠ s) (b : Bool)
    (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    |mean P layout shape prescribed (.rowCodegree r s b) - (1 / 8 : ℝ) * Matrix.rowCodegree shape M r s| ≤
      3 * (pinnedCount prescribed : ℝ) := by
  have count : shape.colors.countP (fun c => blockedHead layout prescribed M r c ||
      blockedHead layout prescribed M s c) ≤ 3 * pinnedCount prescribed := by
    simpa [rowPairTest, touches_fun, colorRead, colorsFree] using
      pinned_reads (rowPairTest P layout shape r s b) prescribed
  exact (expectation_row_codegree P layout prescribed shape different b colorsFree).trans (by exact_mod_cast count)

theorem mean_column_codegree {c d : Color} (different : c ≠ d) (b : Bool) :
    |mean P layout shape prescribed (.columnCodegree c d b) - (1 / 8 : ℝ) * Matrix.columnCodegree shape M c d| ≤
      3 * (pinnedCount prescribed : ℝ) := by
  have count : shape.rows.countP (fun r => (prescribed (layout.vertex (P.vertex r))).isSome ||
      (blockedHead layout prescribed M r c || blockedHead layout prescribed M r d)) ≤ 3 * pinnedCount prescribed := by
    simpa [columnPairTest, touches_fun, rowRead] using
      pinned_reads (columnPairTest P layout shape c d b) prescribed
  exact (expectation_column_codegree P layout prescribed shape different b).trans (by exact_mod_cast count)

theorem mean_head (h : V) (b : Bool) (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    |mean P layout shape prescribed (.head h b) - (1 / 4 : ℝ) * Matrix.headMultiplicity shape M h| ≤
      3 * (pinnedCount prescribed : ℝ) := by
  have count₁ : (rowRead P layout).count shape.rows (fun j => (prescribed j).isSome) ≤ pinnedCount prescribed :=
    (rowRead P layout).count_le_selected shape.rows_nodup _
  have count : (shape.rows.countP (fun r => (prescribed (layout.vertex (P.vertex r))).isSome)) ≤
      3 * pinnedCount prescribed := by
    apply Nat.le_trans (m := pinnedCount prescribed)
    · exact count₁
    · omega
  exact (expectation_head_multiplicity P layout shape prescribed h b colorsFree).trans (by exact_mod_cast count)

end WeakTotalColoring.Rainbow.CutSampling

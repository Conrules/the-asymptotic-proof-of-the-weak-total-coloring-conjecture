import WeakTotalColoringMathlib.DyadicDegreeScale
import WeakTotalColoringMathlib.Section5CutScales

namespace WeakTotalColoring

noncomputable section

def rootRate (r : Nat) (a : Nat) : ℝ := 1/(r:ℝ)^a

theorem rootRate_nonneg (r a : Nat) : 0≤rootRate r a := by unfold rootRate; positivity

theorem rootRate_mul (r a b : Nat) :
    rootRate r a*rootRate r b=rootRate r (a+b) := by
  unfold rootRate
  rw [pow_add,one_div_mul_one_div]

theorem rootRate_antitone {r : Nat} (r0 : 0<r) {a b : Nat} (hab : a≤b) :
    rootRate r b≤rootRate r a := by
  have r1 : (1:ℝ)≤r := by exact_mod_cast Nat.succ_le_of_lt r0
  unfold rootRate
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ r1 hab)

theorem rootRate_coefficient {r : Nat} {c : ℝ} {a b : Nat} (r0 : 0<r) (hr : c≤r) (ab : a<b) :
    c*rootRate r b≤rootRate r a := by
  have rp : (0:ℝ)<r := by exact_mod_cast r0
  calc
    _ ≤ (r:ℝ)*rootRate r b := mul_le_mul_of_nonneg_right hr (rootRate_nonneg _ _)
    _ = rootRate r (b-1) := by
      unfold rootRate
      have eq : (r:ℝ)^b=(r:ℝ)^(b-1)*(r:ℝ) := by rw [← pow_succ,show b-1+1=b by omega]
      rw [eq]
      field_simp
    _ ≤ _ := rootRate_antitone r0 (by omega)

theorem inverse_degree_le_rootRate {D scale r a : Nat} (r0 : 0<r)
    (comparison : r^scale≤D) (h : a≤scale) : 1/(D:ℝ)≤rootRate r a := by
  unfold rootRate
  have growth := (Nat.pow_le_pow_right r0 h).trans comparison
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast growth)

theorem cutError_normalized_le_rootRate {D scale a : Nat} (D0 : 0<D) (s0 : 0<scale)
    (room : 4*a≤scale) :
    ((ColorCut.cutError D:Rat):ℝ)/(D:ℝ)≤rootRate (dyadicDegreeRoot D scale) a := by
  let v := D.log2/scale
  have r : ((dyadicDegreeRoot D scale)^a:Nat) ≤ 2^(D.log2/4) := by
    change (2^v)^a≤_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr ?_)
    calc
      _ = v*(4*a) := by ring
      _ ≤ v*scale := Nat.mul_le_mul_left _ room
      _ ≤ D.log2 := Nat.div_mul_le_self _ _
  have irreducible : ((ColorCut.cutError D:Rat):ℝ)/(D:ℝ) =
      (1:ℝ)/((2^(D.log2/4):Nat):ℝ) := by
    have d0 : (D:ℝ)≠0 := by exact_mod_cast D0.ne'
    unfold ColorCut.cutError
    push_cast
    field_simp
  rw [irreducible]
  have positive : (0:ℝ)<(dyadicDegreeRoot D scale:ℝ)^a :=
    pow_pos (Nat.cast_pos.mpr (dyadicDegreeRoot_pos _ _)) _
  exact div_le_div_of_nonneg_left zero_le_one positive (by exact_mod_cast r)

theorem rootRate_times_degree_ge {D scale r a : Nat} (r0 : 0<r) (h : a≤scale) (ge : r^scale≤D) :
    (r:ℝ)^(scale-a) ≤ (D:ℝ)*rootRate r a := by
  unfold rootRate
  have rp : (0:ℝ)<r := by exact_mod_cast r0
  rw [mul_one_div]
  apply (le_div_iff₀ (pow_pos rp _)).mpr
  rw [← pow_add,show scale-a+a=scale by omega]
  exact_mod_cast ge

end
end WeakTotalColoring

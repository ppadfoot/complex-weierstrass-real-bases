import ComplexWeierstrass.ConjugateTaylor
import ComplexWeierstrass.ResponseRates

/-! Complex form of bilateral height and a rotating family of prescribed phases. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def join (p : Plane) : ℂ := ⟨p.1,p.2⟩
def splitC (z : ℂ) : Plane := (z.re,z.im)

@[simp] theorem join_split (z : ℂ) : join (splitC z) = z := rfl
@[simp] theorem split_join (p : Plane) : splitC (join p) = p := rfl
theorem join_bound (p : Plane) : ‖join p‖ ≤ 2*‖p‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem split_bound (z : ℂ) : ‖splitC z‖ ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

def term (b l : ℝ) (V : PhaseTorus) (x : ℝ) (j : ℤ) :=
  ((l^j : ℝ):ℂ) * (wave (V j)*(wave ↑(b^j*x)-1))

theorem offset_wave (V : PhaseTorus) (j : ℤ) :
    wave (offset V j) = wave (V j)*(-Complex.I) := by
  have he : wave (offset V j) * Complex.I = wave (V j) := by
    rw [← quarter_wave,← wave_add]
    simp [offset,quarterTurn]
  rw [← he,mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,mul_one]

theorem height_sum (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (V : PhaseTorus) (x : ℝ) :
    HasSum (term b l V x) (join (planar b l V x)) := by
  apply (Complex.hasSum_iff ..).mpr
  constructor
  · have eq (j : ℤ) : (term b l V x j).re = incrementTerm b l (Past.representative V) x j := by
      rw [term,Complex.re_ofReal_mul,physical_wave]
    simp_rw [eq]
    exact (summable_incrementTerm hb hl hl' (Past.representative V) x).hasSum
  · have eq (j : ℤ) : (term b l V x j).im =
        incrementTerm b l (Past.representative (offset V)) x j := by
      rw [term,Complex.im_ofReal_mul,physical_wave,offset_wave,mul_right_comm (wave _),
        mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg]
    simp_rw [eq]
    exact (summable_incrementTerm hb hl hl' (Past.representative (offset V)) x).hasSum

def twist (c : ℂ) (V : PhaseTorus) : PhaseTorus :=
  fun j => V j + ↑((c^j).arg / τ)

theorem twist_term (c : ℂ) (b l : ℝ) (V : PhaseTorus) (x : ℝ) (j : ℤ) :
    term b (l*‖c‖) (twist c V) x j = c^j * term b l V x j := by
  have h : ((‖c‖^j : ℝ):ℂ) * wave ↑((c^j).arg / τ) = c^j := by
    rw [wave_coe,mul_div_cancel₀ _ tau_pos.ne',← norm_zpow]
    exact Complex.norm_mul_exp_arg_mul_I _
  rw [term,term,twist,wave_add,mul_zpow,Complex.ofReal_mul]
  conv_rhs => rw [← h]
  ring

def colTerm (b l : ℝ) (V : PhaseTorus) (x : ℝ) (c w : ℂ) (j : ℤ) :=
  ((τ:ℂ)*Complex.I)*((shift c w j:ℝ):ℂ)*term b l V x j

def col (b l : ℝ) (V : PhaseTorus) (x : ℝ) (c w : ℂ) :=
  ∑' j, colTerm b l V x c w j

theorem col_bound (hl : 0 < l) (V : PhaseTorus) (x : ℝ) (c w : ℂ) (j : ℤ) :
    ‖colTerm b l V x c w j‖ ≤ τ*‖w‖*‖term b (l*‖c‖) V x j‖ := by
  rw [colTerm,term,term,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul
    (((l*‖c‖)^j : ℝ):ℂ),Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg tau_pos.le,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg (zpow_pos hl j).le,
    Complex.norm_real,Real.norm_of_nonneg (zpow_nonneg (mul_nonneg hl.le (norm_nonneg c)) j),mul_zpow]
  have h := tau_pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shift_bound c w j) h.le)
    (mul_nonneg (zpow_pos hl _).le (norm_nonneg _))).trans_eq ?_
  ring

theorem col_sum (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1)
    (V : PhaseTorus) (x : ℝ) (w : ℂ) :
    HasSum (colTerm b l V x c w) (col b l V x c w) :=
  (Summable.of_norm_bounded ((height_sum hb hs hs' V x).summable.norm.mul_left (τ*‖w‖))
    (col_bound hl V x c w)).hasSum

end ComplexWeierstrass.Response

import ComplexWeierstrass.ResponseConclusion

/-! At equality the slope is a finite drift. Errors are confined to the two ends of the drift block. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def bump (r : ℝ) (j : ℤ) := if 0 ≤ j then r^j else r^(-j)

theorem bump_sum {r : ℝ} (pr : 0 < r) (hr : r < 1) : Summable (bump r) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa [bump] using summable_geometric_of_lt_one pr.le hr
  · have hh := (summable_geometric_of_lt_one pr.le hr).mul_right r
    convert! hh using 1

theorem bump_pos {r : ℝ} (pr : 0 < r) (j : ℤ) : 0 < bump r j := by
  unfold bump;split <;> positivity

def weight (c u : ℂ) (j : ℤ) := shift c u j / ‖c‖^j
def drift (V : PhaseTorus) (c u : ℂ) (j : ℤ) :=
  -((τ:ℂ)^2)*((weight c u j:ℝ):ℂ)*wave (V j)

theorem abs_weight (pc : 0 < ‖c‖) {u : ℂ} (hu : ‖u‖ ≤ 1) (j : ℤ) :
    |weight c u j| ≤ 1 := by
  rw [weight,abs_div,abs_of_pos (zpow_pos pc j),div_le_one (zpow_pos pc j)]
  exact (shift_bound ..).trans (mul_le_of_le_one_right (zpow_pos pc _).le hu)

theorem scaled (pb : 0 < b) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1) (j : ℤ) :
    l^j * ‖c‖^j = (b⁻¹)^j ∧ (b*l)^j = ‖c‖^(-j) := by
  constructor
  · rw [← mul_zpow,show l*‖c‖ = b⁻¹ from mul_left_cancel₀ pb.ne' (by rw [mul_inv_cancel₀ pb.ne',← mul_assoc,eq])]
  · rw [show b*l = ‖c‖⁻¹ from mul_right_cancel₀ pc.ne' (by rw [eq,inv_mul_cancel₀ pc.ne']),inv_zpow,zpow_neg]

theorem linear_identity (pb : 0 < b) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1)
    (V : PhaseTorus) (x : ℝ) (u : ℂ) (j : ℤ) :
    colTerm b l V x c u j - (x:ℂ)*drift V c u j =
      ((τ:ℂ)*Complex.I)*((weight c u j:ℝ):ℂ)*(((b⁻¹)^j:ℝ):ℂ)*
        wave (V j)*rest (b^j*x) := by
  have H := (scaled pb pc eq j).1
  have hw : shift c u j = weight c u j*‖c‖^j := (div_mul_cancel₀ _ (zpow_pos pc j).ne').symm
  have ht : (b⁻¹)^j*b^j = 1 := by rw [inv_zpow,inv_mul_cancel₀ (zpow_pos pb j).ne']
  have hs : ((τ:ℂ)*Complex.I)^2 = -((τ:ℂ)^2) := by rw [mul_pow,Complex.I_sq,mul_neg_one]
  rw [colTerm,hw,Response.term,drift,rest,← hs]
  simp only [Complex.ofReal_mul]
  have hi : ((b^j:ℝ):ℂ)*(((b⁻¹)^j:ℝ):ℂ) = 1 := by
    rw [mul_comm,← Complex.ofReal_mul,ht,Complex.ofReal_one]
  have hi' : ((l^j:ℝ):ℂ)*((‖c‖^j:ℝ):ℂ) = (((b⁻¹)^j:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,H]
  linear_combination
    (((2:ℝ):ℂ)*(Real.pi:ℂ)*Complex.I)*((weight c u j:ℝ):ℂ)*wave (V j)*(wave ↑(b^j*x)-1)*hi'
    + (((2:ℝ):ℂ)*(Real.pi:ℂ)*Complex.I)^2*((weight c u j:ℝ):ℂ)*wave (V j)*(x:ℂ)*hi

theorem linear_error (pb : 0 < b) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1)
    (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (j : ℤ) :
    ‖colTerm b l V x c u j - (x:ℂ)*drift V c u j‖ ≤ (2*τ^3)*b^j := by
  have p := tau_pos
  have pj := zpow_pos pb j
  have pp := zpow_pos (inv_pos.mpr pb) j
  have h := mul_nonneg pj.le hx.1
  have q := (rest_bound h).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have small : τ*(b^j*x) ≤ τ*b^j :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right pj.le hx.2) p.le
  rw [linear_identity pb pc eq,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    mul_one,wave_unit,mul_one,Complex.norm_real,Real.norm_of_nonneg p.le,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg pp.le]
  have h₁ := (mul_le_of_le_one_right p.le (abs_weight pc hu j))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ pp.le)
    (q.trans (mul_le_mul (mul_le_mul_of_nonneg_left small zero_le_two) small (by positivity)
    (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [inv_zpow]
  field_simp

end ComplexWeierstrass.Boundary

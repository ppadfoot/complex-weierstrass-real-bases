import ComplexWeierstrass.BoundaryDrift

/-! Geometric error bounds at both ends of a critical drift block. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def delta (b l : ℝ) (V : PhaseTorus) (c u : ℂ) (n : ℕ) (x : ℝ) (j : ℤ) :=
  Response.term b l (V + complexPhaseOrbit c (‖c‖^n • u)) x j - Response.term b l V x j

theorem delta_eq (b l : ℝ) (V : PhaseTorus) (c u : ℂ) (n : ℕ) (x : ℝ) (j : ℤ) :
    delta b l V c u n x j = Response.term b l V x j *
      (wave ↑(‖c‖^n * shift c u j)-1) := by
  have eq : complexPhaseOrbit c (‖c‖^n • u) j = ↑(‖c‖^n*Conjugate.shift c u j) := by
    change (↑(c^j*(‖c‖^n • u)).re : Angle) = _
    rw [mul_smul_comm,Complex.smul_re,smul_eq_mul];rfl
  rw [delta,Response.term,Response.term,Pi.add_apply,eq,wave_add]
  ring

theorem pos_error (pb : 0 < b) (pl : 0 < l) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1)
    (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ)
    {j : ℤ} (hj : 0 ≤ j) :
    ‖delta b l V c u n x j‖ ≤ ‖c‖^n * (2*τ)*bump b⁻¹ j := by
  have h := (shift_bound c u j).trans (mul_le_of_le_one_right (zpow_pos pc j).le hu)
  have m := major_term pb pl V hx j
  rw [major,if_pos hj] at m
  have w := wave_bound (‖c‖^n*shift c u j)
  rw [abs_mul,abs_of_pos (pow_pos pc _)] at w
  rw [delta_eq,norm_mul,bump,if_pos hj,← (scaled pb pc eq j).1]
  have pt := tau_pos
  exact (mul_le_mul m (w.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) pt.le))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem tail_error (pb : 0 < b) (pl : 0 < l) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1)
    (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (u : ℂ) (n : ℕ)
    {j : ℤ} (hj : j < -(n:ℤ)) :
    ‖delta b l V c u n x j‖ ≤ ‖c‖^n * (2*τ)*bump ‖c‖ (j+n) := by
  have m (W : PhaseTorus) := major_term pb pl W hx j
  rw [delta]
  refine ((norm_sub_le ..).trans (add_le_add (m _) (m _))).trans_eq ?_
  rw [major,if_neg (by omega),(scaled pb pc eq j).2,bump,if_neg (by omega),
    neg_add,zpow_add₀ pc.ne',zpow_neg ‖c‖ (n:ℤ),zpow_natCast]
  field_simp
  ring

theorem middle_error (pb : 0 < b) (pl : 0 < l) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1)
    (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ)
    {j : ℤ} (hj : -(n:ℤ) ≤ j) (hn : j < 0) :
    ‖delta b l V c u n x j - ((‖c‖^n:ℝ):ℂ)*((x:ℂ)*drift V c u j)‖ ≤
      ‖c‖^n * (2*τ^3) * (bump b⁻¹ j + bump ‖c‖ (j+n)) := by
  have pt := tau_pos
  have h := (shift_bound c u j).trans (mul_le_of_le_one_right (zpow_pos pc j).le hu)
  have pn := pow_pos pc n
  have pj := zpow_pos pc j
  have a : τ*|‖c‖^n*shift c u j| ≤ τ*(‖c‖^n*‖c‖^j) := by
    rw [abs_mul,abs_of_pos pn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h pn.le) pt.le
  have h₁ : ‖delta b l V c u n x j - ((‖c‖^n:ℝ):ℂ)*colTerm b l V x c u j‖ ≤
      ‖c‖^n * (2*τ^3) * bump ‖c‖ (j+n) := by
    have m := major_term pb pl V hx j
    rw [major,if_neg (not_le.mpr hn),(scaled pb pc eq j).2,zpow_neg] at m
    rw [delta,error_identity,norm_mul,bump,if_pos (by omega),zpow_add₀ pc.ne',zpow_natCast]
    have w := (rest_abs _).trans (mul_le_mul (mul_le_mul_of_nonneg_left a zero_le_two)
      ((min_le_right _ _).trans a) (by positivity) (by positivity))
    refine (mul_le_mul m w (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h₂ := mul_le_mul_of_nonneg_left (linear_error pb pc eq V hx hu j) pn.le
  rw [mul_add,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((‖c‖^n:ℝ):ℂ)*colTerm b l V x c u j) _).trans
    (add_le_add h₁ ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg pn.le,bump,if_neg (not_le.mpr hn),
    inv_zpow,zpow_neg,inv_inv,mul_assoc]
  exact h₂

end ComplexWeierstrass.Boundary

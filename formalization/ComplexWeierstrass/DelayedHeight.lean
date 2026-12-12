import ComplexWeierstrass.PastTaylor

/-! The derivative shear models the actual delayed perturbation on the entire
unit interval. No choice of a generic phase or time is required. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer
open scoped ENNReal Topology

variable {b l : ℝ}

theorem shift_apply (V : PhaseTorus) (n : ℕ) (j : ℤ) :
    (phaseShift^[n] V) j = V (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (phaseShift^[n] V) (j+1) = _
    rw [ih]
    congr 1
    omega

theorem shift_delay (hb : b ≠ 0) (U : PhaseTorus) (n : ℕ) (z : group b) :
    phaseShift^[n] (U+z.val) = phaseShift^[n] U + (delay hb n z).val := by
  funext j
  rw [Pi.add_apply,shift_apply,shift_apply]
  rfl

theorem pullback (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (U : PhaseTorus) (n : ℕ) (x : ℝ) :
    planar b l (phaseShift^[n] U) x = l⁻¹^n • planar b l U (b⁻¹^n*x) := by
  have hp := zero_lt_one.trans hb
  have h := (inv_pos.mpr hp).trans hl
  rw [Return.iterated_zoom hb hl hl' U n,← mul_assoc,inv_pow,inv_pow,
    mul_inv_cancel₀ (pow_pos hp n).ne',one_mul,smul_smul,inv_mul_cancel₀ (pow_pos h n).ne',one_smul]

theorem delayed_error (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (U : PhaseTorus) (n : ℕ) (z : group b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let V := phaseShift^[n] U
    let q := (b*l)⁻¹
    ‖planar b l (V+(delay (zero_lt_one.trans hb).ne' n z).val) x - planar b l V x -
      q^n • (x • vector b l U 0 z)‖ ≤ q^n * (curvature q * b⁻¹^n) := by
  intro V q
  have hp := inv_pos.mpr (zero_lt_one.trans hb)
  have hl₀ := hp.trans hl
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₀)
  have hc : 0 ≤ curvature q := by unfold curvature speed q;positivity
  have he : q^n = l⁻¹^n * b⁻¹^n := by unfold q;rw [mul_inv_rev,mul_pow]
  have hx' := mul_nonneg (pow_pos hp n).le hx.1
  unfold V
  rw [← shift_delay,pullback hb hl hl',pullback hb hl hl',he,
    mul_smul,← smul_sub,← smul_sub,smul_smul (b⁻¹^n) x,norm_smul,
    Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr hl₀) n)]
  refine (mul_le_mul_of_nonneg_left (taylor hb hl hl' U z hx')
    (pow_pos (inv_pos.mpr hl₀) n).le).trans ?_
  have h := mul_le_of_le_one_right (pow_pos hp n).le hx.2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx' h 2) hc) (pow_pos (inv_pos.mpr hl₀) n).le).trans_eq ?_
  ring

end ComplexWeierstrass.Past

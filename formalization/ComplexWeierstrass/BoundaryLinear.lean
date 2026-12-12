import ComplexWeierstrass.BoundaryShear
import ComplexWeierstrass.ResponseCompare

/-! Separation of the time coordinate and comparison with the frozen shear. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {V : PhaseTorus} {Z : Plane} {d D r s : ℝ} {act : Param → PhaseTorus}

def line (Z : Plane) (x : ℝ) : Columns := (x • Z,0)
theorem line_meas (Z : Plane) : Measurable (line Z) := by unfold line;fun_prop

theorem line_close (pd : 0 < d) (lo : d ≤ ‖Z‖) {z : Columns} {x y : ℝ}
    (hx : line Z x ∈ ball z (d*s)) (hy : line Z y ∈ ball z (d*s)) :
    y ∈ Icc (x-2*s) (x+2*s) := by
  have H := (dist_triangle_right _ _ _).trans
    (add_le_add (mem_ball.mp hy).le (mem_ball.mp hx).le)
  have h : dist (y • Z) (x • Z) ≤ d*s+d*s := (le_max_left _ _).trans H
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs] at h
  have q : |y-x| ≤ 2*s := (mul_le_mul_iff_left₀ pd).mp
    ((mul_le_mul_of_nonneg_left lo (abs_nonneg (y-x))).trans (h.trans_eq (by ring)))
  rw [abs_le] at q
  exact ⟨by linarith,by linarith⟩

theorem shear_size (hs : 0 < s) (hr : r ≤ 1) (hi : ‖Z‖ ≤ D)
    (H : ShearAt b l V Z act s (r/8)) {p : Param} (hp : ‖p‖ ≤ 2)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    dist (planar b l (V + act p) x) (planar b l V x) ≤ s*(2*D+1) := by
  have H₁ : ‖x • Z‖ ≤ D := by
    rw [norm_smul,Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hi
  refine (dist_triangle _ (planar b l V x + s • (p.1 • (x • Z))) _).trans ?_
  rw [dist_eq_norm (_ + _) (planar b l V x),add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hs.le,norm_smul]
  have h := mul_le_mul ((norm_fst_le p).trans hp) H₁ (norm_nonneg _) zero_le_two
  refine (add_le_add (H p hp x hx) (mul_le_mul_of_nonneg_left h hs.le)).trans ?_
  rw [← mul_add];exact mul_le_mul_of_nonneg_left (by linarith) hs.le

theorem frozen (hb : 1 < b) (pl : 0 < l) {m : ℕ} (hi : ‖Z‖ ≤ D)
    (H : ShearAt b l V Z act (l^m) (r/8)) (small : 2*D*(b^m)⁻¹ ≤ r/8)
    {p : Param} (hp : ‖p‖ ≤ 2)
    {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0:ℝ) 1) (hu : pointAt b m z ∈ Icc (0:ℝ) 1) :
    dist (planar b l (V+act p) (pointAt b m z))
      (l^m • output p (model (line Z) (valueAt b l V m) z)) ≤ l^m*(r/4) := by
  have pn := pow_pos pl m
  have h := pointAt_dist (zero_lt_one.trans hb) m (z:=z) hz
  have hd := (norm_nonneg _).trans hi
  simp only [model,output,valueAt,move,line,smul_zero,add_zero,smul_add,smul_inv_smul₀ pn.ne']
  refine (dist_triangle _ (planar b l V (pointAt b m z) +
    l^m • (p.1 • (pointAt b m z • Z))) _).trans ?_
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg pn.le,dist_smul₀,
    dist_eq_norm (_ • Z) (_ • Z),← sub_smul,norm_smul,← dist_eq_norm]
  have hh := mul_le_mul ((norm_fst_le p).trans hp) (mul_le_mul h hi
    (norm_nonneg _) (by have := zero_lt_one.trans hb;positivity)) (by positivity) zero_le_two
  have h' := hh.trans ((show 2*((b^m)⁻¹*D) = 2*D*(b^m)⁻¹ by ring).trans_le small)
  exact (add_le_add (H p hp _ hu) (mul_le_mul_of_nonneg_left h' pn.le)).trans_eq (by ring)

end ComplexWeierstrass.Boundary

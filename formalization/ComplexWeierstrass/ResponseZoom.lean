import ComplexWeierstrass.ResponsePower
import ComplexWeierstrass.ResponseSamples
import ComplexWeierstrass.ResponseSelection

/-! Approximation on a time interval with the columns frozen at its left endpoint. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return Slicing

def pointAt (b : ℝ) (n : ℕ) (z : ℝ × ℝ) := z.1 + (b^n)⁻¹*z.2
def valueAt (b l : ℝ) (V : PhaseTorus) (n : ℕ) (z : ℝ × ℝ) :=
  (l^n)⁻¹ • planar b l V (pointAt b n z)

theorem pointAt_meas (b : ℝ) (n : ℕ) : Measurable (pointAt b n) := by
  unfold pointAt;fun_prop

theorem valueAt_meas (b l : ℝ) (V : PhaseTorus) (n : ℕ) : Measurable (valueAt b l V n) :=
  (measurable_const (a:=(l^n)⁻¹)).smul ((measurable_planar b l V).comp (pointAt_meas b n))

theorem valueAt_zoom (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) (x u : ℝ) :
    valueAt b l V n (x,u) =
    (l^n)⁻¹ • planar b l V x + planar b l (phaseShift^[n] (V+phaseOrbit b x)) u := by
  have pb := zero_lt_one.trans hb
  have pl := (inv_pos.mpr pb).trans hl
  have h := planar_recenter hb hl hl' V x ((b^n)⁻¹*u)
  rw [iterated_zoom hb hl hl' (V+_) n, mul_inv_cancel_left₀ (pow_pos pb n).ne'] at h
  rw [valueAt,pointAt,← sub_eq_iff_eq_add',← smul_sub,← h,inv_smul_smul₀ (pow_pos pl n).ne']

theorem pointAt_dist (hb : 0 < b) (n : ℕ) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0:ℝ) 1) :
    dist (pointAt b n z) z.1 ≤ (b^n)⁻¹ := by
  rw [Real.dist_eq,pointAt,add_sub_cancel_left,abs_of_nonneg
    (mul_nonneg (by positivity) hz.1)]
  exact mul_le_of_le_one_right (by positivity) hz.2

theorem params_bound : ∀ᵐ p ∂directions, ‖p‖ ≤ 2 := by
  filter_upwards [params_mem] with p hp
  rw [Prod.norm_def,Real.norm_of_nonneg (zero_le_one.trans hp.1.1),
    Real.norm_of_nonneg (zero_le_one.trans hp.2.1)]
  exact max_le hp.1.2 hp.2.2

theorem move_bound (D : Columns) {p : Param} (hp : ‖p‖ ≤ 2) :
    ‖move D p‖ ≤ 4*‖D‖ := by
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  have h1 := mul_le_mul ((norm_fst_le p).trans hp) (norm_fst_le D) (norm_nonneg _) zero_le_two
  have h2 := mul_le_mul ((norm_snd_le p).trans hp) (norm_snd_le D) (norm_nonneg _) zero_le_two
  linarith

theorem move_dist (D E : Columns) {p : Param} (hp : ‖p‖ ≤ 2) :
    dist (move D p) (move E p) ≤ 4*dist D E := by
  rw [dist_eq_norm,dist_eq_norm,show move D p - move E p = move (D-E) p by
    simp only [move,Prod.fst_sub,Prod.snd_sub,smul_sub];abel]
  exact move_bound _ hp

def vary (V : PhaseTorus) (c : ℂ) (s : ℝ) (p : Param) :=
  V+complexPhaseOrbit c (s • join p)

theorem approximation (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ (V : PhaseTorus) (n : ℕ) (p : Param), ‖p‖ ≤ 2 →
    ∀ z : ℝ × ℝ, z.2 ∈ Icc (0:ℝ) 1 → pointAt b n z ∈ Icc (0:ℝ) 1 →
      dist (planar b l (vary V c (l^n) p) (pointAt b n z))
        (l^n • output p (model (columns b l V c) (valueAt b l V n) z)) ≤ l^n*(C*q^n) := by
  obtain ⟨θ,K,pt,pk,hk⟩ := power_error hb hl hl' hs hs'
  have pb := zero_lt_one.trans hb
  have pl := (inv_pos.mpr pb).trans hl
  obtain ⟨J,pj,hj⟩ := columns_scale hb pl hs hs'
  let q := max (l^θ) (l*‖c‖)
  refine ⟨K+4*J,q,by positivity,lt_max_of_lt_left (Real.rpow_pos_of_pos pl θ),
    max_lt (Real.rpow_lt_one pl.le hl' pt) hs',?_⟩
  intro V n p hp z hz hx
  have pn := pow_pos pl n
  let x := pointAt b n z
  let D := columns b l V c
  have a := hk _ pn V x hx p hp
  rw [← Real.rpow_pow_comm pl.le] at a
  have m := (move_dist (D x) (D z.1) hp).trans
    (mul_le_mul_of_nonneg_left (hj V n x z.1 (pointAt_dist pb n hz)) (by norm_num))
  have b1 := pow_le_pow_left₀ (Real.rpow_pos_of_pos pl θ).le (le_max_left (l^θ) (l*‖c‖)) n
  have b2 := pow_le_pow_left₀ ((inv_pos.mpr pb).trans hs).le (le_max_right (l^θ) (l*‖c‖)) n
  simp only [model,output,valueAt,smul_add,smul_inv_smul₀ pn.ne']
  refine (dist_triangle _ (planar b l V x+l^n • move (D x) p) _).trans ?_
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg pn.le]
  refine (add_le_add a (mul_le_mul_of_nonneg_left m pn.le)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ pn.le
  unfold q
  nlinarith [mul_le_mul_of_nonneg_left b1 pk.le,mul_le_mul_of_nonneg_left b2 pj.le]

end ComplexWeierstrass.Response

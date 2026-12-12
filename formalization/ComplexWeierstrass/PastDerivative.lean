import ComplexWeierstrass.PastCosets
import ComplexWeierstrass.StripMeasures
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The projected derivative is the slope series up to translation and a factor 2π. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass MeasureTheory Set Pair Transfer
open scoped ENNReal Topology

variable {b l : ℝ}

def representative (V : PhaseTorus) (j : ℤ) := (AddCircle.equivIco 1 0 (V j) : ℝ)

def negative (b l : ℝ) (V : PhaseTorus) (x : ℝ) :=
  ∑' i : ℕ, incrementTerm b l (representative V) x (Int.negSucc i)

theorem cancel_future (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (z : group b) (x : ℝ) :
    circleIncrement b l (V + z.val) x - circleIncrement b l V x =
      negative b l (V + z.val) x - negative b l V x := by
  let future (U : PhaseTorus) := ∑' i : ℕ, incrementTerm b l (representative U) x i
  have spl (U : PhaseTorus) : circleIncrement b l U x = future U + negative b l U x := by
    have hs := summable_incrementTerm hb hl hl' (representative U) x
    exact tsum_of_nat_of_neg_add_one (hs.comp_injective Int.ofNat_injective)
      (hs.comp_injective (show Function.Injective (fun k : ℕ => -((k:ℤ)+1)) by
        intro i j h; change -(↑i+1:ℤ) = -(↑j+1:ℤ) at h;omega))
  have eq : future (V+z.val) = future V := by
    apply tsum_congr
    intro i
    unfold incrementTerm representative
    rw [Pi.add_apply,z.property.2 i (by omega), add_zero]
  rw [spl,spl,eq,add_sub_add_left_eq_sub]

def angles (b : ℝ) (V : PhaseTorus) (x : ℝ) (i : ℕ) : Angle :=
  V (Int.negSucc i) + ↑(b^(Int.negSucc i)*x+1/4 : ℝ)

theorem negative_term (V : PhaseTorus) (z : group b) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun y => incrementTerm b l (representative (V+z.val)) y (Int.negSucc i))
      (2*Real.pi * ((b*l)⁻¹^(i+1) * form (angles b V x) i z)) x := by
  let j := Int.negSucc i
  let t := representative (V+z.val) j
  have eq : form (angles b V x) i z = -Real.sin (2*Real.pi*(t+b^j*x)) := by
    have e : angles b V x i + χ b i z = (↑(t+b^j*x+1/4 : ℝ) : Angle) := by
      have et : (↑t : Angle) = V j + z.val j := AddCircle.coe_equivIco
      change V j + (↑(b^j*x+1/4 : ℝ) : Angle) + z.val j = _
      simp only [AddCircle.coe_add,et]
      abel
    unfold form
    rw [e,harmonicCos_coe,show 2*Real.pi*(t+b^j*x+1/4) =
      2*Real.pi*(t+b^j*x)+Real.pi/2 by ring,Real.cos_add_pi_div_two]
  have ep : (b*l)⁻¹^(i+1) = b^j*l^j := by
    rw [inv_pow,← zpow_natCast,← zpow_neg,mul_zpow]
    rw [show -((↑(i+1 : ℕ)):ℤ) = j by unfold j;omega]
  have H := (((((hasDerivAt_id' x).const_mul (b^j)).const_add t).const_mul
    (2*Real.pi)).cos.sub_const (Real.cos (2*Real.pi*t))).const_mul (l^j)
  rw [eq,ep]
  convert H using 1 <;> first | rfl | ring

theorem negative_deriv (hb : 1 < b) (hl : b⁻¹ < l) (V : PhaseTorus) (z : group b) (x : ℝ) :
    HasDerivAt (negative b l (V+z.val)) (2*Real.pi * slope (b*l)⁻¹ (angles b V x) z) x := by
  have hb' := zero_lt_one.trans hb
  have hq := (inv_lt_iff_one_lt_mul₀' hb').mp hl
  have pos := inv_pos.mpr (zero_lt_one.trans hq)
  have summ := weights pos (inv_lt_one_of_one_lt₀ hq)
  unfold slope negative
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum (summ.mul_left (2*Real.pi)) (negative_term V z (l:=l)) ?_
    (y₀ := (0:ℝ)) ?_ x
  · intro i y
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact mul_le_mul_of_nonneg_left (term_bound pos _ i z) (by positivity)
  · simp [incrementTerm]

def changeInHeight (b l : ℝ) (V : PhaseTorus) (a c : ℝ) (z : group b) (x : ℝ) :=
  (frame a c (planar b l (V+z.val) x)).2 - (frame a c (planar b l V x)).2

theorem projected_deriv (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (x : ℝ) {a c : ℝ} (h : a^2+c^2=1) :
    ∃ τ : ℕ → Angle, ∀ z : group b, HasDerivAt (changeInHeight b l V a c z)
      (2*Real.pi * (slope (b*l)⁻¹ τ z - slope (b*l)⁻¹ τ (0 : group b))) x := by
  obtain ⟨t,ht⟩ := planar_rotation hb hl hl' h
  refine ⟨angles b (rotate V t) x, fun z => ?_⟩
  have eq : changeInHeight b l V a c z =
      fun y => negative b l (rotate V t + z.val) y - negative b l (rotate V t) y := by
    funext y
    rw [changeInHeight,ht,ht,show rotate (V+z.val) t = rotate V t + z.val by
      unfold rotate;abel,cancel_future hb hl hl']
  rw [eq,mul_sub]
  have H := negative_deriv hb hl (l:=l) (rotate V t) (0 : group b) x
  rw [show (0 : group b).val = (0 : PhaseTorus) from rfl,add_zero] at H
  exact (negative_deriv hb hl (rotate V t) z x).sub H

/-- For every unit direction, the derivative of the corresponding planar
perturbation satisfies the same bounds on each fibre of the revealed past.
The centre in the lower bound is arbitrary, so the bound holds at the
conditional mean as well. -/
theorem projected_covariance (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (V : PhaseTorus) (x : ℝ)
    {a c : ℝ} (h : a^2+c^2=1) (n : ℕ) (u : group b) :
    let q := (b*l)⁻¹
    let D (z : group b) := deriv (changeInHeight b l V a c
      (u + delay (zero_lt_one.trans hb).ne' n z)) x
    Continuous D ∧ (∀ y : ℝ, (q^n)^2 * ((2*Real.pi)^2 * (q^(E.P.natDegree+1))^2/2)
      ≤ ∫ z, (D z-y)^2 ∂law b) ∧
    ∀ z w : group b, |D z-D w| ≤ q^n * (4*Real.pi*q/(1-q)) := by
  intro q D
  have hb' := zero_lt_one.trans hb
  have hq := (inv_lt_iff_one_lt_mul₀' hb').mp hl
  have pos : 0 < q := inv_pos.mpr (zero_lt_one.trans hq)
  have small : q < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨τ,hτ⟩ := projected_deriv hb hl hl' V x h
  let L (z : group b) := slope q τ (u+delay hb'.ne' n z)
  let t := slope q τ (0 : group b)
  have eq (z : group b) : D z = 2*Real.pi*(L z - t) := (hτ _).deriv
  refine ⟨?_,fun y => ?_,fun z w => ?_⟩
  · rw [funext eq]
    exact continuous_const.mul (((slope_cont pos small τ).comp
      (continuous_const.add (delay_cont hb'.ne' n))).sub continuous_const)
  · have H := covariance hb'.ne' E hp pos small τ n u (t+y/(2*Real.pi))
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left H
      (sq_nonneg (2*Real.pi))) (le_of_eq ?_))
    · ring
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [eq,← mul_pow]
    change (2*Real.pi*(L z-(t+y/(2*Real.pi))))^2 = _
    congr 1
    field_simp
    ring
  · rw [eq,eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
      abs_of_pos (by positivity : 0 < 2*Real.pi)]
    refine (mul_le_mul_of_nonneg_left (diameter hb'.ne' pos small τ n u z w)
      (by positivity : 0 ≤ 2*Real.pi)).trans_eq ?_
    ring

end ComplexWeierstrass.Past

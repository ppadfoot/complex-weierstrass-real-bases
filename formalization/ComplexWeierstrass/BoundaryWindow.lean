import ComplexWeierstrass.BoundaryTime

/-! A relative small-time estimate with a fixed weighted reference measure. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return

variable {V : PhaseTorus} {N m : ℕ} {A x p : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

def refLaw (b l : ℝ) (V : PhaseTorus) := (time 1 0).map (planar b l V)
instance (b l : ℝ) (V : PhaseTorus) : IsFiniteMeasure (refLaw b l V) := by
  let _ := time_finite le_rfl 0
  unfold refLaw;infer_instance

theorem inner_mass {S : Set ℝ} (ms : MeasurableSet S) {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    volume.real (S ∩ Icc (x-2*a⁻¹) (x+2*a⁻¹)) ≤ 5*(time a x).real S := by
  let T := S ∩ Icc (x-2*a⁻¹) (x+2*a⁻¹)
  have mt : MeasurableSet T := ms.inter measurableSet_Icc
  have fin : volume T < ⊤ := (measure_mono inter_subset_right).trans_lt isCompact_Icc.measure_lt_top
  have hp := zero_lt_one.trans_le ha
  have h : volume.real T = ∫ y, T.indicator (fun _ => (1:ℝ)) y := by
    rw [integral_indicator mt,setIntegral_const,smul_eq_mul,mul_one]
  rw [h,time_apply _ _ ms,← integral_const_mul]
  apply integral_mono ((integrableOn_const fin.ne (C:=(1:ℝ))).integrable_indicator mt)
    (((weight_int ha x).indicator ms).const_mul _)
  intro y
  change T.indicator (fun _ => (1:ℝ)) y ≤ 5*S.indicator (Return.weight a x) y
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy,indicator_of_mem hy.1]
    have h₁ : |a*(y-x)| ≤ 2 := by
      have hh := hy.2
      have ee : a*(2*a⁻¹) = 2 := by field_simp
      rw [abs_le]
      constructor <;> nlinarith [hh.1,hh.2]
    rw [Return.weight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (a*(y-x)),abs_nonneg (a*(y-x))]
  · rw [indicator_of_notMem hy]
    exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => (weight_pos ..).le) _)

theorem weighted_rel (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hm : N ≤ m) (test : prefixInfo b l N m V < N*A) :
    (time (b^N) 0).real (hit b l V (l^m)) ≤
      target (Real.log b-A) N * (time 1 0).real (hit b l V (l^m)) := by
  have pb := zero_lt_one.trans hb
  have pl := (inv_pos.mpr pb).trans hl
  have h₁ := mass_positive hb hl hl' (pow_pos pl (m-N)) (phaseShift^[N] V)
  have h₂ := mass_positive hb hl hl' (pow_pos pl m) V
  rw [prefix_identity hb hl hl' V hm,← Real.log_div h₁.ne' h₂.ne',
    Real.log_lt_iff_lt_exp (div_pos h₁ h₂),div_lt_iff₀ h₂,iter_mass hb hl hl',← pow_add,
    Nat.add_sub_of_le hm] at test
  apply (mul_le_mul_iff_right₀ (pow_pos pb N)).mp
  refine test.le.trans_eq ?_
  rw [← mul_assoc, target,← mul_pow,neg_sub,Real.exp_sub,Real.exp_log pb,mul_div_cancel₀ _ pb.ne',
    Real.exp_nat_mul]
  rfl

theorem window_estimate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hm : N ≤ m) (hx : x ∈ Icc (0:ℝ) 1)
    (test : prefixInfo b l N m (V+phaseOrbit b x) < N*A) :
    volume.real (band (planar b l V) x (l^m) ∩ Icc (x-2*(b^N)⁻¹) (x+2*(b^N)⁻¹)) ≤
      (5*Real.exp 2*target (Real.log b-A) N) *
        (refLaw b l V).real (closedBall (planar b l V x) (l^m)) := by
  have h := weighted_rel hb hl hl' hm test
  rw [recentered_mass hb hl hl',recentered_mass hb hl hl'] at h
  have mS := band_meas (measurable_planar b l V) x (l^m)
  have h₁ := inner_mass mS (one_le_pow₀ (n:=N) hb.le) x
  have h₂ := distort le_rfl x 0 mS
  have h₃ : slack 1 x 0 ≤ 2 := by
    rw [slack,sub_zero,one_mul,abs_of_nonneg hx.1]
    nlinarith [hx.1,hx.2]
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₃) measureReal_nonneg)
  have ht : 0 ≤ target (Real.log b-A) N := by unfold target;positivity
  rw [refLaw,Measure.real_def,Measure.real_def,Measure.map_apply (measurable_planar ..) measurableSet_closedBall]
  refine h₁.trans ((mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left h₄ ht)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_)
  simp only [Return.band,Measure.real_def]
  ring

end ComplexWeierstrass.Boundary

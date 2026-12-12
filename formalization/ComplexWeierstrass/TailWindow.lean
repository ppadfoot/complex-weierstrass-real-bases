import ComplexWeierstrass.ErgodicStationary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A positive integrable time window. Dilation changes this window by
a bounded factor, so the information increments have a constant envelope. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer
open scoped ENNReal Topology

def weight (a x y : ℝ) := (1+(a*(y-x))^2)⁻¹

theorem weight_pos (a x y : ℝ) : 0 < weight a x y := by unfold weight;positivity

theorem weight_cont (a x : ℝ) : Continuous (weight a x) := by
  unfold weight
  apply Continuous.inv₀ (by fun_prop)
  exact fun _ => by positivity

variable {a b l r : ℝ}

theorem weight_int (ha : 1 ≤ a) (x : ℝ) : Integrable (weight a x) := by
  refine (integrable_inv_one_add_sq.comp_sub_right x).mono'
    (weight_cont a x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (weight_pos ..),weight,mul_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha)) _)

def time (a x : ℝ) := volume.withDensity fun y => ENNReal.ofReal (weight a x y)

theorem time_finite (ha : 1 ≤ a) (x : ℝ) : IsFiniteMeasure (time a x) := by
  constructor
  rw [time,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (weight_int ha x).hasFiniteIntegral.trans_eq' (by
    simp only [Real.enorm_eq_ofReal (weight_pos a x _).le])

theorem time_equiv (a x : ℝ) : (volume : Measure ℝ) ≪ time a x :=
  withDensity_absolutelyContinuous' (weight_cont a x).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (weight_pos a x y)).ne')

theorem time_apply (a x : ℝ) {S : Set ℝ} (mS : MeasurableSet S) :
    (time a x).real S = ∫ y, S.indicator (weight a x) y := by
  rw [integral_indicator mS,Measure.real_def,time,withDensity_apply _ mS]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (weight_pos a x y).le)
    (weight_cont a x).aestronglyMeasurable).symm

theorem weight_squeeze (hb : 1 < b) (x y : ℝ) :
    weight b x y ≤ weight 1 x y ∧ weight 1 x y ≤ b^2 * weight b x y := by
  have hb' := zero_lt_one.trans hb
  have he := one_le_pow₀ (n:=2) hb.le
  unfold weight
  rw [one_mul,mul_pow]
  constructor
  · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) he) _)
  · field_simp;linarith

def slack (a x z : ℝ) := |a*(x-z)|+(a*(x-z))^2

theorem slack_nn (a x z : ℝ) : 0 ≤ slack a x z :=
  add_nonneg (abs_nonneg _) (sq_nonneg _)

theorem translate_weight (a x z y : ℝ) :
    weight a x y ≤ Real.exp (slack a x z) * weight a z y := by
  let u := a*(y-x)
  let v := a*(x-z)
  have he : a*(y-z) = u+v := by unfold u v;ring
  have h : 1+(u+v)^2 ≤ (slack a x z+1)*(1+u^2) := by
    change 1+(u+v)^2 ≤ (|v|+v^2+1)*(1+u^2)
    have hh := mul_le_mul_of_nonneg_left (sq_nonneg (|u|-1)) (abs_nonneg v)
    rw [sub_sq,sq_abs] at hh
    nlinarith only [hh,show u*v ≤ |u| * |v| by rw [← abs_mul];exact le_abs_self _,
      mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  unfold weight
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  change (1+u^2)⁻¹ ≤ _
  field_simp
  rwa [mul_comm (1+u^2)]

theorem distort (ha : 1 ≤ a) (x z : ℝ) {S : Set ℝ} (mS : MeasurableSet S) :
    (time a x).real S ≤ Real.exp (slack a x z) * (time a z).real S := by
  rw [time_apply a x mS,time_apply a z mS,← integral_const_mul]
  apply integral_mono ((weight_int ha x).indicator mS) (((weight_int ha z).indicator mS).const_mul _)
  intro y
  by_cases h : y ∈ S
  · simpa only [indicator_of_mem h] using translate_weight a x z y
  · simp [indicator_of_notMem h]

end ComplexWeierstrass.Return

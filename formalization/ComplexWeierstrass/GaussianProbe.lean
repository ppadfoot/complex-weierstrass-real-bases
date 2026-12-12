import ComplexWeierstrass.LocalFourier
import Mathlib.MeasureTheory.Integral.Pi

/-! A planar concentration estimate using only a local Gaussian envelope.
The frequency integral outside the validity ball uses the trivial bound. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

theorem sq_nonneg' (x : Plane) : 0 ≤ sq x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sq_smul (t : ℝ) (x : Plane) : sq (t • x) = t^2 * sq x := by
  simp [sq]; ring

theorem bell_zero (a : ℝ) (v : Plane) : bell a 0 v = Real.exp (-(a*sq v)) := by
  simp [bell,← Real.exp_add,sq];ring

theorem dot_smul (t : ℝ) (p v : Plane) : dot (t • p) v = dot p (t • v) := by
  simp [dot];ring

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {Z : X → Plane}

omit [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem trivial_bound (μ : Measure X) [IsProbabilityMeasure μ] (Z : X → Plane) (v : Plane) :
    ‖spectrum μ Z v‖ ≤ 1 := by
  simpa [spectrum] using norm_integral_le_of_norm_le_const (μ:=μ)
    (ae_of_all _ fun z => (norm_character (dot (Z z) v)).le)

def probe (r : ℝ) (u p : Plane) := Real.exp (-(sq (r⁻¹ • (p-u)))/2)

theorem probe_bound (h : Continuous Z) (r : ℝ) (u : Plane) :
    (∫ z, probe r u (Z z) ∂μ) ≤ ∫ v, ‖spectrum μ Z (r⁻¹ • v)‖ ∂gaussian := by
  let f (z : X) (v : Plane) := character (dot (r⁻¹ • (Z z-u)) v)
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    apply continuous_character.comp
    unfold dot
    fun_prop
  have hi : Integrable (Function.uncurry f) (μ.prod gaussian) :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_character _).le)
  have eq (z : X) : (probe r u (Z z) : ℂ) = ∫ v, f z v ∂gaussian :=
    (gaussian_character _).symm
  have e : ((∫ z, probe r u (Z z) ∂μ : ℝ) : ℂ) =
      ∫ v, ∫ z, f z v ∂μ ∂gaussian := by
    rw [← integral_complex_ofReal]
    simp_rw [eq]
    exact integral_integral_swap hi
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,e]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with v
  have he (z : X) : f z v =
      character (dot (Z z) (r⁻¹ • v)) * star (character (dot u (r⁻¹ • v))) := by
    unfold f
    rw [dot_smul,show dot (Z z-u) (r⁻¹ • v) = dot (Z z) (r⁻¹ • v) - dot u (r⁻¹ • v)
      by simp [dot];ring,character_sub]
    rfl
  simp_rw [he,integral_mul_const,norm_mul,norm_star,norm_character,mul_one]
  rfl

theorem gaussian_tail {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (F : Plane → ℝ) (h0 : ∀ v, 0 ≤ F v) (h1 : ∀ v, F v ≤ 1)
    (localBound : ∀ v, sq v ≤ 4/r^2 → F v ≤ bell (a/r^2) 0 v) :
    ∫ v, F v ∂gaussian ≤ (1/(2*a)+2)*r^2 := by
  have point (v : Plane) : bell (1/2) 0 v * F v ≤
      bell (a/r^2) 0 v + r^2 * bell (1/4) 0 v := by
    by_cases h : sq v ≤ 4/r^2
    · have he : bell (1/2) 0 v ≤ 1 := by
        rw [bell_zero,Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg' v))
      exact ((mul_le_of_le_one_left (h0 v) he).trans (localBound v h)).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (bell_pos ..).le))
    have hr' : 1 ≤ r^2 * Real.exp (1/4 * sq v) := by
      have hh := (div_lt_iff₀ (by positivity : 0 < r^2)).mp (lt_of_not_ge h)
      have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/4*sq v)) (sq_nonneg r)
      nlinarith
    refine ((mul_le_of_le_one_right (bell_pos ..).le (h1 v)).trans ?_).trans
      (le_add_of_nonneg_left (bell_pos ..).le)
    have hh := mul_le_mul_of_nonneg_right hr' (bell_pos (1/2) 0 v).le
    rw [one_mul,mul_assoc,bell_zero,← Real.exp_add,
      show 1/4*sq v + -(1/2*sq v) = -(1/4*sq v) by ring] at hh
    simpa only [bell_zero] using hh
  have ha' : 0 < a/r^2 := by positivity
  have h4 : 0 < (1:ℝ)/4 := by norm_num
  have hI := integrable_bell ha' 0
  have hJ := (integrable_bell h4 0).const_mul (r^2)
  rw [integral_gaussian_density]
  have hi := integral_mono_of_nonneg (μ:=(volume : Measure Plane))
    (ae_of_all _ fun v => mul_nonneg (bell_pos (1/2) 0 v).le (h0 v)) (hI.add hJ) (ae_of_all _ point)
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hI hJ,integral_const_mul,integral_bell ha',integral_bell h4]
  field_simp
  ring

end ComplexWeierstrass.Noise

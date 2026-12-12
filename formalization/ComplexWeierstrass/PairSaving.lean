import ComplexWeierstrass.PairProbe

/-! Separating pairs in the input and truncating the Fourier multiplier.
This gives a strict power improvement without a singular input integral. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof MeasureTheory Set Noise
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] {ω : Measure X} [IsProbabilityMeasure ω]
    {Z : X → Plane} {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B R β d T C : ℝ} {p : ℕ}

theorem cutoff {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hT : 0 < T) (p : ℕ) :
    x*y*m ≤ (1/T)*(x^2+y^2)/2 + T^p*m^p := by
  by_cases h : m ≤ 1/T
  · have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)
    have h' := mul_le_mul_of_nonneg_left (sq_nonneg (x-y)) (by positivity : 0 ≤ 1/T)
    linarith only [hh,h',show 0 ≤ T^p*m^p by positivity]
  · have hh : 1 ≤ T*m := by linarith [(div_lt_iff₀ hT).mp (lt_of_not_ge h)]
    refine (mul_le_one₀ (mul_le_one₀ hx' hy hy') hm hm').trans ?_
    rw [← mul_pow]
    exact (one_le_pow₀ hh).trans (le_add_of_nonneg_left (by positivity))

theorem integrable_spectrum (hZ : Continuous Z) (A : ℝ) (p : ℕ) :
    Integrable (fun v => ‖Noise.spectrum ω Z (A • v)‖^p) gaussian := by
  have hm : Measurable (fun v : Plane => Noise.spectrum ω Z (A • v)) := by
    have hc : Continuous (fun z : Plane × X => character (dot (Z z.2) (A • z.1))) := by
      apply continuous_character.comp
      unfold dot;fun_prop
    exact (hc.stronglyMeasurable.integral_prod_right' (ν:=ω)).measurable
  refine (integrable_const (1:ℝ)).mono' (hm.norm.pow_const p).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (norm_nonneg _) (trivial_bound _ _ _)

theorem near_estimate (hZ : Continuous Z) (hR : 0 < R) (h : bound μ R B)
    (k : bound ν R B) (d : ℝ) :
    pair ω Z μ ν d R ≤ Real.exp 1 * Real.pi * B := by
  have hi := integrable_energy μ R
  have hj := integrable_energy ν R
  refine (pair_bound hZ d R).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    ((hi.add hj).div_const 2) (ae_of_all _ fun v => ?_)).trans ?_
  · simp only [Pi.add_apply]
    apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (trivial_bound _ _ _)).trans
    nlinarith [sq_nonneg (‖Weierstrass.StripProof.fourier μ (R • v)‖ -
      ‖Weierstrass.StripProof.fourier ν (R • v)‖)]
  · simp only [Pi.add_apply]
    rw [integral_div,integral_add hi hj]
    linarith only [average_energy hR h,average_energy hR k]

theorem far_estimate (hZ : Continuous Z) (hR : 0 < R)
    (h : bound μ R B) (k : bound ν R B) (hT : 0 < T)
    (H : (∫ v, ‖Noise.spectrum ω Z ((|d| * R) • v)‖^p ∂gaussian) ≤ C) :
    pair ω Z μ ν d R ≤ (1/T)*(Real.exp 1 * Real.pi * B) + T^p*C := by
  have hi := integrable_energy μ R
  have hj := integrable_energy ν R
  have hc := integrable_spectrum (ω:=ω) hZ (|d| * R) p
  have h1 := ((hi.add hj).const_mul (1/T)).div_const 2
  have h2 := hc.const_mul (T^p)
  refine (pair_bound hZ d R).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (h1.add h2) (ae_of_all _ fun v => ?_)).trans ?_
  · exact cutoff (norm_nonneg _) (norm_nonneg _) ((fourier_bound μ _).trans h.1)
      ((fourier_bound ν _).trans k.1) (norm_nonneg _) (trivial_bound _ _ _) hT p
  · rw [integral_add' h1 h2]
    simp only [Pi.add_apply,integral_div,integral_const_mul,integral_add hi hj]
    apply add_le_add _ (mul_le_mul_of_nonneg_left H (by positivity))
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [average_energy hR h,average_energy hR k]

end ComplexWeierstrass.Shear

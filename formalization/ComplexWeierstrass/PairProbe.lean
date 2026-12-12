import ComplexWeierstrass.GaussianMoment

/-! Average collision of two fibres of a shear. The law of the slope
need not be absolutely continuous. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass Weierstrass.StripProof MeasureTheory Set Noise
open scoped ENNReal Topology ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {ω : Measure X} [IsProbabilityMeasure ω]
    {Z : X → Plane} {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def shifted (Z : X → Plane) (d : ℝ) (p : X × Plane × Plane) :=
  p.2.1-p.2.2+d • Z p.1

theorem product (Z : X → Plane) (d R : ℝ) (v : Plane) :
    ‖spectrum (ω.prod (μ.prod ν)) (shifted Z d) (R • v)‖ =
      ‖Weierstrass.StripProof.fourier μ (R • v)‖ *
      ‖Weierstrass.StripProof.fourier ν (R • v)‖ * ‖spectrum ω Z ((|d| * R) • v)‖ := by
  let f (z : X) := character (dot (Z z) ((d*R) • v))
  let g (y : Plane) := character (dot y (R • v))
  have eq (p : X × Plane × Plane) : character (dot (shifted Z d p) (R • v)) =
      f p.1 * (g p.2.1 * conj (g p.2.2)) := by
    unfold f g
    rw [← character_sub,← character_add]
    congr 1
    simp [shifted,dot];ring
  have he : ‖spectrum ω Z ((d*R) • v)‖ = ‖spectrum ω Z ((|d| * R) • v)‖ := by
    rcases le_total 0 d with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,neg_smul,spectrum_neg]
  unfold Noise.spectrum
  simp_rw [eq]
  rw [integral_prod_mul f (fun p : Plane × Plane => g p.1 * conj (g p.2)),
    integral_prod_mul g (fun y => conj (g y)),integral_conj,norm_mul,norm_mul,
    Complex.norm_conj,mul_comm]
  exact congrArg (_ * ·) he

def pair (ω : Measure X) (Z : X → Plane) (μ ν : Measure Plane) (d R : ℝ) :=
  ∫ p, probe R⁻¹ 0 (shifted Z d p) ∂ω.prod (μ.prod ν)

variable [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem pair_bound (hZ : Continuous Z) (d R : ℝ) :
    pair ω Z μ ν d R ≤
    ∫ v, ‖Weierstrass.StripProof.fourier μ (R • v)‖ *
      ‖Weierstrass.StripProof.fourier ν (R • v)‖ *
      ‖spectrum ω Z ((|d| * R) • v)‖ ∂gaussian := by
  have hc : Continuous (shifted Z d) :=
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).add
      ((continuous_const (y:=d)).smul (hZ.comp continuous_fst))
  simpa only [pair,inv_inv,product] using
    (probe_bound (μ:=ω.prod (μ.prod ν)) hc R⁻¹ 0)

def bound (μ : Measure Plane) (R B : ℝ) :=
  μ.real univ ≤ 1 ∧ ∀ z, μ.real (box z R⁻¹) ≤ B

theorem average_energy {B R : ℝ} (hR : 0 < R) (h : bound μ R B) :
    ∫ v, ‖Weierstrass.StripProof.fourier μ (R • v)‖^2 ∂gaussian ≤
      Real.exp 1 * Real.pi * B := by
  have hb : 0 ≤ B := measureReal_nonneg.trans (h.2 0)
  have he := physical_gaussian_energy μ hR h.2 0
  simp only [zero_add] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) h.1)

theorem integrable_energy (μ : Measure Plane) [IsFiniteMeasure μ] (R : ℝ) :
    Integrable (fun v => ‖Weierstrass.StripProof.fourier μ (R • v)‖^2) gaussian := by
  have hm : Measurable (fun v : Plane => R • v) := by fun_prop
  refine (integrable_const (μ.real univ ^ 2)).mono'
    (((measurable_fourier μ).comp hm).norm.pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (fourier_bound μ _) _

theorem pair_energy {B R : ℝ} (hR : 0 < R) (h : bound μ R B) (k : bound ν R B) :
    ∫ v, ‖Weierstrass.StripProof.fourier μ (R • v)‖ *
      ‖Weierstrass.StripProof.fourier ν (R • v)‖ ∂gaussian ≤ Real.exp 1 * Real.pi * B := by
  have i := integrable_energy μ R
  have j := integrable_energy ν R
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((i.add j).div_const 2) (ae_of_all _ fun v => ?_)).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖Weierstrass.StripProof.fourier μ (R • v)‖ -
      ‖Weierstrass.StripProof.fourier ν (R • v)‖)]
  · simp only [Pi.add_apply]
    rw [integral_div,integral_add i j]
    linarith only [average_energy hR h,average_energy hR k]

end ComplexWeierstrass.Shear

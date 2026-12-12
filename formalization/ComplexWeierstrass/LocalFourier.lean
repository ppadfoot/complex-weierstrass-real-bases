import ComplexWeierstrass.PastDerivative

/-! Quadratic Fourier contraction from a diameter and a lower bound
on the second moment about every centre. Frequencies are in radians. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def scale (D c : ℝ) (μ : Measure X) (F : X → ℝ) : Prop :=
  Continuous F ∧ (∀ y : ℝ, c ≤ ∫ z, (F z-y)^2 ∂μ) ∧ ∀ z w, |F z-F w| ≤ D

variable {D c : ℝ} {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

omit [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
theorem scale.affine (H : scale D c μ F) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    scale (D/r) (c/r^2) μ (fun z => (F z-a)/r) := by
  refine ⟨(H.1.sub continuous_const).div_const r,fun y => ?_,fun z w => ?_⟩
  · have eq (z : X) : ((F z-a)/r-y)^2 = (F z-(a+r*y))^2/r^2 := by
      field_simp
      ring
    simp_rw [eq,integral_div]
    exact div_le_div_of_nonneg_right (H.2.1 _) (sq_nonneg _)
  · rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (H.2.2 z w) hr.le

omit [SecondCountableTopology X] in
theorem scalar_identity (h : Continuous F) (t : ℝ) :
    ‖∫ z, character (t*F z) ∂μ‖^2 =
    ∫ w, ∫ z, Real.cos (t*(F z-F w)) ∂μ ∂μ := by
  let f (z : X) := character (t*F z)
  have hc : Continuous f := continuous_character.comp (continuous_const.mul h)
  let A := ∫ z, f z ∂μ
  have eq (w : X) : ∫ z, Real.cos (t*(F z-F w)) ∂μ = (A * conj (f w)).re := by
    have H : Integrable (fun z => f z * conj (f w)) μ := by
      exact (hc.mul continuous_const).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    unfold A
    rw [← integral_mul_const]
    refine Eq.trans ?_ (integral_re H)
    apply integral_congr_ae
    filter_upwards with z
    change _ = (character (t*F z) * conj (character (t*F w))).re
    rw [← character_sub,← mul_sub]
    simp only [character,Complex.exp_ofReal_mul_I_re]
  simp_rw [eq]
  have H : Integrable (fun w => A * conj (f w)) μ := by
    exact (continuous_const.mul hc.star).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  change ‖A‖^2 = _
  refine Eq.trans ?_ (integral_re H).symm
  rw [integral_const_mul,integral_conj]
  change ‖A‖^2 = (A * conj A).re
  rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem scale.contraction (H : scale D c μ F) (t : ℝ) (ht : |t| * D ≤ Real.pi) :
    ‖∫ z, character (t*F z) ∂μ‖^2 ≤ Real.exp (-(2/Real.pi^2*c)*t^2) := by
  let K := 2/Real.pi^2*t^2
  have pos : 0 ≤ K := by unfold K;positivity
  have bound (w : X) : (∫ z, Real.cos (t*(F z-F w)) ∂μ) ≤ 1-K*c := by
    have h (z : X) : Real.cos (t*(F z-F w)) ≤ 1-K*(F z-F w)^2 := by
      have hh : |t*(F z-F w)| ≤ Real.pi := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (H.2.2 z w) (abs_nonneg _)).trans ht
      refine (Real.cos_le_one_sub_mul_cos_sq hh).trans_eq ?_
      unfold K;ring
    have hg : Integrable (fun z => (F z - F w)^2) μ :=
      ((H.1.sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    have hc : Integrable (fun z => Real.cos (t*(F z-F w))) μ :=
      (Real.continuous_cos.comp (continuous_const.mul (H.1.sub continuous_const))).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    refine (integral_mono hc ((integrable_const 1).sub (hg.const_mul K)) h).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const (1:ℝ)) (hg.const_mul K),integral_const_mul]
    simpa using sub_le_sub_left (mul_le_mul_of_nonneg_left (H.2.1 (F w)) pos) 1
  have hi : Integrable (fun w => ∫ z, Real.cos (t*(F z-F w)) ∂μ) μ := by
    have hc : Continuous (fun p : X × X => Real.cos (t*(F p.2 - F p.1))) :=
      Real.continuous_cos.comp (continuous_const.mul ((H.1.comp continuous_snd).sub (H.1.comp continuous_fst)))
    exact (hc.integrable_of_hasCompactSupport
      (μ:=μ.prod μ) (isClosed_tsupport _).isCompact).integral_prod_left
  rw [scalar_identity H.1 t]
  refine (integral_mono hi (integrable_const _) bound).trans ?_
  rw [integral_const,probReal_univ,one_smul]
  exact (le_of_eq (by unfold K;ring : 1-K*c = -(2/Real.pi^2*c)*t^2 + 1)).trans
    (Real.add_one_le_exp _)



def sq (p : Plane) := p.1^2+p.2^2

def spread (D c : ℝ) (μ : Measure X) (Z : X → Plane) : Prop :=
  ∀ a d : ℝ, a^2+d^2=1 → scale D c μ (fun z => (frame a d (Z z)).2)

omit [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
theorem spread.continuous {Z : X → Plane} (H : spread D c μ Z) : Continuous Z := by
  have ha := (H 0 (-1) (by norm_num)).1
  have hd := (H 1 0 (by norm_num)).1
  simp [frame] at ha hd
  exact ha.prodMk hd

def spectrum (μ : Measure X) (Z : X → Plane) (v : Plane) :=
  ∫ z, character (dot (Z z) v) ∂μ

theorem spread.gaussian {Z : X → Plane} (H : spread D c μ Z) (v : Plane)
    (hv : Real.sqrt (sq v)*D ≤ Real.pi) :
    ‖spectrum μ Z v‖^2 ≤ Real.exp (-(2/Real.pi^2*c)*sq v) := by
  have h := add_nonneg (sq_nonneg v.1) (sq_nonneg v.2)
  change 0 ≤ sq v at h
  rcases h.eq_or_lt with h0|hp
  · rw [← h0,mul_zero,Real.exp_zero]
    have hb : ‖spectrum μ Z v‖ ≤ 1 := by
      unfold spectrum
      simpa using norm_integral_le_of_norm_le_const (μ:=μ)
        (ae_of_all _ fun z => (norm_character (dot (Z z) v)).le)
    exact pow_le_one₀ (norm_nonneg _) hb
  let r := Real.sqrt (sq v)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have he : r^2 = sq v := Real.sq_sqrt h
  let a := v.2/r
  let d := -v.1/r
  have unit : a^2+d^2=1 := by
    unfold a d
    field_simp
    unfold sq at he
    linarith
  have eq (z : X) : dot (Z z) v = r * (frame a d (Z z)).2 := by
    unfold dot frame a d
    dsimp
    field_simp
  have HH := (H a d unit).contraction r (by rw [abs_of_pos hr]; exact hv)
  rw [he] at HH
  simpa only [spectrum,eq] using HH

end ComplexWeierstrass.Noise

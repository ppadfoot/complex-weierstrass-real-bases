import Weierstrass.StripEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant

/-! The moving slab estimate of §7. Positive measures suffice throughout.
The frequency variable is in radians, as in Weierstrass.StripProof. -/
noncomputable section
namespace ComplexWeierstrass
open Filter MeasureTheory Set Weierstrass.StripProof
open scoped ENNReal

def frame (a b : ℝ) (v : Plane) : Plane :=
  (a*v.1 + b*v.2, -b*v.1 + a*v.2)

def slab (a b L R : ℝ) : Set Plane :=
  {v | |(frame a b v).1| ≤ L ∧ |(frame a b v).2| ≤ R}

theorem measurable_slab (a b L R : ℝ) : MeasurableSet (slab a b L R) := by
  have h₁ : Measurable (fun v => |(frame a b v).1|) := by unfold frame; fun_prop
  have h₂ : Measurable (fun v => |(frame a b v).2|) := by unfold frame; fun_prop
  exact (measurableSet_le h₁ measurable_const).inter (measurableSet_le h₂ measurable_const)

def freq (a b t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := (a*t*v.1 - b*v.2, b*t*v.1 + a*v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def compress (a b t : ℝ) (p : Plane) : Plane :=
  (t*(frame a b p).1, (frame a b p).2)

theorem measurable_compress (a b t : ℝ) : Measurable (compress a b t) := by
  unfold compress frame
  fun_prop

theorem det_freq {a b : ℝ} (unit : a^2+b^2=1) (t : ℝ) :
    LinearMap.det (freq a b t) = t := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  change (a*t*1 - b*0) * (b*t*0 + a*1) - (a*t*0-b*1)*(b*t*1 + a*0) = t
  linear_combination t * unit

theorem frame_freq {a b : ℝ} (unit : a^2+b^2=1) (t : ℝ) (v : Plane) :
    frame a b (freq a b t v) = (t*v.1,v.2) := by
  ext <;> simp [frame,freq]
  · linear_combination t * v.1 * unit
  · linear_combination v.2 * unit

theorem freq_preimage {a b L R : ℝ} (unit : a^2+b^2=1) (hL : 0 < L) (hR : 0 < R) :
    (freq a b (L/R)) ⁻¹' slab a b L R = box 0 R := by
  ext v
  simp only [mem_preimage, slab,mem_ofPred_eq,frame_freq unit, box,Prod.fst_zero,Prod.snd_zero,mem_prod,mem_Icc,
    zero_sub,zero_add,abs_mul,abs_of_pos (div_pos hL hR)]
  have h : L/R * |v.1| ≤ L ↔ |v.1| ≤ R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR, mul_le_mul_iff_right₀ hL]
  rw [h, abs_le, abs_le]

theorem fourier_compress (μ : Measure Plane) [IsFiniteMeasure μ] (a b t : ℝ) (v : Plane) :
    fourier (μ.map (compress a b t)) v = fourier μ (freq a b t v) := by
  unfold fourier
  have hc : Continuous (fun p => character (dot p v)) := continuous_character.comp (show Continuous (fun p => dot p v) by unfold dot; fun_prop)
  rw [integral_map (measurable_compress a b t).aemeasurable hc.aestronglyMeasurable]
  congr 1
  funext p
  congr 1
  simp [compress,frame,freq,dot]
  ring

/-- A bound for strips in the perpendicular direction controls every
frequency rectangle of width 2L and length 2R with this orientation. -/
theorem slab_energy (μ : Measure Plane) [IsFiniteMeasure μ] {a b L R B : ℝ}
    (unit : a^2+b^2=1) (hL : 0 < L) (hR : 0 < R)
    (strip : ∀ z : ℝ, μ.real {p | |(frame a b p).2 - z| ≤ R⁻¹} ≤ B) :
    ∫ v in slab a b L R, ‖fourier μ v‖^2 ≤
      2 * Real.exp 2 * Real.pi^2 * L * R * B * μ.real univ := by
  let t := L/R
  have ht : 0 < t := div_pos hL hR
  let ν := μ.map (compress a b t)
  have bd (z : Plane) : ν.real (box z R⁻¹) ≤ B := by
    unfold ν
    rw [Measure.real_def, Measure.map_apply
      (measurable_compress a b t) (measurable_box _ _)]
    refine (measureReal_mono (μ := μ) ?_).trans (strip z.2)
    intro p hp
    have h : (frame a b p).2 ∈ Icc (z.2 - R⁻¹) (z.2 + R⁻¹) := hp.2
    change |(frame a b p).2 - z.2| ≤ R⁻¹
    rw [abs_le]; constructor <;> linarith [h.1,h.2]
  have mass : ν.real univ = μ.real univ := by
    simp [ν,Measure.real_def,Measure.map_apply (measurable_compress a b t)]
  have det := det_freq unit t
  have hf : Measurable (freq a b t) := (freq a b t).continuous_of_finiteDimensional.measurable
  have ch := setIntegral_map (μ := (volume : Measure Plane)) (measurable_slab a b L R)
    ((measurable_fourier μ).norm.pow_const 2).aestronglyMeasurable hf.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det.trans_ne ht.ne'),
      Measure.restrict_smul, integral_smul_measure,det,abs_of_pos (inv_pos.mpr ht),
      ENNReal.toReal_ofReal (inv_pos.mpr ht).le,smul_eq_mul,freq_preimage unit hL hR] at ch
  have est := fourier_square_energy ν hR bd 0
  rw [mass] at est
  simp_rw [ν, fourier_compress] at est
  rw [← ch] at est
  apply (inv_mul_le_iff₀ ht).mp at est
  refine est.trans_eq ?_
  dsimp [t]
  field_simp



theorem slab_finite {a b L R : ℝ} (unit : a^2+b^2=1) (hL : 0 < L) (hR : 0 < R) :
    volume (slab a b L R) < ∞ := by
  have B : IsCompact (box 0 R) := isCompact_Icc.prod isCompact_Icc
  have D := det_freq unit (L/R)
  have f := Measure.addHaar_preimage_linearMap (volume : Measure Plane)
    (D.trans_ne (div_pos hL hR).ne') (slab a b L R)
  rw [freq_preimage unit hL hR,D,abs_of_pos (inv_pos.mpr (div_pos hL hR))] at f
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (div_pos hL hR))).ne'] at f
  exact B.measure_lt_top.ne f

/-- Pair form. Both restricted measures are fixed before the
orientation can be chosen from the pair of coefficient vectors. -/
theorem slab_pair (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b L R B : ℝ} (unit : a^2+b^2=1) (hL : 0 < L) (hR : 0 < R)
    (hμ : ∀ z : ℝ, μ.real {p | |(frame a b p).2 - z| ≤ R⁻¹} ≤ B)
    (hν : ∀ z : ℝ, ν.real {p | |(frame a b p).2 - z| ≤ R⁻¹} ≤ B) :
    ∫ v in slab a b L R, ‖fourier μ v‖ * ‖fourier ν v‖ ≤
      Real.exp 2 * Real.pi^2 * L * R * B * (μ.real univ + ν.real univ) := by
  have hi (κ : Measure Plane) [IsFiniteMeasure κ] :
      IntegrableOn (fun v => ‖fourier κ v‖^2) (slab a b L R) := by
    refine (integrableOn_const (C := (κ.real univ)^2) (slab_finite unit hL hR).ne).mono'
      ((measurable_fourier κ).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (fourier_bound κ v) _
  have bound : (∫ v in slab a b L R, ‖fourier μ v‖ * ‖fourier ν v‖) ≤
      ∫ v in slab a b L R, (‖fourier μ v‖^2 + ‖fourier ν v‖^2) / 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (((hi μ).integrable.add (hi ν).integrable).div_const 2) ?_
    filter_upwards with v
    nlinarith [sq_nonneg (‖fourier μ v‖ - ‖fourier ν v‖)]
  rw [integral_div,integral_add (hi μ) (hi ν)] at bound
  refine bound.trans ?_
  linarith only [slab_energy μ unit hL hR hμ, slab_energy ν unit hL hR hν]

end ComplexWeierstrass

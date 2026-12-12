import ComplexWeierstrass.BoundaryTests
import ComplexWeierstrass.BoundaryRatio

/-! Positive sections for a continuous family of admissible translations. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

theorem positive_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {E : Set (X × Y)} (me : MeasurableSet E) {w : ℝ} (pw : 0 < w)
    (big : 2*w ≤ (μ.prod ν).real E) :
    w ≤ μ.real {x | w ≤ ν.real (Prod.mk x ⁻¹' E)} := by
  have h := measureReal_mono (μ:=μ.prod ν) (subset_univ E)
  rw [probReal_univ] at h
  have H := section_bound (μ:=μ) (ν:=ν) me (show 0 ≤ 1-w by linarith)
  rw [sub_sub_cancel] at H
  nlinarith [mul_nonneg pw.le (measureReal_nonneg (μ:=μ)
    (s:={x | w ≤ ν.real (Prod.mk x ⁻¹' E)}))]

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {E F : Set Base}
  {act : Param → PhaseTorus}

def changed (b : ℝ) (act : Param → PhaseTorus) (n : ℕ) (F : Set Base) :=
  {z : Base × Draw | (z.1.1 + act z.2.2,pointAt b n (z.1.2,z.2.1)) ∈ F}

theorem changed_meas (b : ℝ) (cont : Continuous act) (n : ℕ) (mf : MeasurableSet F) :
    MeasurableSet (changed b act n F) := by
  have m : Measurable (fun z : Base × Draw => z.1.1 + act z.2.2) := by fun_prop
  exact (m.prodMk ((pointAt_meas b n).comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))) mf

theorem changed_mass (hb : 1 < b) (cont : Continuous act) (ha : ∀ p, act p ∈ phaseGroup b)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (n : ℕ) (mf : MeasurableSet F) (sub : F ⊆ univ ×ˢ Icc (b^n)⁻¹ 1) :
    ((P.prod Fibres.length).prod draws) (changed b act n F) = (P.prod Fibres.length) F := by
  have ht : ∀ᵐ z ∂draws, z.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have me := changed_meas b cont n mf
  rw [Measure.prod_apply_symm me]
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => (P.prod Fibres.length) F) ?_) (by simp)
  filter_upwards [ht] with z hz
  have h := inv ⟨_,ha z.2⟩
  have ms := (h.prod (MeasurePreserving.id Fibres.length)).measure_preimage mf.nullMeasurableSet
  refine Eq.trans ?_ ms
  rw [Measure.prod_apply (measurable_prodMk_right me),
    Measure.prod_apply ((h.prod (MeasurePreserving.id Fibres.length)).measurable mf)]
  have pb := zero_lt_one.trans hb
  refine lintegral_congr fun V => ?_
  exact shifted_length (a:=(b^n)⁻¹*z.1) (s:=(b^n)⁻¹)
    (mul_nonneg (by positivity) hz.1) (mul_le_of_le_one_right (by positivity) hz.2)
    (measurable_prodMk_left (x:=V+act z.2) mf) (fun _ hx => (sub hx).2)

theorem many_at {μ : Measure ℝ} [IsProbabilityMeasure μ] {V : PhaseTorus}
    {w : ℝ} (pw : 0 < w) {T : Set (Base × Draw)} (mt : MeasurableSet T)
    (many : ∀ᵐ x ∂μ, 2*w ≤ draws.real (Prod.mk (V,x) ⁻¹' T)) :
    w ≤ directions.real {p : Param | ‖p‖ ≤ 2 ∧ w ≤
      (μ.prod Fibres.length).real {z : ℝ × ℝ | ((V,z.1),z.2,p) ∈ T}} := by
  let G := {z : (ℝ × ℝ) × Param | ((V,z.1.1),z.1.2,z.2) ∈ T}
  have mg : MeasurableSet G :=
    ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) mt
  have large : 2*w ≤ ((μ.prod Fibres.length).prod directions).real G := by
    have eq : ((μ.prod Fibres.length).prod directions).real G =
        ∫ x, draws.real (Prod.mk (V,x) ⁻¹' T) ∂μ := by
      rw [section_mean mg,integral_prod _ (section_integrable mg)]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      exact (section_mean (μ:=Fibres.length) (ν:=directions)
        (measurable_prodMk_left (x:=(V,x)) mt)).symm
    rw [eq]
    have h : MeasurableSet {z : ℝ × Draw | ((V,z.1),z.2) ∈ T} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) mt
    have hh := integral_mono_ae (integrable_const (2*w:ℝ))
        (section_integrable (μ:=μ) (ν:=draws) h) many
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh
  have h := positive_sections (μ:=directions) (ν:=μ.prod Fibres.length) (measurable_swap mg) pw
  rw [Measure.measurePreserving_swap.measureReal_preimage mg.nullMeasurableSet] at h
  refine (h large).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [params_bound] with p hp
  exact fun H => ⟨hp,H⟩

end ComplexWeierstrass.Boundary

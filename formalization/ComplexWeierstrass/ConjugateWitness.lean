import ComplexWeierstrass.ConjugateSeries

/-! No translated transverse slope is constant. A half turn isolates the middle frequency. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

local instance (B : ℂ) : MeasurableSpace (complexPhaseGroup B) := borel _
local instance (B : ℂ) : BorelSpace (complexPhaseGroup B) := ⟨rfl⟩

theorem cos_product {B : ℂ} (hb : 1 < ‖B‖) (μ : Measure (complexPhaseGroup B))
    [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ] (ω : PhaseTorus) (i j : ℤ) :
    ∫ z, harmonicCos ((ω+z.val) i)*harmonicCos ((ω+z.val) j) ∂μ = if i=j then 1/2 else 0 := by
  simpa only [← wave_re,wave, CriticalRay.angleCos] using CriticalRay.cosine_correlation hb μ ω i j

theorem cross_zero {B : ℂ} (hb : 1 < ‖B‖) (μ : Measure (complexPhaseGroup B))
    [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ] (v w : Angle)
    {i : ℤ} (hi : i ≠ 0) :
    ∫ z, harmonicCos (v+z.val i)*harmonicCos (w+z.val 0) ∂μ = 0 := by
  let V : PhaseTorus := fun j => if j = 0 then w else v
  simpa only [Pi.add_apply,V,if_neg hi,if_true] using cos_product hb μ V i 0

theorem half (v : Angle) : harmonicCos (v+↑(1/2:ℝ)) = -harmonicCos v := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [← AddCircle.coe_add,harmonicCos_coe,harmonicCos_coe,
    show 2*Real.pi*(x+1/2) = 2*Real.pi*x+Real.pi by ring,Real.cos_add_pi]

theorem reverse_cont : Continuous reversePhase :=
  continuous_pi fun i => continuous_apply (-i)

theorem scalar_test (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1)
    (hd : 1 < d) (hs : d*‖c‖ < 1) (V : PhaseTorus) (μ : Measure (complexPhaseGroup c⁻¹))
    [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ] :
    ∫ z, scalar c d (V+reversePhase z.val) (1/2) * harmonicCos (V 0 + z.val 0) ∂μ = -1 := by
  have hb : 1 < ‖c⁻¹‖ := by rw [norm_inv];exact one_lt_inv₀ hc |>.mpr hc'
  let A (z : complexPhaseGroup c⁻¹) := harmonicCos (V 0 + z.val 0)
  let G (j : ℤ) (z : complexPhaseGroup c⁻¹) := mode c d (V+reversePhase z.val) (1/2) j * A z
  have ha : Continuous A := Past.cos_cont.comp
    (continuous_const.add ((continuous_apply 0).comp continuous_subtype_val))
  have hg (j : ℤ) : Integrable (G j) μ := by
    refine Noise.integrate (Continuous.mul ?_ ha)
    have H := (cont_mode c d j).comp ((continuous_const (y:=V)).add
      (reverse_cont.comp (continuous_subtype_val : Continuous (fun z : complexPhaseGroup c⁻¹ => z.val))) |>.prodMk
        (continuous_const (y:=(1/2:ℂ))))
    simpa only [Function.comp_def,Pi.add_apply] using H
  have summ : Summable (fun j => ∫ z, ‖G j z‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (summable_env hd hs ‖(1/2:ℂ)‖)
    refine (integral_mono (hg j).norm (integrable_const _) (g:=fun _ => envelope c d ‖(1/2:ℂ)‖ j)
      (fun z => ?_)).trans_eq (by simp)
    unfold G
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Past.cos_bound _)).trans
      (mode_bound (zero_lt_one.trans hd) le_rfl _ _)
  have he (z : complexPhaseGroup c⁻¹) : scalar c d (V+reversePhase z.val) (1/2) * harmonicCos (V 0+z.val 0) =
      ∑' j, G j z := by rw [scalar,← tsum_mul_right]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hg summ,tsum_eq_single 0]
  · have eq (z : complexPhaseGroup c⁻¹) : G 0 z = (-2) * (harmonicCos ((V+z.val) 0)*harmonicCos ((V+z.val) 0)) := by
      have hh : complexPhaseOrbit c (1/2) 0 = ↑(1/2:ℝ) := by simp [complexPhaseOrbit]
      have h : reversePhase z.val 0 = z.val 0 := by simp [reversePhase]
      simp only [G,mode,A,Pi.add_apply,hh,h,half,zpow_zero]
      ring
    simp_rw [eq,integral_const_mul,cos_product hb μ]
    norm_num
  · intro j hj
    let T (v : Angle) (z : complexPhaseGroup c⁻¹) := harmonicCos (v+z.val (-j))*A z
    have hi (v : Angle) : Integrable (T v) μ := Noise.integrate
      ((Past.cos_cont.comp (continuous_const.add ((continuous_apply (-j)).comp
        continuous_subtype_val))).mul ha)
    have heq (z : complexPhaseGroup c⁻¹) : G j z = d^j * (T (V j+complexPhaseOrbit c (1/2) j) z - T (V j) z) := by
      simp only [G,mode,T,Pi.add_apply,show reversePhase z.val j = z.val (-j) from rfl,
        add_right_comm (V j) (z.val (-j))]
      ring
    have ht (v : Angle) : ∫ z, T v z ∂μ = 0 :=
      cross_zero hb μ v (V 0) (neg_ne_zero.mpr hj)
    simp_rw [heq,integral_const_mul,integral_sub (hi _) (hi _),ht]
    ring

theorem scalar_witness (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1)
    (hd : 1 < d) (hs : d*‖c‖ < 1) (V : PhaseTorus) :
    ∃ u, scalar c d V u ≠ 0 := by
  by_contra! h
  let μ : Measure (complexPhaseGroup c⁻¹) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := by
    constructor
    simpa [μ] using Measure.addHaarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (complexPhaseGroup c⁻¹)))
  have : Measure.IsAddLeftInvariant μ := by unfold μ;infer_instance
  let f (z : PhaseTorus) := scalar c d (V+z) (1/2)
  have he : EqOn f (fun _ => 0) (Set.range (complexPhaseOrbit c)) := by
    rintro _ ⟨x,rfl⟩
    have H := scalar_add hd hs V x (1/2)
    rw [h,h,zero_add] at H
    exact H.symm
  have hf : Continuous f := cont_scalar hd hs (continuous_const.add continuous_id)
    continuous_const (fun _ => le_rfl)
  have he' (z : complexPhaseGroup c⁻¹) : scalar c d (V+reversePhase z.val) (1/2) = 0 := by
    have hz : reversePhase z.val ∈ complexPhaseGroup c := by
      have hh := reversePhase_group c⁻¹
      rw [inv_inv] at hh
      rw [← hh]
      exact ⟨_,z.property,rfl⟩
    exact he.closure hf continuous_const hz
  have H := scalar_test hc hc' hd hs V μ
  simp only [he',zero_mul,integral_zero] at H
  norm_num at H

end ComplexWeierstrass.Conjugate

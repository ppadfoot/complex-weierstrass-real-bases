import ComplexWeierstrass.CoverGain

/-! Localizing a probability law on a coarse height ball. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l d a w M C r s q R : ℝ} {V : PhaseTorus} {y : Plane}

def localTime (b l : ℝ) (V : PhaseTorus) (y : Plane) (d : ℝ) :=
  (volume.restrict (Icc (-1:ℝ) 2)).restrict (planar b l V ⁻¹' closedBall y d)

instance (b l : ℝ) (V : PhaseTorus) (y : Plane) (d : ℝ) :
    IsFiniteMeasure (localTime b l V y d) := by unfold localTime;infer_instance

theorem localTime_mass (b l : ℝ) (V : PhaseTorus) (y : Plane) (d : ℝ) :
    (localTime b l V y d).real univ = (imageLaw b l V (Icc (-1) 2)).real (closedBall y d) := by
  rw [localTime,imageLaw,Measure.real_def,Measure.real_def,Measure.restrict_apply_univ,
    Measure.map_apply (measurable_planar ..) measurableSet_closedBall]

theorem rectangle_identity (b l : ℝ) (V : PhaseTorus) (x r s : ℝ) :
    rectangle b l V x r s =
      volume (closedBall x r ∩ (planar b l V ⁻¹' closedBall (planar b l V x) s)) := by
  rw [rectangle,imageLaw,Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall),
    Real.closedBall_eq_Icc,inter_comm]

theorem inside_coarse {D x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hr : r ≤ 1)
    (hy : dist (planar b l V x) y ≤ d) (hs : d+s ≤ D) :
    (rectangle b l V x r s).toReal ≤ (localTime b l V y D).real (closedBall x r) := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [rectangle_identity,localTime,Measure.restrict_apply measurableSet_closedBall,
    Measure.restrict_apply (measurableSet_closedBall.inter
      (measurable_planar _ _ _ measurableSet_closedBall))]
  apply measure_mono
  rintro t ⟨ht,h⟩
  have ht' := mem_closedBall.mp ht
  have h' : dist (planar b l V t) (planar b l V x) ≤ s := h
  rw [Real.dist_eq,abs_le] at ht'
  exact ⟨⟨ht,mem_closedBall.mpr ((dist_triangle _ (planar b l V x) _).trans (by linarith))⟩,
    by constructor <;> linarith [hx.1,hx.2,ht'.1,ht'.2]⟩

variable {μ : Measure ℝ}

theorem transfer_rectangle {J : Set ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (dom : μ ≤ ENNReal.ofReal C • volume)
    (typ : ∀ᵐ x ∂μ, x ∈ J → (rectangle b l V x r s).toReal ≤ M)
    (near : ∀ᵐ x ∂μ, x ∈ J → ∀ᵐ z ∂μ, z ∈ J →
      dist z x ≤ r ∧ dist (planar b l V z) (planar b l V x) ≤ s) :
    μ.real J ≤ C * M := by
  by_cases h : μ J = 0
  · rw [Measure.real_def,h,ENNReal.toReal_zero];positivity
  obtain ⟨x,hj,hx,hx'⟩ : ∃ x ∈ J, (x ∈ J → (rectangle b l V x r s).toReal ≤ M) ∧
      (x ∈ J → ∀ᵐ z ∂μ, z ∈ J → dist z x ≤ r ∧ dist (planar b l V z) (planar b l V x) ≤ s) := by
    by_contra no
    apply h
    have hu : ∀ᵐ x ∂μ, x ∉ J := (typ.and near).mono fun x hx hj => no ⟨x,hj,hx⟩
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hu
  let A := closedBall x r ∩ (planar b l V ⁻¹' closedBall (planar b l V x) s)
  have he : J ≤ᵐ[μ] A := hx' hj
  have hf : volume A ≠ ⊤ := by
    rw [show A = _ from rfl,← rectangle_identity];exact rectangle_finite _ _ _ _ _ _
  have g := (measure_mono_ae he).trans (dom A)
  rw [Measure.smul_apply,smul_eq_mul] at g
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) g
  unfold A at hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,← rectangle_identity] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hx hj) hC)

theorem coarse_time (hC : 0 ≤ C) (hM : 0 ≤ M)
    (dom : μ ≤ ENNReal.ofReal C • volume)
    (tube : ∀ᵐ x ∂μ, dist (planar b l V x) y ≤ d)
    (H : ∀ᵐ x ∂μ, (rectangle b l V x (2*r) (2*d)).toReal ≤ M)
    (u : ℝ) :
    μ.real (closedBall u r) ≤ C*M := by
  refine transfer_rectangle hC hM dom (H.mono fun _ hx _ => hx) ?_
  filter_upwards [tube] with x hx
  intro hu
  filter_upwards [tube] with z hz
  intro hv
  exact ⟨(dist_triangle_right z x u).trans (by linarith [mem_closedBall.mp hu,mem_closedBall.mp hv]),
    (dist_triangle_right _ _ y).trans (by linarith)⟩

theorem fine_box (hC : 0 ≤ C) (hM : 0 ≤ M) (hq : 0 < q)
    (dom : μ ≤ ENNReal.ofReal C • volume)
    (H : ∀ᵐ x ∂μ, (rectangle b l V x (2*r) (2*q*R⁻¹)).toReal ≤ M)
    (u : ℝ) (z : Plane) :
    μ.real (closedBall u r ∩ ((fun v => q⁻¹ • planar b l V v) ⁻¹' box z R⁻¹)) ≤ C*M := by
  have he (v : ℝ) (hv : q⁻¹ • planar b l V v ∈ box z R⁻¹) :
      dist (q⁻¹ • planar b l V v) z ≤ R⁻¹ := by
    generalize q⁻¹ • planar b l V v = p at *
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
    rcases hv with ⟨⟨a,b⟩,⟨c,d⟩⟩
    constructor <;> constructor <;> linarith
  refine transfer_rectangle hC hM dom (H.mono fun _ hx _ => hx) ?_
  refine ae_of_all _ fun x hx => ae_of_all _ fun v hv => ⟨?_,?_⟩
  · exact (dist_triangle_right v x u).trans (by linarith [mem_closedBall.mp hx.1,mem_closedBall.mp hv.1])
  · have h := (dist_triangle_right _ _ z).trans (add_le_add (he v hv.2) (he x hx.2))
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hq).le,inv_mul_le_iff₀ hq] at h
    linarith

end ComplexWeierstrass.Past

import ComplexWeierstrass.StationaryOrigin
import ComplexWeierstrass.ErgodicStationary

/-! Sharp upper bounds for the common exponent and the remaining equality criterion. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer
open scoped ENNReal Topology

variable {b l α d : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

def exponent (P : Measure PhaseTorus) (b l : ℝ) := rate P b l / (-Real.log l)

theorem rate_upper (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    rate P b l ≤ Real.log b := by
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have ht : Tendsto (fun n : ℕ => l^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl',
      .of_forall fun _ => pow_pos hp _⟩
  have H : ∀ᵐ V ∂P, ‖limit b l (fun n => l^n) V‖ ≤ Real.log b := by
    filter_upwards [ae_step hb hl hl' ht (pow_pos hp) inv] with V hV
    apply le_of_tendsto hV.norm
    exact .of_forall fun n => by
      rw [Real.norm_eq_abs]
      exact info_bounded hb 0 (hit_meas ..) (hit_pos hb hl hl' (pow_pos hp n) V)
  have hi := Integrable.of_bound (limit_meas hb l _).aestronglyMeasurable (Real.log b) H
  simpa [rate] using integral_mono_ae hi (integrable_const (Real.log b))
    (H.mono fun _ hv => (le_abs_self _).trans hv)

theorem height_test (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    (∀ᵐ V ∂P, SmallBalls (imageLaw b l V (Icc 0 1)) d) ↔ d ≤ exponent P b l := by
  have H := exact_height hb hl hl' erg inv
  constructor
  · intro h
    obtain ⟨V,hV,h'⟩ := (H.and h).exists
    let _ := Measure.isProbabilityMeasure_map (μ:=Fibres.length) (measurable_planar b l V).aemeasurable
    have low := Fibres.rate_lower (μ:=Fibres.length.map (planar b l V)) h'
    obtain ⟨_,hr,hs⟩ := ((hV Fibres.length Measure.restrict_le_self.absolutelyContinuous).and low).exists
    exact hs _ hr
  · intro h
    filter_upwards [H] with V hV
    exact fun s hs hsd =>
      (hV Fibres.length Measure.restrict_le_self.absolutelyContinuous).smallBalls s hs (hsd.trans_le h)

theorem exponent_bounds (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    1 ≤ exponent P b (b^(-α)) ∧ exponent P b (b^(-α)) ≤ min 2 (1/α) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  refine ⟨(height_test hb hl hl' erg inv).mp
    (.of_forall fun V => Fibres.bilateral_lower hb hl hl' V),le_min ?_ ?_⟩
  · obtain ⟨V,hV⟩ := (exact_height hb hl hl' erg inv).exists
    let _ := Measure.isProbabilityMeasure_map (μ:=Fibres.length)
      (measurable_planar b (b^(-α)) V).aemeasurable
    have hd := (hV Fibres.length Measure.restrict_le_self.absolutelyContinuous).smallBalls.le_dimH
      (G:=univ) (by simp)
    rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,Module.finrank_self] at hd
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    norm_num [exponent] at hd ⊢
    exact hd
  · have hb' := Real.log_pos hb
    unfold exponent
    rw [Real.log_rpow (zero_lt_one.trans hb),neg_mul,neg_neg]
    apply (div_le_div_of_nonneg_right (rate_upper hb hl hl' inv)
      (by positivity : 0 ≤ α*Real.log b)).trans_eq
    field_simp

def AlgebraicRateInput : Prop :=
  ∀ b α : ℝ, 1 < b → IsAlgebraic ℤ b → 0 < α → α < 1 →
    ∀ (P : Measure PhaseTorus) [IsProbabilityMeasure P], Ergodic phaseShift P →
    (∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) →
    exponent P b (b^(-α)) = min 2 (1/α)

theorem rate_iff_ergodic : AlgebraicRateInput ↔ AlgebraicErgodicInput := by
  constructor
  · intro H b α hb hba ha ha1 P _ erg inv
    obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
    exact (height_test hb hl hl' erg inv).mpr (H b α hb hba ha ha1 P erg inv).ge
  · intro H b α hb hba ha ha1 P _ erg inv
    obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
    exact le_antisymm (exponent_bounds hb ha ha1 erg inv).2
      ((height_test hb hl hl' erg inv).mp (H b α hb hba ha ha1 P erg inv))

theorem main_of_rate (H : AlgebraicRateInput) : TheoremA ∧ TheoremB :=
  main_of_ergodic (rate_iff_ergodic.mp H)

end ComplexWeierstrass.Return

import ComplexWeierstrass.BoundaryLinear
import ComplexWeierstrass.BoundaryChoice
import ComplexWeierstrass.BoundaryCell

/-! A time law in a single cell, with separation in the direction of the shear. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {V : PhaseTorus} {Z : Plane} {d A w L R : ℝ} {N j m : ℕ}

def total := (time 1 0).real univ
def cost (L w : ℝ) := 5*Real.exp 2*budget total (L+1) w

theorem cost_pos (L : ℝ) (pw : 0 < w) : 0 < cost L w := by
  exact mul_pos (by positivity) (budget_pos measureReal_nonneg pw)

theorem conditional_bound {T E : Set ℝ} (mE : MeasurableSet E) (pT : 0 < volume.real T)
    (bound : volume.real (E ∩ T) ≤ L*volume.real T)
    [IsProbabilityMeasure (lengthLaw T)] :
    lengthLaw T E ≤ ENNReal.ofReal L := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (lengthLaw T) E)]
  apply ENNReal.ofReal_le_ofReal
  rw [lengthLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply mE,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (volume.real T)⁻¹ * volume.real (E ∩ T) ≤ L
  rw [inv_mul_le_iff₀ pT,mul_comm (volume.real T)]
  exact bound

theorem condition (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (pd : 0 < d) (lo : d ≤ ‖Z‖) (pw : 0 < w) (hL : 2 ≤ L)
    (hm : N ≤ j) (eq : l^j = L*l^m) (hR : 1 ≤ R)
    {U : Set ℝ} (mu : MeasurableSet U) (sub : U ⊆ Icc (0:ℝ) 1) (big : w ≤ volume.real U)
    (good : ∀ x ∈ U, (V,x) ∈ controlled b l A N j) :
    ∃ (y : Plane) (μ : Measure ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
      (∀ᵐ x ∂μ, dist (planar b l V x) y ≤ l^m) ∧
      0 < (Fibres.length.map (planar b l V)).real (closedBall y (R*l^m)) ∧
      ∀ z, μ (line Z ⁻¹' ball z (d*(b^N)⁻¹)) ≤
        ENNReal.ofReal (cost L w * target (Real.log b-A) N) := by
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have pn := pow_pos pl m
  let F := planar b l V
  have mf : Measurable F := measurable_planar ..
  have fin : volume U < ⊤ := (measure_mono sub).trans_lt isCompact_Icc.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ];exact fin⟩
  have hh : w ≤ ((volume.restrict U).map F).real univ := by
    rw [Measure.real_def,Measure.map_apply mf MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact big
  obtain ⟨y,hy⟩ := relative_cell _ (refLaw b l V) pn (by linarith : 0 < L+1) pw hh
  have eq₀ : (refLaw b l V).real univ = total := by
    rw [refLaw,Measure.real_def,Measure.map_apply mf MeasurableSet.univ,preimage_univ];rfl
  let T := U ∩ F ⁻¹' closedBall y (l^m)
  have mt : MeasurableSet T := mu.inter (mf measurableSet_closedBall)
  have eq₁ : ((volume.restrict U).map F).real (closedBall y (l^m)) = volume.real T := by
    rw [Measure.real_def,Measure.map_apply mf measurableSet_closedBall,
      Measure.restrict_apply (mf measurableSet_closedBall),inter_comm];rfl
  rw [eq₀,eq₁] at hy
  have pt : 0 < volume.real T := pos_of_mul_pos_right (measureReal_nonneg.trans_lt hy)
    (budget_pos (R:=L+1) (W:=total) measureReal_nonneg pw).le
  have bd : Bornology.IsBounded T := (isBounded_Icc (0:ℝ) 1).subset (inter_subset_left.trans sub)
  have nt : volume T ≠ 0 := by
    intro h;rw [Measure.real_def,h,ENNReal.toReal_zero] at pt;exact lt_irrefl _ pt
  let _ := length_probability bd nt
  have h : ∀ᵐ x ∂lengthLaw T, x ∈ T := by
    apply ae_iff.mpr
    rw [lengthLaw,Measure.smul_apply,ae_iff.mp (ae_restrict_mem (μ:=volume) mt),smul_zero]
  refine ⟨y,lengthLaw T,inferInstance,h.mono fun _ hx => hx.1,h.mono fun _ hx => hx.2,?_,?_⟩
  · rw [Measure.real_def,Measure.map_apply mf measurableSet_closedBall,Fibres.length,
      Measure.restrict_apply (mf measurableSet_closedBall)]
    have hs : T ⊆ F ⁻¹' closedBall y (R*l^m) ∩ Icc (0:ℝ) 1 := fun x hx =>
      ⟨closedBall_subset_closedBall (le_mul_of_one_le_left pn.le hR) hx.2,sub hx.1⟩
    exact ENNReal.toReal_pos (ne_of_gt ((pos_iff_ne_zero.mpr nt).trans_le (measure_mono hs)))
      ((measure_mono inter_subset_right).trans_lt isCompact_Icc.measure_lt_top).ne
  intro z
  let E := line Z ⁻¹' ball z (d*(b^N)⁻¹)
  have p : 0 < target (Real.log b-A) N := by unfold target;positivity
  refine conditional_bound ((line_meas Z) measurableSet_ball) pt ?_
  by_cases ne : (E ∩ T).Nonempty
  · obtain ⟨x,hx,hU,hyx⟩ := ne
    have ax : dist (F x) y ≤ l^m := hyx
    have hs : E ∩ T ⊆ band F x (l^j) ∩ Icc (x-2*(b^N)⁻¹) (x+2*(b^N)⁻¹) := by
      rintro u ⟨hu,_,hyu⟩
      refine ⟨mem_closedBall.mpr ((dist_triangle_right _ _ y).trans ?_),line_close pd lo hx hu⟩
      rw [eq]
      exact (add_le_add (show dist (F u) y ≤ l^m from hyu) ax).trans
        (by nlinarith)
    have hs' : closedBall (F x) (l^j) ⊆ closedBall y ((L+1)*l^m) := by
      intro u hu
      exact mem_closedBall.mpr ((dist_triangle _ (F x) _).trans
        ((add_le_add (mem_closedBall.mp hu) ax).trans_eq (by rw [eq];ring)))
    have hh' := window_estimate hb hl hl' hm (sub hU) (good x hU)
    exact (measureReal_mono hs ((measure_mono inter_subset_right).trans_lt
      isCompact_Icc.measure_lt_top).ne).trans (hh'.trans
      ((mul_le_mul_of_nonneg_left ((measureReal_mono hs').trans hy.le)
        (by positivity)).trans_eq (by unfold cost;ring)))
  · rw [show E ∩ T = ∅ from not_nonempty_iff_eq_empty.mp ne,measureReal_empty]
    exact mul_nonneg (mul_nonneg (cost_pos L pw).le p.le) pt.le

end ComplexWeierstrass.Boundary

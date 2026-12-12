import ComplexWeierstrass.BoundaryHits
import ComplexWeierstrass.BoundaryCondition

/-! Cancellation of the actual coarse mass in the comparison of pair counts. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {V : PhaseTorus} {Z : Plane} {D J R r s w g B S L : ℝ} {act : Param → PhaseTorus}
  {m : ℕ} {E : Set Base} {μ : Measure ℝ} [IsProbabilityMeasure μ] {y : Plane}

theorem obstruction (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (pw : 0 < w) (ps : 0 < s) (pr : 0 < r) (hr : r ≤ 1) (pg : 0 < g)
    (pB : 0 ≤ B) (pS : 0 ≤ S) (pL : 0 ≤ L)
    (hi : ‖Z‖ ≤ D) (H : ShearAt b l V Z act (l^m) (r/8))
    (small : 2*D*(b^m)⁻¹ ≤ r/8) (hR : J+1+2*(2*D+1)+1 ≤ R)
    (me : MeasurableSet E) (sub : E ⊆ univ ×ˢ Icc (0:ℝ) 1) (cap : UniformCaps b l E r B S)
    (close : ∀ z, μ (line Z ⁻¹' ball z g) ≤ ENNReal.ofReal L)
    (pM : 0 < coarse b l V y m R)
    (big : w ≤ directions.real (positiveHits b l V act m
        ((samples μ Fibres.length (inside b V m E)).map (pointAt b m)) y J r s R w)) :
    w^3*s ≤ B*L+(4*r/g)*S := by
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have pn := pow_pos pl m
  let M := coarse b l V y m R
  let ξ := samples μ Fibres.length (inside b V m E)
  let η := ξ.map (pointAt b m)
  let κ := ξ.map (model (line Z) (valueAt b l V m))
  let F (p : Param) := (κ.prod κ).real (similar r p)
  have ma := inside_meas b V m me
  have ae : ∀ᵐ z ∂ξ, z.2 ∈ Icc (0:ℝ) 1 := (ae_restrict_mem ma).mono fun _ hz => (sub hz).2
  have coarseBound : (Fibres.length.map (planar b l V)).real
      (closedBall y ((J+1)*l^m+2*(l^m*(2*D+1))+l^m*(r/8))) ≤ M := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    apply closedBall_subset_closedBall
    linarith [mul_le_mul_of_nonneg_right hR pn.le,mul_le_mul_of_nonneg_left hr pn.le]
  have pm : 0 < s*M := mul_pos ps pM
  have contain : positiveHits b l V act m η y J r s R w ⊆ {p | w^2*(s*M) ≤ M*F p} := by
    intro p hp
    have H₁ := local_pairs (μ:=η) (y:=y) (d:=(J+1)*l^m) (measurable_planar b l V)
      (measurable_planar b l (V+act p)) (by positivity : 0 < l^m*(r/8)) pm (shear_size pn hr hi H hp.1)
    rw [show 4*(l^m*(r/8)) = l^m*(r/2) by ring] at H₁
    have mm : Measurable (model (line Z) (valueAt b l V m)) :=
      ((line_meas Z).comp measurable_fst).prodMk (valueAt_meas b l V m)
    have h₂ := compare_pairs (p:=p) (r:=r) (ξ:=ξ) (pointAt_meas b m)
      mm (measurable_planar b l (V+act p)) pn (ae.mono fun _ hz => frozen hb pl hi H small hp.1 hz)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pw.le hp.2 2) pm.le).trans
      (H₁.trans (mul_le_mul coarseBound h₂ measureReal_nonneg pM.le))
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p =>
    mul_nonneg pM.le (show 0 ≤ F p from measureReal_nonneg))
    ((similar_integrable κ r).const_mul M) (w^2*(s*M))
  rw [integral_const_mul] at mark
  have h₂ := (mul_le_mul_of_nonneg_left (big.trans (measureReal_mono contain))
    (mul_nonneg (sq_nonneg w) pm.le)).trans mark
  have gain := sample_pairs ma (line_meas Z) (valueAt_meas ..) pr pg pS pB
    (caps_inside hb hl hl' V m μ cap) close pL
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left gain pM.le)
  exact (mul_le_mul_iff_right₀ pM).mp (le_trans (le_of_eq (by unfold M;ring)) h₃)

end ComplexWeierstrass.Boundary

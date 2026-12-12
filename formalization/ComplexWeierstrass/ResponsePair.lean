import ComplexWeierstrass.ResponseLine

/-! Two parameter directions allow a rank-one response to a complex perturbation. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {a e r g B S : ℝ} {μ : Measure Plane} [IsFiniteMeasure μ]

abbrev Columns := Plane × Plane
def move (D : Columns) (p : Param) : Plane := p.1 • D.1 + p.2 • D.2

def matchSet (D : Columns) (y : Plane) (r : ℝ) :=
  {z : Param × Plane | ‖z.2-y+move D z.1‖ ≤ r}

theorem measurable_matchSet (D : Columns) (y : Plane) (r : ℝ) :
    MeasurableSet (matchSet D y r) := by
  unfold matchSet move
  exact measurableSet_le (by fun_prop) measurable_const

theorem always (cap : BallCap μ r B) (D : Columns) (y : Plane) :
    (directions.prod μ) (matchSet D y r) ≤ ENNReal.ofReal B := by
  rw [Measure.prod_apply (measurable_matchSet ..)]
  refine le_trans (b:=∫⁻ _ : Param, ENNReal.ofReal B ∂directions) (lintegral_mono ?_) (by simp)
  intro p
  refine (measure_mono ?_).trans (cap (y-move D p))
  intro x hx
  rw [mem_closedBall,dist_eq_norm,sub_sub_eq_add_sub,add_sub_right_comm]
  exact hx

theorem separated (hr : 0 < r) (hg : 0 < g) (cap : StripCap μ (2*r) S)
    {D : Columns} (hd : g ≤ ‖D‖) (y : Plane) :
    (directions.prod μ) (matchSet D y r) ≤ ENNReal.ofReal ((4*r/g)*S) := by
  have me := measurable_matchSet D y r
  let f (p : Param) := μ (Prod.mk p ⁻¹' matchSet D y r)
  have mf : Measurable f := measurable_measure_prodMk_left me
  let c := ENNReal.ofReal ((4*r/g)*S)
  rw [directions,Measure.prod_apply me]
  change ∫⁻ p, f p ∂unitLaw.prod unitLaw ≤ c
  rw [Prod.norm_def,le_max_iff] at hd
  rcases hd with hd|hd
  · rw [lintegral_prod_symm f mf.aemeasurable]
    refine le_trans (b:=∫⁻ _ : ℝ, c ∂unitLaw) (lintegral_mono ?_) (by simp)
    intro w
    have H := strip_window hr hg hd cap (y-w • D.2)
    rw [Measure.prod_apply (measurableSet_le (by fun_prop) measurable_const)] at H
    refine le_trans (lintegral_mono ?_) H
    intro t
    apply measure_mono
    intro z hz
    change ‖z-(y-w • D.2)+t • D.1‖ ≤ r
    rw [show z-(y-w • D.2)+t • D.1 = z-y+move D (t,w) by unfold move;dsimp;abel]
    exact hz
  · rw [lintegral_prod f mf.aemeasurable]
    refine le_trans (b:=∫⁻ _ : ℝ, c ∂unitLaw) (lintegral_mono ?_) (by simp)
    intro w
    have H := strip_window hr hg hd cap (y-w • D.1)
    rw [Measure.prod_apply (measurableSet_le (by fun_prop) measurable_const)] at H
    refine le_trans (lintegral_mono ?_) H
    intro t
    apply measure_mono
    intro z hz
    change ‖z-(y-w • D.1)+t • D.2‖ ≤ r
    rw [show z-(y-w • D.1)+t • D.2 = z-y+move D (w,t) by unfold move;dsimp;abel]
    exact hz

end ComplexWeierstrass.Response

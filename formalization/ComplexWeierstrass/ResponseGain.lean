import ComplexWeierstrass.ResponsePair

/-! A strict collision bound for a planar law with two columns of transverse derivatives. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {a e r g B S : ℝ} {μ : Measure Plane} [IsFiniteMeasure μ]

open ProbabilityTheory
open scoped ProbabilityTheory

abbrev Point := Columns × Plane
def output (p : Param) (x : Point) := x.2 + move x.1 p
def event (r : ℝ) (x : Point) := {u : Point × Param | dist (output u.2 u.1) (output u.2 x) ≤ r}

theorem event_meas (r : ℝ) (x : Point) : MeasurableSet (event r x) := by
  unfold event output move
  exact measurableSet_le (by fun_prop) measurable_const

variable {σ : Measure Columns} [IsFiniteMeasure σ] {κ : Kernel Columns Plane} [IsFiniteKernel κ]

theorem fibre_event (r : ℝ) (x : Point) (D : Columns) :
    (∫⁻ y, directions (Prod.mk (D,y) ⁻¹' event r x) ∂κ D) =
      (directions.prod (κ D)) (matchSet (D-x.1) x.2 r) := by
  rw [Measure.prod_apply_symm (measurable_matchSet ..)]
  refine lintegral_congr fun y => ?_
  congr 1
  ext p
  change dist (output p (D,y)) (output p x) ≤ r ↔ ‖y-x.2+move (D-x.1) p‖ ≤ r
  rw [dist_eq_norm]
  have e : output p (D,y)-output p x = y-x.2+move (D-x.1) p := by
    simp only [output,move,Prod.fst_sub,Prod.snd_sub,smul_sub];abel
  rw [e]

variable {L : ℝ}

theorem fixed_target (hr : 0 < r) (hg : 0 < g) (hs : 0 ≤ S) (hB : 0 ≤ B)
    (cap : ∀ D, BallCap (κ D) r B) (strip : ∀ D, StripCap (κ D) (2*r) S)
    (mass : σ univ ≤ 1) (x : Point)
    (close : σ (ball x.1 g) ≤ ENNReal.ofReal L) (hl : 0 ≤ L) :
    ((σ ⊗ₘ κ).prod directions) (event r x) ≤ ENNReal.ofReal (B*L+(4*r/g)*S) := by
  let A := ball x.1 g
  let H := ENNReal.ofReal ((4*r/g)*S)
  rw [Measure.prod_apply (event_meas ..),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (event_meas ..))]
  refine le_trans (b:=∫⁻ D, A.indicator (fun _ => ENNReal.ofReal B) D + H ∂σ)
    (lintegral_mono ?_) ?_
  · intro D
    dsimp only
    rw [fibre_event (κ:=κ) r x D]
    by_cases h : D ∈ A
    · rw [indicator_of_mem h]
      exact le_add_right (always (cap D) _ _)
    · apply le_add_left
      apply separated hr hg (strip D)
      rwa [← dist_eq_norm,← not_lt,← mem_ball]
  · have ma : MeasurableSet A := measurableSet_ball
    rw [lintegral_add_right _ measurable_const,lintegral_indicator ma,setLIntegral_const,
      lintegral_const,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hB]
    exact add_le_add (mul_le_mul_right close _) ((mul_le_mul_right mass H).trans_eq (mul_one _))

def pairs (r : ℝ) := {z : Point × Point × Param |
  dist (output z.2.2 z.2.1) (output z.2.2 z.1) ≤ r}

theorem pair_bound (hr : 0 < r) (hg : 0 < g) (hs : 0 ≤ S) (hB : 0 ≤ B)
    (cap : ∀ D, BallCap (κ D) r B) (strip : ∀ D, StripCap (κ D) (2*r) S)
    (mass : σ univ ≤ 1) (close : ∀ D, σ (ball D g) ≤ ENNReal.ofReal L) (hl : 0 ≤ L)
    (ν : Measure Point) [IsProbabilityMeasure ν] :
    (ν.prod ((σ ⊗ₘ κ).prod directions)) (pairs r) ≤ ENNReal.ofReal (B*L+(4*r/g)*S) := by
  have me : MeasurableSet (pairs r) := by
    unfold pairs output move
    exact measurableSet_le (by fun_prop) measurable_const
  rw [Measure.prod_apply me]
  refine le_trans (b:=∫⁻ _ : Point, ENNReal.ofReal (B*L+(4*r/g)*S) ∂ν)
    (lintegral_mono ?_) (by simp)
  exact fun x => fixed_target hr hg hs hB cap strip mass x (close _) hl

end ComplexWeierstrass.Response

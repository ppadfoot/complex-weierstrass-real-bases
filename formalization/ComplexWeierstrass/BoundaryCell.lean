import ComplexWeierstrass.ResponseTypicalCaps

/-! A relative height cell found by integration over its centre. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def area : Measure Plane := (volume : Measure ℝ).prod volume
instance : SigmaFinite area := by unfold area;infer_instance

theorem area_ball (y : Plane) {p : ℝ} (hp : 0 < p) :
    area (closedBall y p) = ENNReal.ofReal ((2*p)^2) := by
  rcases y with ⟨x,y⟩
  rw [area,← closedBall_prod_same,Measure.prod_prod,Real.volume_closedBall,Real.volume_closedBall,
    sq,ENNReal.ofReal_mul (show 0 ≤ 2*p by positivity),ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num)]

theorem average_ball (μ : Measure Plane) [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) :
    (∫⁻ y, μ (closedBall y p) ∂area) = ENNReal.ofReal ((2*p)^2*μ.real univ) := by
  let T := {z : Plane × Plane | dist z.2 z.1 ≤ p}
  have me : MeasurableSet T :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have eq (z : Plane) : (fun y => (y,z)) ⁻¹' T = closedBall z p := by
    ext y
    change dist z y ≤ p ↔ dist y z ≤ p
    rw [dist_comm]
  change (∫⁻ y, μ (Prod.mk y ⁻¹' T) ∂area) = _
  rw [← Measure.prod_apply me,Measure.prod_apply_symm me]
  simp_rw [eq,area_ball _ hp]
  rw [lintegral_const,ENNReal.ofReal_mul (sq_nonneg _),Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]

def budget (W R d : ℝ) := (R^2*W+1)/d

theorem budget_pos {W R d : ℝ} (hW : 0 ≤ W) (hd : 0 < d) : 0 < budget W R d := by
  unfold budget;positivity

theorem relative_cell (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p R d : ℝ} (hp : 0 < p) (hR : 0 < R) (hd : 0 < d) (big : d ≤ μ.real univ) :
    ∃ y : Plane, ν.real (closedBall y (R*p)) <
      budget (ν.real univ) R d * μ.real (closedBall y p) := by
  by_contra! h
  let C := budget (ν.real univ) R d
  have pC : 0 < C := budget_pos measureReal_nonneg hd
  have h₁ : ∀ y, ENNReal.ofReal C * μ (closedBall y p) ≤ ν (closedBall y (R*p)) := by
    intro y
    have H := ENNReal.ofReal_le_ofReal (h y)
    rw [ENNReal.ofReal_mul pC.le,Measure.real_def,Measure.real_def,ENNReal.ofReal_toReal
      (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top ν _)] at H
    exact H
  have h₂ := lintegral_mono (μ:=area) h₁
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,average_ball μ hp,average_ball ν (mul_pos hR hp),
    ← ENNReal.ofReal_mul pC.le,ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg _) measureReal_nonneg)] at h₂
  have h₃ : C*d ≤ R^2*ν.real univ := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2*p)^2)).mp
    calc
      _ ≤ C*((2*p)^2*μ.real univ) := by
        rw [← mul_assoc, mul_comm ((2*p)^2),mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left big (sq_nonneg _)) pC.le
      _ ≤ _ := h₂.trans_eq (by ring)
  rw [show C*d = R^2*ν.real univ+1 from div_mul_cancel₀ _ hd.ne'] at h₃
  linarith

end ComplexWeierstrass.Boundary

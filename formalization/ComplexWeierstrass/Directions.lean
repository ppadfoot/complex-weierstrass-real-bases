import ComplexWeierstrass.SliceLaw

/-! A two-parameter family of planes with uniform transversality. -/
noncomputable section
namespace ComplexWeierstrass.Slicing
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

abbrev Param := ℝ × ℝ
def project (p : Param) (z : Space) := z.2.re + p.1*z.1 + p.2*z.2.im
theorem continuous_project : Continuous (Function.uncurry project) := by
  unfold Function.uncurry project
  fun_prop

theorem project_cont (p : Param) : Continuous (project p) :=
  continuous_project.comp (continuous_const.prodMk continuous_id)

def unitLaw : Measure ℝ := volume.restrict (Icc 1 2)
instance : IsProbabilityMeasure unitLaw := ⟨by
  rw [unitLaw,Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num⟩

def directions : Measure Param := unitLaw.prod unitLaw
instance : IsProbabilityMeasure directions := by unfold directions; infer_instance

theorem params_mem : ∀ᵐ p ∂directions, p.1 ∈ Icc (1:ℝ) 2 ∧ p.2 ∈ Icc (1:ℝ) 2 := by
  unfold directions unitLaw
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem affine_strip {D r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hD : r ≤ 12*|D|)
    (c : ℝ) (A : Set ℝ) (sub : ∀ x ∈ A, |c+x*D| ≤ t) :
    unitLaw A ≤ ENNReal.ofReal (24*t/r) := by
  have hd : 0 < |D| := by linarith
  have hi : A ⊆ closedBall (-c/D) (12*t/r) := by
    intro x hx
    rw [mem_closedBall,Real.dist_eq]
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [← abs_mul, sub_mul,div_mul_cancel₀ _ (abs_pos.mp hd),sub_neg_eq_add, add_comm]
    apply (sub x hx).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left hD ht.le]
  refine ((Measure.restrict_le_self (μ := volume) _).trans
    (measure_mono hi)).trans_eq ?_
  rw [Real.volume_closedBall]
  congr 1
  ring

private theorem close_bound {z w : Space} {p : Param} (hp : p.1 ∈ Icc (1:ℝ) 2)
    (hp' : p.2 ∈ Icc (1:ℝ) 2) {t : ℝ} (h : dist (project p w) (project p z) ≤ t) :
    dist w z ≤ t+3*|w.1-z.1|+3*|w.2.im-z.2.im| := by
  rw [Real.dist_eq] at h
  have ht := (abs_nonneg _).trans h
  have hr : |w.2.re-z.2.re| ≤ t+2*|w.1-z.1|+2*|w.2.im-z.2.im| := by
    rw [show w.2.re-z.2.re = project p w-project p z - p.1*(w.1-z.1) -
      p.2*(w.2.im-z.2.im) by unfold project;ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h ?_)) ?_)
    · rw [abs_mul,abs_of_nonneg (by linarith [hp.1] : 0 ≤ p.1)]
      exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (by linarith [hp'.1] : 0 ≤ p.2)]
      exact mul_le_mul_of_nonneg_right hp'.2 (abs_nonneg _)
  rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm]
  refine max_le (by linarith [abs_nonneg (w.1-z.1),abs_nonneg (w.2.im-z.2.im)])
    ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  rw [Complex.sub_re,Complex.sub_im]
  linarith [abs_nonneg (w.1-z.1)]

theorem transverse {z w : Space} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : r ≤ dist w z) :
    directions {p | dist (project p w) (project p z) ≤ t} ≤ ENNReal.ofReal (24*t/r) := by
  let A := {p : Param | dist (project p w) (project p z) ≤ t}
  have ma : MeasurableSet A := by
    unfold A project
    apply measurableSet_le <;> fun_prop
  by_cases hx : r ≤ 12*|w.1-z.1|
  · change unitLaw.prod unitLaw A ≤ _
    rw [Measure.prod_apply_symm ma]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (24*t/r)) (fun y => ?_)).trans_eq
      (by simp)
    apply affine_strip hr ht hx (w.2.re-z.2.re+y*(w.2.im-z.2.im))
    intro x hx'
    change dist (project (x,y) w) (project (x,y) z) ≤ t at hx'
    rw [Real.dist_eq] at hx'
    convert hx' using 2
    unfold project;dsimp;ring
  by_cases hy : r ≤ 12*|w.2.im-z.2.im|
  · change unitLaw.prod unitLaw A ≤ _
    rw [Measure.prod_apply ma]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (24*t/r)) (fun x => ?_)).trans_eq
      (by simp)
    apply affine_strip hr ht hy (w.2.re-z.2.re+x*(w.1-z.1))
    intro y hy'
    change dist (project (x,y) w) (project (x,y) z) ≤ t at hy'
    rw [Real.dist_eq] at hy'
    convert hy' using 2
    unfold project;dsimp;ring
  by_cases small : r ≤ 24*t
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr ((one_le_div hr).mpr small))
  have a : ∀ᵐ p ∂directions, p ∉ A := by
    filter_upwards [params_mem] with p hp
    intro hA
    linarith [close_bound hp.1 hp.2 (show dist (project p w) (project p z) ≤ t from hA)]
  exact (measure_eq_zero_iff_ae_notMem.mpr a).trans_le bot_le

end ComplexWeierstrass.Slicing

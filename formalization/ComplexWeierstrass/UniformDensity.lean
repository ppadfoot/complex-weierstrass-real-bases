import ComplexWeierstrass.MeanCollision
import ComplexWeierstrass.BallRestriction

/-! Simultaneous Frostman restrictions for the time marginal and the
conditional height measures. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Slicing
open scoped ENNReal Topology ProbabilityTheory

variable {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {s d : ℝ} {μ : Measure Y} [IsProbabilityMeasure μ]

def good (μ : Measure Y) (s : ℝ) (j : ℕ) :=
  {y | ∀ k ≥ j, μ (ball y (2*rad k)) ≤ ENNReal.ofReal ((2*rad k)^s)}

omit [SecondCountableTopology Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
theorem good_mono (μ : Measure Y) (s : ℝ) : Monotone (good μ s) :=
  fun _ _ h _ hp k hk => hp k (h.trans hk)

theorem measurable_good {U : Type*} [MeasurableSpace U] (κ : Kernel U Y)
    [IsFiniteKernel κ] (s : ℝ) (j : ℕ) :
    MeasurableSet {z : U × Y | z.2 ∈ good (κ z.1) s j} := by
  change MeasurableSet {z : U × Y | ∀ k ≥ j, κ z.1 (ball z.2 (2*rad k)) ≤
    ENNReal.ofReal ((2*rad k)^s)}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le ?_ measurable_const
  have H : MeasurableSet {p : (U × Y) × Y | dist p.2 p.1.2 < 2*rad k} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ:=Kernel.prodMkRight Y κ) H

theorem good_meas (μ : Measure Y) [IsFiniteMeasure μ] (s : ℝ) (j : ℕ) :
    MeasurableSet (good μ s j) :=
  measurable_prodMk_left (x:=()) (measurable_good (Kernel.const Unit μ) s j)

omit [SecondCountableTopology Y] [BorelSpace Y] in
theorem good_full (hs : 0 ≤ s) (h : s=0 ∨ (s < d ∧ SmallBalls μ d)) :
    ∀ᵐ y ∂μ, ∃ j, y ∈ good μ s j := by
  rcases h with rfl|⟨hsd,h⟩
  · exact .of_forall fun _ => ⟨0,fun _ _ => by
      rw [Real.rpow_zero,ENNReal.ofReal_one];exact prob_le_one⟩
  filter_upwards [h s hs hsd] with y hy
  obtain ⟨j,hj⟩ := eventually_atTop.mp (rad_zero.eventually
    ((scale_zero (by norm_num : (0:ℝ) < 2)).eventually hy))
  exact ⟨j,fun k hk => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hj k hk))⟩

omit [SecondCountableTopology Y] in
theorem good_bound (μ : Measure Y) [IsProbabilityMeasure μ] (hs : 0 ≤ s)
    (j : ℕ) (y : Y) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (μ.restrict (good μ s j)) (ball y r) ≤ ENNReal.ofReal (Fibres.cost s j*r^s) := by
  rw [Measure.restrict_apply measurableSet_ball]
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one hr hr'
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let A := ball y r ∩ good μ s j
  by_cases h : A.Nonempty
  · obtain ⟨v,hv⟩ := h
    rcases le_or_gt j k with hj|hj
    · have hB := hv.2 k hj
      have sub : A ⊆ ball v (2*rad k) := by
        intro u hu
        apply mem_ball.mpr
        have hvr : dist v y < r := hv.1
        have hur : dist u y < r := hu.1
        unfold rad
        linarith [dist_triangle_right u v y]
      refine ((measure_mono sub).trans hB).trans (ENNReal.ofReal_le_ofReal ?_)
      have cmp : 2*rad k ≤ 4*r := by
        rw [pow_succ] at hk
        unfold rad;linarith
      have hp := rad_pos k
      have hi := rad_pos j
      refine (Real.rpow_le_rpow (by positivity) cmp hs).trans ?_
      rw [Real.mul_rpow (by norm_num) hr.le]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · refine (show μ A ≤ 1 from prob_le_one).trans (ENNReal.one_le_ofReal.mpr ?_)
      have hp := rad_pos j
      have hi : 1 ≤ (rad j)⁻¹*r := by
        rw [le_inv_mul_iff₀ hp,mul_one]
        exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num) hj).trans hk.le
      have he := Real.one_le_rpow hi hs
      rw [Real.mul_rpow (by positivity) hr.le] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity))
  · change μ A ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

def cap (κ : Kernel ℝ Plane) [IsMarkovKernel κ] (s : ℝ) (j : ℕ) : Kernel ℝ Plane where
  toFun x := (κ x).restrict (good (κ x) s j)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A mA => ?_
    simp only [Measure.restrict_apply mA]
    exact Kernel.measurable_kernel_prodMk_left (κ:=κ)
      ((measurable_snd mA).inter (measurable_good κ s j))

variable (κ : Kernel ℝ Plane) [IsMarkovKernel κ]

instance (s : ℝ) (j : ℕ) : IsFiniteKernel (cap κ s j) :=
  ⟨1,by norm_num,fun x => (Measure.restrict_le_self _).trans prob_le_one⟩

theorem cap_apply (s : ℝ) (j : ℕ) (x : ℝ) :
    cap κ s j x = (κ x).restrict (good (κ x) s j) := rfl

theorem cap_bound (hs : 0 ≤ s) (j : ℕ) (R : ℝ) (hR : 1 ≤ R) (x : ℝ) :
    bound (cap κ s j x) R ((Fibres.cost s j + 1)*2^s * R^(-s)) := by
  have hr := zero_lt_one.trans_le hR
  have hmass : (cap κ s j x).real univ ≤ 1 := by
    rw [cap_apply,Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top ((Measure.restrict_le_self _).trans
      prob_le_one)).trans_eq ENNReal.toReal_one
  refine ⟨hmass,fun z => ?_⟩
  have hp := Fibres.cost_pos s j
  rw [Real.rpow_neg hr.le,← Real.inv_rpow hr.le, mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  rcases le_or_gt (2*R⁻¹) 1 with h|h
  · have sub : box z R⁻¹ ⊆ ball z (2*R⁻¹) := by
      intro p h
      rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
      obtain ⟨⟨a,b⟩,c,d⟩ := h
      have h' := inv_pos.mpr hr
      constructor <;> constructor <;> linarith
    refine (measureReal_mono sub).trans ?_
    have he := good_bound (κ x) hs j z _ (by positivity) h
    rw [cap_apply,Measure.real_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    gcongr;linarith
  · exact ((measureReal_mono (subset_univ _)).trans hmass).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow h.le hs))

end ComplexWeierstrass.Shear

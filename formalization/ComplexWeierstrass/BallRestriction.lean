import ComplexWeierstrass.LiftDensity

/-! A measurable common restriction for Frostman estimates on balls.
Both the observation and the input density may depend on the parameter. -/
noncomputable section
namespace ComplexWeierstrass.Fibres
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Slicing
open scoped ENNReal ProbabilityTheory Topology

def BallBound (μ : Measure Plane) (B s : ℝ) : Prop :=
  ∀ y : Plane, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (ball y r) ≤ ENNReal.ofReal (B*r^s)

def length : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure length := ⟨by simp [length]⟩

variable {X : Type*} [MeasurableSpace X] {Z : X → ℝ → Plane}

def ballSet (Z : X → ℝ → Plane) (s : ℝ) (j : ℕ) :=
  {p : X × ℝ | ∀ k ≥ j, (length.map (Z p.1)) (ball (Z p.1 p.2) (2*rad k)) ≤
    ENNReal.ofReal ((2*rad k)^s)}

theorem measurable_ballSet (hZ : Measurable (Function.uncurry Z)) (s : ℝ) (j : ℕ) :
    MeasurableSet (ballSet Z s j) := by
  unfold ballSet
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le ?_ measurable_const
  have H : MeasurableSet {p : (X × ℝ) × ℝ | dist (Z p.1.1 p.2) (Z p.1.1 p.1.2) < 2*rad k} :=
    measurableSet_lt ((hZ.comp (measurable_fst.fst.prodMk measurable_snd)).dist
      (hZ.comp measurable_fst)) measurable_const
  simp only [Measure.map_apply hZ.of_uncurry_left measurableSet_ball]
  exact measurable_measure_prodMk_left (ν:=length) H

omit [MeasurableSpace X] in
theorem ballSet_mono (Z : X → ℝ → Plane) (s : ℝ) : Monotone (ballSet Z s) :=
  fun _ _ h _ hp k hk => hp k (h.trans hk)

theorem ballSet_full (hZ : Measurable (Function.uncurry Z)) {s d : ℝ} (hs : 0 ≤ s)
    (x : X) (h : s=0 ∨ (s < d ∧ SmallBalls (length.map (Z x)) d)) :
    ∀ᵐ u ∂length, ∃ j, (x,u) ∈ ballSet Z s j := by
  rcases h with rfl|⟨hsd,h⟩
  · have hm : IsProbabilityMeasure (length.map (Z x)) :=
      Measure.isProbabilityMeasure_map hZ.of_uncurry_left.aemeasurable
    exact .of_forall fun _ => ⟨0,fun _ _ => by
      rw [Real.rpow_zero,ENNReal.ofReal_one];exact prob_le_one⟩
  · filter_upwards [ae_of_ae_map hZ.of_uncurry_left.aemeasurable (h s hs hsd)] with u hu
    obtain ⟨j,hj⟩ := eventually_atTop.mp (rad_zero.eventually
      ((scale_zero (by norm_num : (0:ℝ) < 2)).eventually hu))
    refine ⟨j,fun k hk => ?_⟩
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hj k hk))

def cost (s : ℝ) (j : ℕ) := (4:ℝ)^s + ((rad j)⁻¹)^s

theorem cost_pos (s : ℝ) (j : ℕ) : 0 < cost s j := by
  have := rad_pos j
  unfold cost
  positivity

theorem ballSet_bound (hZ : Measurable (Function.uncurry Z)) {s : ℝ} (hs : 0 ≤ s)
    (x : X) (j : ℕ) (y : Plane) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    length (Z x ⁻¹' ball y r ∩ {u | (x,u) ∈ ballSet Z s j}) ≤
      ENNReal.ofReal (cost s j*r^s) := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one hr hr'
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let A := Z x ⁻¹' ball y r ∩ {u | (x,u) ∈ ballSet Z s j}
  by_cases h : A.Nonempty
  · obtain ⟨v,hv⟩ := h
    rcases le_or_gt j k with hj|hj
    · have hB := hv.2 k hj
      rw [Measure.map_apply hZ.of_uncurry_left measurableSet_ball] at hB
      have sub : A ⊆ Z x ⁻¹' ball (Z x v) (2*rad k) := by
        intro u hu
        apply mem_ball.mpr
        have hvr : dist (Z x v) y < r := hv.1
        have hur : dist (Z x u) y < r := hu.1
        unfold rad
        linarith [dist_triangle_right (Z x u) (Z x v) y]
      refine ((measure_mono sub).trans hB).trans (ENNReal.ofReal_le_ofReal ?_)
      have cmp : 2*rad k ≤ 4*r := by
        rw [pow_succ] at hk
        unfold rad;linarith
      have hp := rad_pos k
      have hi := rad_pos j
      refine (Real.rpow_le_rpow (by positivity) cmp hs).trans ?_
      rw [Real.mul_rpow (by norm_num) hr.le]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · refine (show length A ≤ 1 from prob_le_one).trans (ENNReal.one_le_ofReal.mpr ?_)
      have hp := rad_pos j
      have hi : 1 ≤ (rad j)⁻¹*r := by
        rw [le_inv_mul_iff₀ hp,mul_one]
        exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num) hj).trans hk.le
      have he := Real.one_le_rpow hi hs
      rw [Real.mul_rpow (by positivity) hr.le] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity))
  · change length A ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

end ComplexWeierstrass.Fibres

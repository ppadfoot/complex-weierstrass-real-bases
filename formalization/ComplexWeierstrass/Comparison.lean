import ComplexWeierstrass.Targets

/-! Local comparison, including countable non-uniform restrictions. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem local_compare (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      (μ (ball x r)).toReal ≤ C * (ν (ball x (2*r))).toReal := by
  have sup : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ ν,Measure.rnDeriv_lt_top μ ν,sup]
    with x h hf hx
  obtain ⟨C,hC,hc,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
  refine ⟨C,ENNReal.ofReal_pos.mp (bot_le.trans_lt hc),?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with r hr hpos
  have h0 : 0 < r := hpos
  have hp := (Measure.mem_support_iff_forall _).mp hx _ (closedBall_mem_nhds x h0)
  have he := (ENNReal.div_le_iff hp.ne' (measure_ne_top _ _)).mp (le_of_lt hr)
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top ν _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at e
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ball_subset_closedBall)).trans
    (e.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top ν _)
      (measure_mono (closedBall_subset_ball (by linarith : r < 2*r)))) hC))

theorem scaled_zero {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    Tendsto (fun r : ℝ => A*r^a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have H := ((Real.continuous_rpow_const ha.le).continuousAt (x := 0)).tendsto.const_mul A
    simpa [Real.zero_rpow ha.ne'] using
      (H.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hA (Real.rpow_pos_of_pos (show 0 < r from hr) _)

theorem scale_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (fun r : ℝ => A*r) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa only [Real.rpow_one] using scaled_zero hA zero_lt_one

theorem absorb {s t : ℝ} (h : s < t) (C : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, C*r^t ≤ r^s := by
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h)).eventually
    (eventually_ge_atTop C),self_mem_nhdsWithin] with r hr hp
  have h0 : 0 < r := hp
  rw [Real.rpow_sub h0] at hr
  exact (le_div_iff₀ (Real.rpow_pos_of_pos h0 _)).mp hr

/-- Increasing the reference measure costs no exponent at centres sampled
from the old measure. Absolute continuity is unnecessary in this direction. -/
theorem SmallBalls.compare {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ}
    (H : SmallBalls μ d) (ν : Measure X) [IsFiniteMeasure ν] {s : ℝ} (hs : s < d) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (ball x r)).toReal ≤ r^s := by
  by_cases h : s < 0
  · apply Eventually.of_forall
    intro x
    filter_upwards [(tendsto_rpow_neg_nhdsGT_zero h).eventually
      (eventually_ge_atTop (ν univ).toReal)] with r hr
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans hr
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  filter_upwards [local_compare ν μ,H t ((not_lt.mp h).trans ht.le) ht'] with x hx h'
  obtain ⟨C,hC,hc⟩ := hx
  filter_upwards [hc,(scale_zero (by norm_num : (0:ℝ) < 2)).eventually h',
    absorb ht (C*2^t),self_mem_nhdsWithin] with r hr hr' hb hp
  apply hr.trans
  apply (mul_le_mul_of_nonneg_left hr' hC.le).trans
  rwa [Real.mul_rpow (by norm_num) (show 0 ≤ r from le_of_lt hp),← mul_assoc]

theorem SmallBalls.of_ac {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d : ℝ} (H : SmallBalls μ d) (h : ν ≪ μ) : SmallBalls ν d :=
  fun _ _ ht => h.ae_le (H.compare ν ht)

theorem raw_iff {F : ℝ → X} (hf : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) (d : ℝ) :
    SmallBalls (observed F E) d ↔ SmallBalls ((volume.restrict E).map F) d := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hE.measure_lt_top⟩
  let := observed_probability hf hE hp
  exact ⟨fun h => h.of_ac ((Measure.absolutelyContinuous_smul
    (ENNReal.inv_ne_zero.mpr (hE.measure_lt_top (μ := volume)).ne)).map hf.measurable),
    fun h => h.of_ac (Measure.smul_absolutelyContinuous.map hf.measurable)⟩

end ComplexWeierstrass

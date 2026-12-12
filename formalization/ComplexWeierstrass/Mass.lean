import ComplexWeierstrass.Local
import ComplexWeierstrass.Dimension
import Mathlib.MeasureTheory.Measure.Support

/-! From small balls to Hausdorff dimension and exact dimensionality.
The closed-ball argument generalizes Weierstrass.DimensionFromMeasure. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter Weierstrass
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def SmallBalls (μ : Measure X) (d : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < d → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
    (μ (ball x r)).toReal ≤ r^s

def Exact (μ : Measure X) (d : ℝ) : Prop := ∀ᵐ z ∂μ, LocalRate μ z d

omit [BorelSpace X] in
private theorem open_ball_mass_eventually {μ : Measure X} {x : X} {s d : ℝ}
    (hd : Tendsto (fun r : ℝ => Real.log (μ (Metric.ball x r)).toReal / Real.log r)
      (𝓝[>] 0) (𝓝 d)) (hs : s < d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (Metric.ball x r)).toReal ≤ r ^ s := by
  filter_upwards [hd.eventually (eventually_gt_nhds hs), Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with r hr hr01
  by_cases hm : (μ (Metric.ball x r)).toReal = 0
  · rw [hm]
    exact Real.rpow_nonneg hr01.1.le _
  · have hpos := (ENNReal.toReal_nonneg (a := μ (Metric.ball x r))).lt_of_ne' hm
    apply (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hr01.1 _)).mp
    rw [Real.log_rpow hr01.1]
    exact ((lt_div_iff_of_neg (Real.log_neg hr01.1 hr01.2)).mp hr).le

omit [BorelSpace X] in
private theorem closed_ball_mass_of_open_bounds (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {s δ r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hrδ : r < δ)
    (hb : ∀ a ∈ Ioo 0 δ, (μ (Metric.ball x a)).toReal ≤ a ^ s) :
    μ (Metric.closedEBall x (ENNReal.ofReal r)) ≤ ENNReal.ofReal r ^ s := by
  rw [Metric.closedEBall_ofReal hr, ENNReal.ofReal_rpow_of_nonneg hr hs]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x r))]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => (μ (Metric.closedBall x r)).toReal)
    (b := 𝓝[>] r) tendsto_const_nhds
    ((Real.continuous_rpow_const hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT hrδ] with a ha
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Metric.closedBall_subset_ball ha.1))).trans (hb a ⟨hr.trans_lt ha.1, ha.2⟩)

/-- For a finite Borel measure on a metric space, every set with positive outer mass
has Hausdorff dimension at least the exact dimension of the measure. -/
theorem SmallBalls.le_dimH {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ}
    (hd : SmallBalls μ d) {G : Set X} (hG : μ G ≠ 0) : ENNReal.ofReal d ≤ dimH G := by
  by_contra! h
  obtain ⟨v, h₁, h₂⟩ := exists_between h
  lift v to ℝ≥0 using h₂.ne_top
  have hvd : (v : ℝ) < d := ENNReal.coe_lt_ofReal.mp h₂
  have hv : (v : ℝ≥0∞) ≤ dimH G := by
    let q : ℝ := 1/2
    have hq : 0 < q := by norm_num [q]
    have hq' : q < 1 := by norm_num [q]
    apply le_dimH_from_ae_eventual_mass μ hG v (fun n => ENNReal.ofReal (q^n))
      (fun n => ENNReal.ofReal_pos.mpr (pow_pos hq _))
    filter_upwards [hd v v.2 hvd] with x hh
    intro _
    obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hq'
    refine ⟨n, ?_⟩
    intro R hR
    have hRfin := (hR.trans_lt ENNReal.ofReal_lt_top).ne
    have hR' : R.toReal < δ :=
      ((ENNReal.toReal_le_toReal hRfin ENNReal.ofReal_ne_top).mpr hR).trans_lt
        (by simpa only [ENNReal.toReal_ofReal (pow_pos hq n).le] using hn)
    have res := closed_ball_mass_of_open_bounds μ x v.2 ENNReal.toReal_nonneg hR'
      (fun a ha => hb ha)
    rwa [ENNReal.ofReal_toReal hRfin] at res
  exact (not_lt_of_ge hv) h₁


omit [BorelSpace X] in
theorem Exact.smallBalls {μ : Measure X} {d : ℝ} (h : Exact μ d) : SmallBalls μ d :=
  fun _ _ hs => h.mono (fun _ hx => open_ball_mass_eventually hx hs)

omit [BorelSpace X] in
theorem SmallBalls.exact [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {d : ℝ} (hd : 0 < d) (lo : SmallBalls μ d) (up : ∀ᵐ x ∂μ, LocalUpper μ x d) :
    Exact μ d := by
  have all : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 ≤ (q:ℝ) → (q:ℝ) < d →
      ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball x r)).toReal ≤ r^(q:ℝ) := by
    apply ae_all_iff.mpr
    intro q
    by_cases h : 0 ≤ (q:ℝ) ∧ (q:ℝ) < d
    · exact (lo q h.1 h.2).mono fun _ hz _ _ => hz
    · exact .of_forall fun _ hq hq' => (h ⟨hq,hq'⟩).elim
  have sup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [all,up,sup] with x hx hu hs
  apply tendsto_order.mpr
  constructor
  · intro s h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt h hd)
    filter_upwards [hx q (le_max_right _ _ |>.trans hq.le) hq',
      Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r H hr
    apply lt_of_lt_of_le ((le_max_left _ _).trans_lt hq)
    apply (le_div_iff_of_neg (Real.log_neg hr.1 hr.2)).mpr
    have hm := (Measure.mem_support_iff_forall _).mp hs _ (ball_mem_nhds x hr.1)
    have hlog := Real.log_le_log (ENNReal.toReal_pos hm.ne' (measure_ne_top μ _)) H
    rwa [Real.log_rpow hr.1] at hlog
  · intro s h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    exact (hu t ht).mono fun _ h' => h'.trans_lt ht'

theorem observed_image_mass {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    observed F E (F '' E) ≠ 0 := by
  have h := Measure.le_map_apply_image (μ := lengthLaw E) hF.measurable.aemeasurable E
  rw [lengthLaw,Measure.smul_apply,Measure.restrict_apply_self,smul_eq_mul,
    ENNReal.inv_mul_cancel hp (hE.measure_lt_top (μ := volume)).ne] at h
  exact ne_of_gt (zero_lt_one.trans_le h)

/-- Projection on time controls small balls independently of the vertical map. -/
theorem time_smallBalls {f : ℝ → ℂ} (hf : Continuous f) (E : Set ℝ) :
    SmallBalls (observed (track f) E) 1 := by
  intro s _ hs
  have ht : Continuous (track f) := continuous_id.prodMk hf
  let A := (volume E)⁻¹
  have lim := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hs)
  apply Eventually.of_forall
  intro p
  filter_upwards [lim.eventually (eventually_ge_atTop (A.toReal * 2)),self_mem_nhdsWithin]
    with r h hr
  have hr0 : 0 < r := hr
  have sub : track f ⁻¹' ball p r ⊆ ball p.1 r := by
    intro x hx
    have h' := mem_ball.mp hx
    rw [Prod.dist_eq] at h'
    exact mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) h')
  have m : observed (track f) E (ball p r) ≤ A * ENNReal.ofReal (2*r) := by
    rw [observed,Measure.map_apply ht.measurable measurableSet_ball,
      lengthLaw,Measure.smul_apply,smul_eq_mul,← Real.volume_ball p.1 r]
    exact mul_le_mul_right (Measure.restrict_le_self _ |>.trans (measure_mono sub)) _
  by_cases ha : A = ∞
  · have ez : volume E = 0 := ENNReal.inv_eq_top.mp ha
    have z : volume.restrict E = 0 := Measure.restrict_eq_zero.mpr ez
    simp only [observed,lengthLaw,z,smul_zero,Measure.map_zero,Measure.coe_zero,
      Pi.zero_apply,ENNReal.toReal_zero]
    exact Real.rpow_nonneg hr0.le _
  have lt := ENNReal.mul_ne_top ha (ENNReal.ofReal_ne_top (r := 2*r))
  apply (ENNReal.toReal_mono lt m).trans
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← mul_assoc]
  rw [Real.rpow_sub hr0,Real.rpow_one] at h
  exact (le_div_iff₀ hr0).mp h

end ComplexWeierstrass

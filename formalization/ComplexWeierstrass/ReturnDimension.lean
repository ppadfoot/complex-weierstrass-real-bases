import ComplexWeierstrass.StationaryRate

/-! Exact dimensionality of the planar height for an ergodic phase law.
The full-measure set of phases is common to all finite time restrictions. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer Takagi
open scoped ENNReal Topology

variable {b l L : ℝ}

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X] [ProperSpace X]

def Geo (μ : Measure X) (l L : ℝ) : Prop :=
  ∀ᵐ y ∂μ, Tendsto (fun n : ℕ => -Real.log (μ.real (closedBall y (l^n))) / n) atTop (𝓝 L)

variable {μ ν : Measure X} [IsFiniteMeasure ν]

theorem Geo.of_ac [IsLocallyFiniteMeasure μ] (H : Geo μ l L) (hp : 0 < l) (hl : l < 1) (h : ν ≪ μ) :
    Geo ν l L := by
  have ht : Tendsto (fun n : ℕ => l^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl,
      .of_forall fun _ => pow_pos hp _⟩
  have ha : ∀ᵐ y ∂μ, y ∈ μ.support := Measure.support_mem_ae
  have hb : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
  filter_upwards [h.ae_le H,h.ae_le (Besicovitch.ae_tendsto_rnDeriv ν μ),
    h.ae_le (Measure.rnDeriv_lt_top ν μ),Measure.rnDeriv_pos h,h.ae_le ha,hb]
    with y hy hd hf hz hμ hν
  have p := ENNReal.toReal_pos hz.ne' hf.ne
  have limit := (((ENNReal.tendsto_toReal hf.ne).comp (hd.comp ht)).log p.ne').div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := hy.sub limit
  rw [sub_zero] at hh
  refine hh.congr fun n => ?_
  have pν : 0 < ν.real (closedBall y (l^n)) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hν _
      (closedBall_mem_nhds _ (pow_pos hp n))).ne' (measure_ne_top _ _)
  have pμ : 0 < μ.real (closedBall y (l^n)) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hμ _
      (closedBall_mem_nhds _ (pow_pos hp n))).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  simp only [Function.comp_apply, ENNReal.toReal_div,← Measure.real_def]
  rw [Real.log_div pν.ne' pμ.ne']
  ring

omit [ProperSpace X] [HasBesicovitchCovering X] [BorelSpace X] in
theorem Geo.exact [IsFiniteMeasure μ] (H : Geo μ l L) (hp : 0 < l) (hl : l < 1) :
    Exact μ (L/(-Real.log l)) := by
  filter_upwards [H,ae_positive_balls μ] with y hy hz
  apply dimension_of_geometric_rate μ y zero_lt_one hp hl
  · intro n
    exact (hz _ (by positivity)).trans_le (measure_mono ball_subset_closedBall)
  · simpa only [one_mul,Measure.real_def] using hy

theorem weighted_image (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) {V : PhaseTorus}
    (H : ∀ᵐ x ∂volume, Tendsto (scales b l (V+phaseOrbit b x)) atTop (𝓝 L)) :
    Geo ((time 1 0).map (planar b l V)) l L := by
  let _ := time_finite le_rfl 0
  let F := planar b l V
  let M := (time 1 0).map F
  have hm := measurable_planar b l V
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  let f (n : ℕ) (y : Plane) := -Real.log (M.real (closedBall y (l^n))) / n
  have hm' (n : ℕ) : Measurable (f n) := by
    have H : MeasurableSet {z : Plane × Plane | dist z.2 z.1 ≤ l^n} :=
      measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
    exact (measurable_measure_prodMk_left (ν:=M) H).ennreal_toReal.log.neg.div_const _
  have mg := measurableSet_tendsto (𝓝 L) hm' (l:=atTop)
  apply (ae_map_iff hm.aemeasurable mg).mpr
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le H] with x hx
  let S (n : ℕ) := band F x (l^n)
  have he (n : ℕ) : mass b l (V+phaseOrbit b x) (l^n) = (time 1 x).real (S n) :=
    recentered_mass hb hl hl' V x (l^n) 1
  have hpos (n : ℕ) : 0 < volume (S n) := by
    have pp := mass_positive hb hl hl' (pow_pos hl₀ n) (V+phaseOrbit b x)
    rw [he] at pp
    by_contra! h
    have h0 := withDensity_absolutelyContinuous volume (fun y => ENNReal.ofReal (weight 1 x y))
      (le_zero_iff.mp h)
    exact pp.ne' (by rw [Measure.real_def,time,h0,ENNReal.toReal_zero])
  have eq (n : ℕ) : M.real (closedBall (F x) (l^n)) = (time 1 0).real (S n) := by
    unfold M
    rw [Measure.real_def,Measure.map_apply hm measurableSet_closedBall]
    rfl
  let u (n : ℕ) := Real.log ((time 1 x).real (S n)) - Real.log ((time 1 0).real (S n))
  have bound (n : ℕ) : |u n| ≤ max (slack 1 x 0) (slack 1 0 x) := by
    have m := band_meas hm x (l^n)
    unfold u
    rw [abs_le]
    constructor
    · linarith [log_distort le_rfl 0 x m (hpos n), le_max_right (slack 1 x 0) (slack 1 0 x)]
    · linarith [log_distort le_rfl x 0 m (hpos n), le_max_left (slack 1 x 0) (slack 1 0 x)]
  have he' := hx.add (bounded_zero bound)
  rw [add_zero] at he'
  change Tendsto (fun n => f n (F x)) _ _
  refine he'.congr fun n => ?_
  unfold f
  rw [scales,he,eq]
  unfold u
  ring

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem exact_height (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν ≪ volume →
      Exact (ν.map (planar b l V)) (rate P b l/(-Real.log l)) := by
  let _ := time_finite le_rfl 0
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  filter_upwards [centres hb hl hl' erg inv] with V hV
  intro ν _ hac
  have h := weighted_image hb hl hl' hV
  exact (h.of_ac hp hl' ((hac.trans (time_equiv 1 0)).map (measurable_planar b l V))).exact hp hl'

end ComplexWeierstrass.Return

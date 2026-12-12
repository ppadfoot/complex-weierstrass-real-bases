import ComplexWeierstrass.TailWindow

/-! Differentiation for the return ratio, first at fixed rational
centres in time and then at the sampled centre. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer
open scoped ENNReal Topology

variable {a b : ℝ} {S : Set ℝ}

theorem mass_pos (ha : 1 ≤ a) (x : ℝ) (hp : 0 < volume S) : 0 < (time a x).real S := by
  let _ := time_finite ha x
  exact ENNReal.toReal_pos (mt (fun h => time_equiv a x h) hp.ne') (measure_ne_top _ _)

theorem squeeze (hb : 1 < b) (x : ℝ) (mS : MeasurableSet S) :
    (time b x).real S ≤ (time 1 x).real S ∧
    (time 1 x).real S ≤ b^2 * (time b x).real S := by
  rw [time_apply b x mS,time_apply 1 x mS,← integral_const_mul]
  have hi := (weight_int hb.le x).indicator mS
  have hj := (weight_int le_rfl x).indicator mS
  constructor
  · apply integral_mono hi hj
    intro y
    by_cases h : y ∈ S
    · simpa only [indicator_of_mem h] using (weight_squeeze hb x y).1
    · simp [indicator_of_notMem h]
  · apply integral_mono hj (hi.const_mul _)
    intro y
    by_cases h : y ∈ S
    · simpa only [indicator_of_mem h] using (weight_squeeze hb x y).2
    · simp [indicator_of_notMem h]

def info (b x : ℝ) (S : Set ℝ) :=
  Real.log b + Real.log ((time b x).real S) - Real.log ((time 1 x).real S)

theorem info_bounded (hb : 1 < b) (x : ℝ) (mS : MeasurableSet S) (hp : 0 < volume S) :
    |info b x S| ≤ Real.log b := by
  have hb' := zero_lt_one.trans hb
  have h₁ := mass_pos hb.le x hp
  have h₂ := mass_pos le_rfl x hp
  have he := squeeze hb x mS
  have lo := Real.log_le_log h₂ he.2
  rw [Real.log_mul (by positivity) h₁.ne',Real.log_pow] at lo
  norm_num at lo
  unfold info
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_log h₁ he.1]⟩

theorem log_distort (ha : 1 ≤ a) (x z : ℝ) (mS : MeasurableSet S) (hp : 0 < volume S) :
    Real.log ((time a x).real S) ≤ slack a x z + Real.log ((time a z).real S) := by
  have h := Real.log_le_log (mass_pos ha x hp) (distort ha x z mS)
  rwa [Real.log_mul (Real.exp_pos _).ne' (mass_pos ha z hp).ne',Real.log_exp] at h

theorem info_distort (hb : 1 < b) (x z : ℝ) (mS : MeasurableSet S) (hp : 0 < volume S) :
    |info b x S - info b z S| ≤ slack b x z + slack 1 x z := by
  have eq (a : ℝ) : slack a z x = slack a x z := by
    rw [slack,slack,← neg_sub x z,mul_neg,abs_neg,neg_sq]
  have h₁ := log_distort hb.le z x mS hp
  have h₂ := log_distort le_rfl z x mS hp
  rw [eq] at h₁ h₂
  unfold info
  rw [abs_le]
  constructor <;> linarith [log_distort hb.le x z mS hp,log_distort le_rfl x z mS hp]

def band (F : ℝ → Plane) (x r : ℝ) := F ⁻¹' closedBall (F x) r

theorem band_meas {F : ℝ → Plane} (h : Measurable F) (x r : ℝ) :
    MeasurableSet (band F x r) := h measurableSet_closedBall

theorem density_fixed (hb : 1 < b) (F : ℝ → Plane) (hF : Measurable F)
    (x₀ : ℝ) :
    ∀ᵐ x ∂volume, ∃ d : ℝ, Tendsto (fun r => info b x₀ (band F x r)) (𝓝[>] 0) (𝓝 d) := by
  let _ := time_finite hb.le x₀
  let _ := time_finite le_rfl x₀
  let ν := (time 1 x₀).map F
  let μ := (time b x₀).map F
  have H := (Besicovitch.ae_tendsto_rnDeriv μ ν).and
    ((Measure.rnDeriv_lt_top μ ν).and (Measure.support_mem_ae (μ:=ν)))
  filter_upwards [(time_equiv 1 x₀).ae_le (ae_of_ae_map hF.aemeasurable H)]
    with x hx
  obtain ⟨hd,hf,hx⟩ := hx
  have ht := (ENNReal.tendsto_toReal hf.ne).comp hd
  have eq (r : ℝ) : ((μ (closedBall (F x) r))/(ν (closedBall (F x) r))).toReal =
      (time b x₀).real (band F x r) / (time 1 x₀).real (band F x r) := by
    rw [ENNReal.toReal_div,Measure.real_def,Measure.real_def,band,
      ← Measure.map_apply hF measurableSet_closedBall,← Measure.map_apply hF measurableSet_closedBall]
  simp only [Function.comp_def,eq] at ht
  have pos (r : ℝ) (hr : 0 < r) : 0 < (time 1 x₀).real (band F x r) := by
    rw [Measure.real_def,band,← Measure.map_apply hF measurableSet_closedBall]
    exact ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall _).mp hx _ (closedBall_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  have lower (r : ℝ) (hr : 0 < r) :
      1/b^2 ≤ (time b x₀).real (band F x r) / (time 1 x₀).real (band F x r) := by
    have := zero_lt_one.trans hb
    rw [div_le_div_iff₀ (by positivity) (pos r hr),one_mul,mul_comm _ (b^2)]
    exact (squeeze hb x₀ (band_meas hF x r)).2
  have limit : 0 < (μ.rnDeriv ν (F x)).toReal := by
    have := zero_lt_one.trans hb
    exact lt_of_lt_of_le (by positivity : 0 < 1/b^2)
      (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hr => lower _ hr))
  refine ⟨_, ((ht.log limit.ne').const_add (Real.log b)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  have p := pos r hr
  have q : 0 < (time b x₀).real (band F x r) := by
    have h := p.trans_le (squeeze hb x₀ (band_meas hF x r)).2
    exact pos_of_mul_pos_right h (sq_nonneg _)
  rw [Real.log_div q.ne' p.ne',info]
  ring

end ComplexWeierstrass.Return

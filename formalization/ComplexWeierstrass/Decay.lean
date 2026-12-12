import ComplexWeierstrass.ReturnCriterion

/-! Algebra of exponential rates with eventually positive values. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

structure Decay (u : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < u n
  lim : Tendsto (fun n : ℕ => -Real.log (u n) / n) atTop (𝓝 a)

variable {u v : ℕ → ℝ} {a b c : ℝ}

theorem Decay.change (h : Decay u a) (e : a = b) : Decay u b := e ▸ h

theorem Decay.constant (ha : 0 < a) : Decay (fun _ => a) 0 :=
  ⟨.of_forall fun _ => ha,tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

theorem Decay.geom (ha : 0 < a) : Decay (fun n => a^n) (-Real.log a) := by
  refine ⟨.of_forall (pow_pos ha),tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.log_pow]
  field_simp

def target (a : ℝ) (n : ℕ) := Real.exp (-a)^n

theorem Decay.goal (a : ℝ) : Decay (target a) a :=
  (geom (Real.exp_pos (-a))).change (by simp)

theorem Decay.multiply (h : Decay u a) (k : Decay v b) :
    Decay (fun n => u n * v n) (a+b) := by
  refine ⟨(h.pos.and k.pos).mono fun _ hz => mul_pos hz.1 hz.2,(h.lim.add k.lim).congr' ?_⟩
  filter_upwards [h.pos,k.pos] with n hn hm
  rw [Real.log_mul hn.ne' hm.ne']
  ring

theorem Decay.power (h : Decay u a) (t : ℝ) : Decay (fun n => u n ^ t) (a*t) := by
  refine ⟨h.pos.mono fun _ hx => Real.rpow_pos_of_pos hx _,(h.lim.mul_const t).congr' ?_⟩
  filter_upwards [h.pos] with n hn
  rw [Real.log_rpow hn]
  ring

theorem Decay.inv (h : Decay u a) : Decay (fun n => (u n)⁻¹) (-a) := by
  simpa only [Real.rpow_neg_one,mul_neg_one] using h.power (-1)

theorem Decay.scale (h : Decay u a) (hc : 0 < c) : Decay (fun n => c*u n) a :=
  ((constant hc).multiply h).change (zero_add a)

theorem Decay.div_const (h : Decay u a) (hc : 0 < c) : Decay (fun n => u n/c) a := by
  simpa only [div_eq_inv_mul] using h.scale (inv_pos.mpr hc)

theorem Decay.lt (h : Decay u a) (k : Decay v b) (e : b < a) :
    ∀ᶠ n in atTop, u n < v n := by
  filter_upwards [k.lim.eventually_lt h.lim e,h.pos,k.pos,eventually_gt_atTop 0] with n hn hu hv hp
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  exact (Real.log_lt_log_iff hu hv).mp (neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right hp').mp hn))

theorem Decay.zero (h : Decay u a) (ha : 0 < a) : Tendsto u atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun _ hl =>
    h.pos.mono fun _ hx => hl.trans hx,fun _ hb => h.lt (constant hb) ha⟩,h.pos⟩

theorem Decay.resample (h : Decay u a) (hc : 0 < c) :
    Decay (fun n : ℕ => u ⌊c*n⌋₊) (a*c) := by
  have ha := tendsto_nat_floor_mul_atTop c hc
  have hb : Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have he := (tendsto_nat_floor_div_atTop.comp hb).mul_const c
  rw [one_mul] at he
  refine ⟨ha.eventually h.pos,((h.lim.comp ha).mul he).congr' ?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hn'
  have hp : (0:ℝ) < ⌊c*n⌋₊ := by exact_mod_cast hn
  have ht : (0:ℝ) < n := by exact_mod_cast hn'
  simp only [Function.comp_apply]
  field_simp

theorem Decay.ball {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {x : X} {t : ℝ} (h : Decay u a) (ha : 0 < a)
    (H : LocalRate μ x t) (p : ∀ r : ℝ, 0 < r → 0 < μ (closedBall x r)) :
    Decay (fun n => μ.real (closedBall x (u n))) (a*t) := by
  have go {v : ℕ → ℝ} (k : Decay v a) :
      Tendsto (fun n : ℕ => -Real.log (μ.real (Metric.ball x (v n))) / n) atTop (𝓝 (a*t)) := by
    unfold LocalRate at H
    refine (k.lim.mul (H.comp (k.zero ha))).congr' ?_
    filter_upwards [(k.zero ha).eventually (Ioo_mem_nhdsGT zero_lt_one)] with n hn
    have ne := (Real.log_neg hn.1 hn.2).ne
    simp only [Function.comp_apply,Measure.real_def]
    field_simp
  have hz {r : ℝ} (hr : 0 < r) := (p _ (half_pos hr)).trans_le
    (measure_mono (closedBall_subset_ball (half_lt_self hr)))
  refine ⟨h.pos.mono fun _ hn => ENNReal.toReal_pos (p _ hn).ne' (measure_ne_top μ _),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (go (h.scale (by norm_num : (0:ℝ) < 2)))
    (go h) ?_ ?_
  · filter_upwards [h.pos] with n hn
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (ENNReal.toReal_pos (p _ hn).ne' (measure_ne_top μ _))
      (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (closedBall_subset_ball (by linarith)))))) (by positivity)
  · filter_upwards [h.pos] with n hn
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (ENNReal.toReal_pos (hz hn).ne' (measure_ne_top μ _))
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ball_subset_closedBall)))) (by positivity)

end ComplexWeierstrass.Return

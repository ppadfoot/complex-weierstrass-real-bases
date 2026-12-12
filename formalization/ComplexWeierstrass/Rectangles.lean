import ComplexWeierstrass.ReturnCriterion
import ComplexWeierstrass.MovingVisits

/-! Asymptotics in rectangles shrinking at two possibly different rates. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer Takagi
open scoped ENNReal Topology

variable {b l q t : ℝ} {V : PhaseTorus}

theorem ball_rate {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {x : X} (H : LocalRate μ x t) (hq : 0 < q) (hq' : q < 1)
    {C : ℝ} (hc : 0 < C) :
    Tendsto (fun n : ℕ => -Real.log (μ.real (ball x (C*q^n))) / n)
      atTop (𝓝 (t*(-Real.log q))) := by
  have ht : Tendsto (fun n : ℕ => C*q^n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun _ => mul_pos hc (pow_pos hq _)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  have hs : Tendsto (fun n : ℕ => -Real.log (C*q^n)/n) atTop (𝓝 (-Real.log q)) := by
    have hz : Tendsto (fun n : ℕ => -Real.log C/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hw := hz.sub_const (Real.log q)
    rw [zero_sub] at hw
    refine hw.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.log_mul hc.ne' (pow_pos hq _).ne',Real.log_pow]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    ring
  unfold LocalRate at H
  refine ((H.comp ht).mul hs).congr' ?_
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with n hn
  have hn' := (Real.log_neg hn.1 hn.2).ne
  simp only [Function.comp_apply,Measure.real_def]
  rw [← mul_div_assoc, mul_neg, div_mul_cancel₀ _ hn']

theorem closed_rate {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {x : X} (H : LocalRate μ x t)
    (pos : ∀ r : ℝ, 0 < r → 0 < μ (closedBall x r)) (hq : 0 < q) (hq' : q < 1) :
    Tendsto (fun n : ℕ => -Real.log (μ.real (closedBall x (q^n))) / n)
      atTop (𝓝 (t*(-Real.log q))) := by
  have hi := ball_rate H hq hq' (C:=1) zero_lt_one
  simp only [one_mul] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (ball_rate H hq hq' (C:=2) (by norm_num)) hi
  · intro n
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (ENNReal.toReal_pos (pos _ (pow_pos hq n)).ne' (measure_ne_top μ _))
      (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (closedBall_subset_ball (by linarith [pow_pos hq n])))))) (by positivity)
  · intro n
    have hz := (pos _ (half_pos (pow_pos hq n))).trans_le
      (measure_mono (closedBall_subset_ball (half_lt_self (pow_pos hq n))))
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (ENNReal.toReal_pos hz.ne' (measure_ne_top μ _))
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ball_subset_closedBall)))) (by positivity)

theorem iterated_zoom (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) (u : ℝ) :
    planar b l V u = l^n • planar b l (phaseShift^[n] V) (b^n*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih,planar_zoom hb hl hl' (phaseShift^[n] V),smul_smul,
      Function.iterate_succ_apply',pow_succ,pow_succ' b,mul_assoc]

def rectangle (b l : ℝ) (V : PhaseTorus) (x r s : ℝ) :=
  imageLaw b l V (Icc (x-r) (x+r)) (closedBall (planar b l V x) s)

theorem rectangle_zoom (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) (x s : ℝ) :
    rectangle b l V x (b⁻¹^n) (l^n*s) =
    ENNReal.ofReal (b⁻¹^n) *
      window b l (phaseShift^[n] (V+phaseOrbit b x)) (closedBall 0 s) := by
  have hp := zero_lt_one.trans hb
  have h := (inv_pos.mpr hp).trans hl
  have hn := pow_pos hp n
  have hs := Real.volume_preimage_mul_left hn.ne'
  simp only [abs_of_pos (inv_pos.mpr hn)] at hs
  unfold rectangle window imageLaw
  rw [Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall),
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall),
    ← measure_preimage_add volume x,inv_pow,← hs]
  congr 1
  ext u
  simp only [mem_preimage,mem_inter_iff,mem_closedBall,dist_eq_norm,sub_zero,mem_Icc,
    ← planar_recenter hb hl hl' V x u]
  rw [iterated_zoom hb hl hl' (V+phaseOrbit b x) n u,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos h n),mul_le_mul_iff_right₀ (pow_pos h n)]
  have he := mul_inv_cancel₀ hn.ne'
  constructor
  · rintro ⟨H,h₁,h₂⟩
    exact ⟨H,by nlinarith [mul_le_mul_of_nonneg_left h₁ hn.le],
      by nlinarith [mul_le_mul_of_nonneg_left h₂ hn.le]⟩
  · rintro ⟨H,h₁,h₂⟩
    refine ⟨H,(mul_le_mul_iff_right₀ hn).mp ?_,(mul_le_mul_iff_right₀ hn).mp ?_⟩ <;> linarith


theorem rectangle_mono (b l : ℝ) (V : PhaseTorus) (x : ℝ) {r r' s s' : ℝ}
    (hr : r ≤ r') (hs : s ≤ s') :
    rectangle b l V x r s ≤ rectangle b l V x r' s' := by
  unfold rectangle imageLaw
  rw [Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall),
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall)]
  exact measure_mono (inter_subset_inter (preimage_mono (closedBall_subset_closedBall hs))
    (Icc_subset_Icc (by linarith) (by linarith)))

def observation (b l q : ℝ) (n : ℕ) (V : PhaseTorus) :=
  Real.log b + (-Real.log ((window b l V).real (closedBall 0 (q^n))) / n)

theorem observation_meas (b l q : ℝ) (n : ℕ) : Measurable (observation b l q n) := by
  have hm : Measurable (Function.uncurry (planar b l)) :=
    Fibres.measurable_family b l measurable_id
  have he (V : PhaseTorus) : observation b l q n V =
      Real.log b + -Real.log ((volume.restrict (Icc (-1:ℝ) 1)).real (hit b l V (q^n))) / n := by
    rw [observation,window,imageLaw,Measure.real_def,Measure.map_apply
      (measurable_planar ..) measurableSet_closedBall]
    rfl
  rw [funext he]
  exact measurable_const.add ((measurable_measure_prodMk_left (ν:=volume.restrict (Icc (-1:ℝ) 1))
    (hm (measurableSet_closedBall (x:=(0 : Plane)) (ε:=q^n)))).ennreal_toReal.log.neg.div_const (n:ℝ))

theorem rectangle_pos (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hq : 0 < q) (V : PhaseTorus) (x : ℝ) (n : ℕ) :
    0 < rectangle b l V x (b⁻¹^n) ((l*q)^n) := by
  rw [mul_pow,rectangle_zoom hb hl hl']
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (pow_pos (inv_pos.mpr (zero_lt_one.trans hb)) _)).ne'
    (positive_origin hb hl hl' _ (pow_pos hq n)).ne'

theorem rectangle_finite (b l : ℝ) (V : PhaseTorus) (x r s : ℝ) :
    rectangle b l V x r s ≠ ⊤ := by
  unfold rectangle imageLaw
  exact measure_ne_top _ _

theorem observation_eq (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hq : 0 < q)
    (V : PhaseTorus) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * observation b l q n (phaseShift^[n] (V+phaseOrbit b x)) =
      -Real.log (rectangle b l V x (b⁻¹^n) ((l*q)^n)).toReal := by
  have hi := inv_pos.mpr (zero_lt_one.trans hb)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mul_pow,rectangle_zoom hb hl hl',ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hi n).le,
    Real.log_mul (pow_pos hi n).ne' (ENNReal.toReal_pos
      (positive_origin hb hl hl' _ (pow_pos hq n)).ne' (measure_ne_top _ _)).ne',
    Real.log_pow,Real.log_inv,observation,Measure.real_def]
  field_simp
  ring


theorem moving_mono (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hq : 0 < q)
    (hq' : q < 1) (V : PhaseTorus) :
    MonotoneOn (fun n : ℕ => (n:ℝ)*observation b l q n (phaseShift^[n] V)) (Ioi 0) := by
  intro i hi j hj hij
  have H (k : ℕ) (hk : k ∈ Ioi 0) := observation_eq hb hl hl' hq V 0 (n:=k) hk
  simp only [map_zero,add_zero] at H
  simp only [H i hi,H j hj]
  have hb₀ := inv_pos.mpr (zero_lt_one.trans hb)
  have hl₀ := hb₀.trans hl
  have hs : l*q ≤ 1 := (mul_le_of_le_one_right hl₀.le hq'.le).trans hl'.le
  exact neg_le_neg (Real.log_le_log
    (ENNReal.toReal_pos (rectangle_pos hb hl hl' hq V 0 j).ne' (rectangle_finite _ _ _ _ _ _))
    (ENNReal.toReal_mono (rectangle_finite _ _ _ _ _ _) (rectangle_mono _ _ _ _
      (pow_le_pow_of_le_one hb₀.le (inv_lt_one_of_one_lt₀ hb).le hij)
      (pow_le_pow_of_le_one (mul_pos hl₀ hq).le hs hij))))

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem moving_rate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hq : 0 < q)
    (hq' : q < 1) (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, Tendsto (fun n => observation b l q n (phaseShift^[n] V)) atTop
      (𝓝 (Real.log b + exponent P b l * (-Real.log q))) := by
  have ht := (height_test (d:=1) hb hl hl' erg inv).mp
    (.of_forall fun V => Fibres.bilateral_lower hb hl hl' V)
  have p := mul_pos (zero_lt_one.trans_le ht) (neg_pos.mpr (Real.log_neg hq hq'))
  refine moving_limit erg (observation_meas b l q) ?_ (add_pos (Real.log_pos hb) p)
    (moving_mono hb hl hl' hq hq')
  filter_upwards [exact_origin hb hl hl' erg inv] with V hV
  exact (closed_rate hV (fun _ => positive_origin hb hl hl' V) hq hq').const_add (Real.log b)

/-- Joint mass with time radius b^(-n) and height radius (λq)^n.
The typical time need not be sampled from a particular fixed interval. -/
theorem rectangle_rate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hq : 0 < q)
    (hq' : q < 1) (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, ∀ᵐ x ∂volume,
      Tendsto (fun n : ℕ => -Real.log (rectangle b l V x (b⁻¹^n) ((l*q)^n)).toReal / n)
        atTop (𝓝 (Real.log b + exponent P b l * (-Real.log q))) := by
  let A := {V | Tendsto (fun n => observation b l q n (phaseShift^[n] V)) atTop
      (𝓝 (Real.log b + exponent P b l * (-Real.log q)))}
  have ma : MeasurableSet A := measurableSet_tendsto _ (l:=atTop)
    (fun n => (observation_meas b l q n).comp (phaseShift.continuous.measurable.iterate n))
  have hc : Continuous (phaseOrbit b) :=
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_const.mul continuous_id)
  have me : MeasurableSet {z : PhaseTorus × ℝ | z.1+phaseOrbit b z.2 ∈ A} :=
    (measurable_fst.add (hc.measurable.comp measurable_snd)) ma
  have hh : ∀ᵐ V ∂P, ∀ᵐ x ∂volume, V+phaseOrbit b x ∈ A := by
    apply (Measure.ae_ae_comm me).mpr
    apply ae_of_all
    intro x
    let z : phaseGroup b := ⟨phaseOrbit b x,(phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
    exact (inv z).quasiMeasurePreserving.ae (moving_rate hb hl hl' hq hq' erg inv)
  filter_upwards [hh] with V hV
  filter_upwards [hV] with x hx
  unfold A at hx
  simp only [mem_ofPred_eq] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← observation_eq hb hl hl' hq V x hn]
  field_simp

end ComplexWeierstrass.Return

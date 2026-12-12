import ComplexWeierstrass.ReturnDimension

/-! The common exponent also holds at the origin of the unweighted
two-sided return, for almost every phase. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer Takagi
open scoped ENNReal Topology

variable {b l L : ℝ} {V : PhaseTorus}

def window (b l : ℝ) (V : PhaseTorus) := imageLaw b l V (Icc (-1) 1)

instance (b l : ℝ) (V : PhaseTorus) : IsFiniteMeasure (window b l V) := by
  unfold window imageLaw;infer_instance

theorem at_centre (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (x r : ℝ) :
    window b l (V+phaseOrbit b x) (closedBall 0 r) =
      imageLaw b l V (Icc (x-1) (x+1)) (closedBall (planar b l V x) r) := by
  unfold window imageLaw
  rw [Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall),
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall)]
  conv_rhs => rw [← measure_preimage_add volume x]
  congr 1
  ext u
  simp only [mem_preimage,mem_inter_iff,mem_closedBall,planar_recenter hb hl hl',
    dist_eq_norm,sub_zero,mem_Icc]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨h,by constructor <;> linarith⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨h,by constructor <;> linarith⟩

theorem sample_interval (hp : 0 < l) (hl' : l < 1) (b : ℝ)
    (H : Geo ((time 1 0).map (planar b l V)) l L)
    {a c : ℝ} (ha : a ≤ 0) (hc : 1 ≤ c) :
    ∀ᵐ x ∂Fibres.length, (∀ r : ℝ, 0 < r →
        0 < imageLaw b l V (Icc a c) (closedBall (planar b l V x) r)) ∧
      Tendsto (fun n : ℕ => -Real.log ((imageLaw b l V (Icc a c)).real
        (closedBall (planar b l V x) (l^n))) / n) atTop (𝓝 L) := by
  let _ := time_finite le_rfl 0
  let ν := volume.restrict (Icc a c)
  let F := planar b l V
  have hm := measurable_planar b l V
  have he : ν ≪ time 1 0 := (show ν ≪ volume from Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (time_equiv 1 0)
  have he' := H.of_ac hp hl' (he.map hm)
  have hν : Fibres.length ≤ ν := Measure.restrict_mono (Icc_subset_Icc ha hc) le_rfl
  apply (Measure.absolutelyContinuous_of_le hν).ae_le
  filter_upwards [ae_of_ae_map hm.aemeasurable he',
    ae_of_ae_map (μ:=ν) hm.aemeasurable (ae_positive_balls (ν.map F))] with x hx hx'
  exact ⟨fun r hr => (hx' r hr).trans_le (measure_mono ball_subset_closedBall),hx⟩

def sequence (b l : ℝ) (V : PhaseTorus) (n : ℕ) :=
  -Real.log ((window b l V).real (closedBall 0 (l^n))) / n

theorem origin_sample (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (H : Geo ((time 1 0).map (planar b l V)) l L) :
    ∀ᵐ x ∂Fibres.length, Tendsto (sequence b l (V+phaseOrbit b x)) atTop (𝓝 L) := by
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  filter_upwards [sample_interval hp hl' b H le_rfl le_rfl,
    sample_interval hp hl' b H (by norm_num : (-1:ℝ) ≤ 0) (by norm_num : (1:ℝ) ≤ 2),
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx hy hz
  have h₁ : imageLaw b l V (Icc 0 1) ≤ imageLaw b l V (Icc (x-1) (x+1)) :=
    Measure.map_mono (Measure.restrict_mono (Icc_subset_Icc (by linarith [hz.2])
      (by linarith [hz.1])) le_rfl) (measurable_planar ..)
  have h₂ : imageLaw b l V (Icc (x-1) (x+1)) ≤ imageLaw b l V (Icc (-1) 2) :=
    Measure.map_mono (Measure.restrict_mono (Icc_subset_Icc (by linarith [hz.1])
      (by linarith [hz.2])) le_rfl) (measurable_planar ..)
  have fin (a c : ℝ) : IsFiniteMeasure (imageLaw b l V (Icc a c)) := by
    unfold imageLaw;infer_instance
  let _ := fin 0 1
  let _ := fin (x-1) (x+1)
  let _ := fin (-1) 2
  have h₃ (n : ℕ) := hx.1 _ (pow_pos hp n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hy.2 hx.2
  · intro n
    rw [sequence,Measure.real_def,at_centre hb hl hl']
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (ENNReal.toReal_pos ((h₃ n).trans_le (h₁ _)).ne' (measure_ne_top _ _))
        (ENNReal.toReal_mono (measure_ne_top _ _) (h₂ _)))) (Nat.cast_nonneg _)
  · intro n
    rw [sequence,Measure.real_def,at_centre hb hl hl']
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (ENNReal.toReal_pos (h₃ n).ne' (measure_ne_top _ _))
        (ENNReal.toReal_mono (measure_ne_top _ _) (h₁ _)))) (Nat.cast_nonneg _)



theorem measurable_sequence (b l : ℝ) (n : ℕ) :
    Measurable (fun V => sequence b l V n) := by
  have hm : Measurable (Function.uncurry (planar b l)) :=
    Fibres.measurable_family b l measurable_id
  have he (V : PhaseTorus) : sequence b l V n =
      -Real.log ((volume.restrict (Icc (-1:ℝ) 1)).real (hit b l V (l^n))) / n := by
    rw [sequence,window,imageLaw,Measure.real_def,Measure.map_apply
      (measurable_planar ..) measurableSet_closedBall]
    rfl
  simp_rw [he]
  exact (measurable_measure_prodMk_left (ν:=volume.restrict (Icc (-1:ℝ) 1))
    (hm (measurableSet_closedBall (x:=(0 : Plane)) (ε:=l^n)))).ennreal_toReal.log.neg.div_const _

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem origin_rate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, Tendsto (sequence b l V) atTop (𝓝 (rate P b l)) := by
  let A := {V | Tendsto (sequence b l V) atTop (𝓝 (rate P b l))}
  have ma : MeasurableSet A := measurableSet_tendsto _ (l:=atTop) (measurable_sequence b l)
  have hc : Continuous (phaseOrbit b) :=
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_const.mul continuous_id)
  have me : MeasurableSet {z : PhaseTorus × ℝ | z.1+phaseOrbit b z.2 ∈ A} :=
    (measurable_fst.add (hc.measurable.comp measurable_snd)) ma
  have H : ∀ᵐ V ∂P, ∀ᵐ x ∂Fibres.length, V+phaseOrbit b x ∈ A :=
    (centres hb hl hl' erg inv).mono fun _ hv =>
      origin_sample hb hl hl' (weighted_image hb hl hl' hv)
  obtain ⟨x,hx⟩ := ((Measure.ae_ae_comm me).mp H).exists
  let z : phaseGroup b := ⟨phaseOrbit b x,(phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  have hi := inv z
  change ∀ᵐ V ∂P, V ∈ A
  rw [← hi.map_eq]
  exact (ae_map_iff hi.measurable.aemeasurable ma).mpr hx

theorem positive_origin (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) {r : ℝ} (hr : 0 < r) :
    0 < window b l V (closedBall 0 r) := by
  obtain ⟨δ,hδ,sub⟩ := uniform_hit hb hl hl' hr
  rw [window,imageLaw,Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall)]
  refine (measure_ball_pos (μ:=volume) (0:ℝ) (by positivity : 0 < min δ 1)).trans_le
    (measure_mono ?_)
  intro x hx
  rw [mem_ball,Real.dist_eq,sub_zero,lt_min_iff] at hx
  refine ⟨sub V ?_,abs_le.mp hx.2.le⟩
  simpa [mem_ball,Real.dist_eq] using hx.1

theorem exact_origin (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, LocalRate (window b l V) 0 (rate P b l/(-Real.log l)) := by
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  filter_upwards [origin_rate hb hl hl' erg inv] with V hV
  apply dimension_of_geometric_rate _ _ zero_lt_one hp hl'
  · exact fun _ => positive_origin hb hl hl' V (by positivity)
  · simp only [one_mul]
    exact hV

end ComplexWeierstrass.Return

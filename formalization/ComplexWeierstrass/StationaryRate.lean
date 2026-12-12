import ComplexWeierstrass.TailScale

/-! A common asymptotic return rate for each ergodic phase law. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer Takagi
open scoped ENNReal Topology

variable {b l : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

def rate (P : Measure PhaseTorus) (b l : ℝ) :=
  ∫ V, limit b l (fun k => l^k) V ∂P

def scales (b l : ℝ) (V : PhaseTorus) (n : ℕ) :=
  -Real.log (mass b l V (l^n)) / n

theorem bounded_zero {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, |u n| ≤ C) :
    Tendsto (fun n => u n / (n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) _
    (show Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro n
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem weighted_rate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, Tendsto (scales b l V) atTop (𝓝 (rate P b l)) := by
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have ht : Tendsto (fun n : ℕ => l^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl',
      .of_forall fun _ => pow_pos hp _⟩
  have hx := ae_step hb hl hl' ht (pow_pos hp) inv
  have hd := ergodic_diagonal_mean erg (step b l (fun n => l^n)) (limit b l (fun n => l^n))
    (fun _ => Real.log b) (step_meas hb l _) (limit_meas hb l _) measurable_const
    (integrable_const _) (ae_of_all _ fun V n =>
      info_bounded hb 0 (hit_meas ..) (hit_pos hb hl hl' (pow_pos hp n) V)) hx
  obtain ⟨C,hC⟩ := bound_log_mass hb hl hl' zero_lt_one
  filter_upwards [hd] with V hV
  have hz := bounded_zero (u:=fun n => Real.log (mass b l (phaseShift^[n] V) 1))
    (fun n => hC _)
  have he := hV.sub hz
  rw [sub_zero] at he
  refine he.congr fun n => ?_
  rw [diagonalMean,telescope hb hl hl',scales]
  ring

theorem centres (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, ∀ᵐ x ∂volume,
      Tendsto (scales b l (V+phaseOrbit b x)) atTop (𝓝 (rate P b l)) := by
  let A := {V | Tendsto (scales b l V) atTop (𝓝 (rate P b l))}
  have ma : MeasurableSet A := by
    refine measurableSet_tendsto (l:=atTop) (f:=fun n V => scales b l V n) _ fun n => ?_
    have hm : Measurable (Function.uncurry (planar b l)) :=
      Fibres.measurable_family b l measurable_id
    let _ := time_finite le_rfl 0
    exact (measurable_measure_prodMk_left (ν:=time 1 0)
      (hm (measurableSet_closedBall (x:=(0 : Plane)) (ε:=l^n)))).ennreal_toReal.log.neg.div_const _
  have hc : Continuous (phaseOrbit b) :=
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_const.mul continuous_id)
  have me : MeasurableSet {z : PhaseTorus × ℝ | z.1+phaseOrbit b z.2 ∈ A} :=
    (measurable_fst.add (hc.measurable.comp measurable_snd)) ma
  apply (Measure.ae_ae_comm me).mpr
  apply ae_of_all
  intro x
  let z : phaseGroup b := ⟨phaseOrbit b x,(phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  exact (inv z).quasiMeasurePreserving.ae (weighted_rate hb hl hl' erg inv)

end ComplexWeierstrass.Return

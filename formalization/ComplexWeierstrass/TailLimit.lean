import ComplexWeierstrass.TailDensity

/-! The sampled shift may depend on the very fibre being differentiated.
Approximation by rational centres works with a radius-independent error. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer
open scoped ENNReal Topology

variable {b l : ℝ}

theorem moving_centre (hb : 1 < b) (F : ℝ → Plane) (hF : Measurable F)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) (hr' : ∀ n, 0 < r n) :
    ∀ᵐ x ∂volume, CauchySeq (fun n => info b x (band F x (r n))) := by
  let _ := time_finite le_rfl 0
  have H := ae_all_iff.mpr (fun z : ℚ => density_fixed hb F hF z)
  have sup : ∀ᵐ x ∂time 1 0, F x ∈ ((time 1 0).map F).support :=
    ae_of_ae_map hF.aemeasurable Measure.support_mem_ae
  filter_upwards [H,(time_equiv 1 0).ae_le sup] with x hx hx'
  have pos (n : ℕ) : 0 < volume (band F x (r n)) := by
    have hh := (Measure.mem_support_iff_forall _).mp hx' _ (closedBall_mem_nhds _ (hr' n))
    rw [Measure.map_apply hF measurableSet_closedBall] at hh
    exact pos_of_ne_zero fun h => hh.ne' (withDensity_absolutelyContinuous _ _ h)
  rw [Metric.cauchySeq_iff]
  intro ε he
  have hc : Continuous (fun z => slack b x z + slack 1 x z) := by
    unfold slack;fun_prop
  have h0 : slack b x x + slack 1 x x < ε/3 := by
    simp [slack];positivity
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds h0))
  obtain ⟨z,hz⟩ := Rat.denseRange_cast.exists_dist_lt x hd
  have hsl : slack b x z + slack 1 x z < ε/3 := hδ (by rw [dist_comm];exact hz)
  have he' (n : ℕ) : |info b x (band F x (r n)) - info b z (band F x (r n))| < ε/3 :=
    (info_distort hb x z (band_meas hF x _) (pos n)).trans_lt hsl
  obtain ⟨d,hz'⟩ := hx z
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hz'.comp hr).cauchySeq (ε/3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hm' := hN m hm n hn
  simp only [Function.comp_apply,Real.dist_eq] at hm' ⊢
  rw [abs_lt] at hm' ⊢
  constructor <;> linarith [abs_lt.mp (he' m),abs_lt.mp (he' n)]

theorem planar_recenter (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (x u : ℝ) :
    planar b l (V+phaseOrbit b x) u = planar b l V (x+u)-planar b l V x := by
  have eq : offset (V + phaseOrbit b x) = offset V + phaseOrbit b x := by
    funext j
    simp only [offset,Pi.add_apply];abel
  simp only [planar,eq,recenter hb hl hl',Prod.mk_sub_mk]

def hit (b l : ℝ) (V : PhaseTorus) (r : ℝ) :=
  planar b l V ⁻¹' closedBall (0 : Plane) r

theorem hit_meas (b l : ℝ) (V : PhaseTorus) (r : ℝ) : MeasurableSet (hit b l V r) :=
  measurable_planar b l V measurableSet_closedBall

theorem recentered_mass (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (x r a : ℝ) :
    (time a 0).real (hit b l (V+phaseOrbit b x) r) =
    (time a x).real (band (planar b l V) x r) := by
  rw [time_apply _ _ (hit_meas ..),time_apply _ _ (band_meas (measurable_planar ..) x r),
    ← integral_add_left_eq_self (μ:=volume) ((band (planar b l V) x r).indicator (weight a x)) x]
  apply integral_congr_ae
  filter_upwards with u
  have eq : u ∈ hit b l (V+phaseOrbit b x) r ↔ x+u ∈ band (planar b l V) x r := by
    simp only [hit,band,mem_preimage,mem_closedBall,planar_recenter hb hl hl',dist_eq_norm,sub_zero]
  by_cases hu : u ∈ hit b l (V+phaseOrbit b x) r
  · rw [indicator_of_mem hu,indicator_of_mem (eq.mp hu)]
    simp [weight]
  · rw [indicator_of_notMem hu,indicator_of_notMem (mt eq.mpr hu)]

def step (b l : ℝ) (r : ℕ → ℝ) (n : ℕ) (V : PhaseTorus) :=
  info b 0 (hit b l V (r n))

theorem step_meas (hb : 1 < b) (l : ℝ) (r : ℕ → ℝ) (n : ℕ) : Measurable (step b l r n) := by
  have hm : Measurable (Function.uncurry (planar b l)) :=
    Fibres.measurable_family b l measurable_id
  have he (a : ℝ) (ha : 1 ≤ a) : Measurable (fun V => (time a 0).real (hit b l V (r n))) := by
    let _ := time_finite ha 0
    exact (measurable_measure_prodMk_left (ν:=time a 0)
      (hm (measurableSet_closedBall (x:=(0 : Plane)) (ε:=r n)))).ennreal_toReal
  exact (measurable_const.add (he b hb.le).log).sub (he 1 le_rfl).log



def limit (b l : ℝ) (r : ℕ → ℝ) (V : PhaseTorus) :=
  limsup (fun n => step b l r n V) atTop

theorem limit_meas (hb : 1 < b) (l : ℝ) (r : ℕ → ℝ) : Measurable (limit b l r) :=
  Measurable.limsup (step_meas hb l r)

theorem ae_step (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) (hr' : ∀ n, 0 < r n)
    {P : Measure PhaseTorus} [IsProbabilityMeasure P]
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, Tendsto (fun n => step b l r n V) atTop (𝓝 (limit b l r V)) := by
  let A := {V | Tendsto (fun n => step b l r n V) atTop (𝓝 (limit b l r V))}
  have ma : MeasurableSet A := by
    have eq : A = {V | Tendsto (fun n => step b l r n V - limit b l r V) atTop (𝓝 0)} := by
      ext V
      exact tendsto_iff_norm_sub_tendsto_zero.trans tendsto_zero_iff_norm_tendsto_zero.symm
    rw [eq]
    exact measurableSet_tendsto _ fun n => (step_meas hb l r n).sub (limit_meas hb l r)
  have hc : Continuous (phaseOrbit b) :=
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_const.mul continuous_id)
  have me : MeasurableSet {z : PhaseTorus × ℝ | z.1+phaseOrbit b z.2 ∈ A} :=
    (measurable_fst.add (hc.measurable.comp measurable_snd)) ma
  have H : ∀ᵐ V ∂P, ∀ᵐ x ∂volume, V+phaseOrbit b x ∈ A := by
    apply ae_of_all
    intro V
    filter_upwards [moving_centre hb _ (measurable_planar b l V) hr hr'] with x hx
    have eq (n : ℕ) : step b l r n (V+phaseOrbit b x) =
        info b x (band (planar b l V) x (r n)) := by
      simp only [step,info,recentered_mass hb hl hl']
    have ch : CauchySeq (fun n => step b l r n (V+phaseOrbit b x)) := by
      simpa only [eq] using hx
    obtain ⟨d,hd⟩ := cauchySeq_tendsto_of_complete ch
    change Tendsto _ _ (𝓝 (limsup (fun n => step b l r n (V+phaseOrbit b x)) atTop))
    rwa [hd.limsup_eq]
  obtain ⟨x,hx⟩ := ((Measure.ae_ae_comm me).mp H).exists
  let z : phaseGroup b := ⟨phaseOrbit b x,(phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  have hi := inv z
  change ∀ᵐ V ∂P, V ∈ A
  rw [← hi.map_eq]
  exact (ae_map_iff hi.measurable.aemeasurable ma).mpr hx

end ComplexWeierstrass.Return

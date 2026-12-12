import ComplexWeierstrass.Select
import ComplexWeierstrass.VerticalRate

/-! Stationary height estimates supply open tests for simultaneous
returns. Exact dimensionality of the height law is not required. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Weierstrass.StripProof Set Metric Filter MeasureTheory
open scoped ENNReal Topology

def StationaryHeight (b l d : ℝ) : Prop :=
  ∀ P ∈ stationaryLaws b, ∀ᵐ V ∂(P : Measure PhaseTorus),
    SmallBalls (imageLaw b l V (Icc 0 1)) d

def passes (b l C t : ℝ) (q : ℕ) :=
  {V | avg b l (C*l^q) V < Real.exp (-(q*t*(-Real.log l)))/4}

theorem passes_open {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (C t : ℝ) (q : ℕ) : IsOpen (passes b l C t q) :=
  isOpen_lt (continuous_avg hb hl hl' _) continuous_const

theorem zoom_zero (b : ℝ) (V : PhaseTorus) (x : ℝ) :
    zoom b V 0 x = V + phaseOrbit b x := by
  funext i
  simp only [zoom,Nat.cast_zero,add_zero,Pi.add_apply,phaseOrbit,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,add_comm]

theorem recenter {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (x u : ℝ) :
    circleIncrement b l (V + phaseOrbit b x) u =
      circleIncrement b l V (x+u)-circleIncrement b l V x := by
  rw [zoom_scale hb hl hl' V 0,zoom_zero]
  simp

private theorem compare_return {b l C δ : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hp : 0 < δ) (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    volume (returns b l (V + phaseOrbit b x) (2*(C*δ))) ≤
      imageLaw b l V (Icc (-1) 2) (ball (planar b l V x) ((2*C+1)*δ)) := by
  unfold imageLaw
  have hm := measurable_planar b l V
  rw [Measure.map_apply hm measurableSet_ball,Measure.restrict_apply (hm measurableSet_ball)]
  conv_rhs => rw [← measure_preimage_add volume x]
  apply measure_mono
  rintro u ⟨hu,h₁,h₂⟩
  have eq : offset (V + phaseOrbit b x) = offset V + phaseOrbit b x := by
    funext j
    simp only [offset,Pi.add_apply];abel
  rw [eq,recenter hb hl hl'] at h₂
  rw [recenter hb hl hl'] at h₁
  refine ⟨mem_ball.mpr ?_,?_⟩
  · rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    change |circleIncrement b l V (x+u)-circleIncrement b l V x| < _ ∧
      |circleIncrement b l (offset V) (x+u)-circleIncrement b l (offset V) x| < _
    constructor <;> linarith
  · change x+u ∈ Icc (-1:ℝ) 2
    exact ⟨by linarith [hx.1,hu.1],by linarith [hx.2,hu.2]⟩

private theorem physical_passes {b l C d t : ℝ} (hb : 1 < b) (hl : b⁻¹ < l)
    (hl' : l < 1) (hC : 0 < C) (ht : t < d) {V : PhaseTorus}
    (H : SmallBalls (imageLaw b l V (Icc 0 1)) d) :
    ∀ᵐ x ∂Fibres.length, ∀ᶠ q : ℕ in atTop, V+phaseOrbit b x ∈ passes b l C t q := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have trend : Tendsto (fun q : ℕ => l^q) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hl₀.le hl',
      .of_forall (fun q => pow_pos hl₀ q)⟩
  let μ := imageLaw b l V (Icc (-1) 2)
  have fin (a c : ℝ) : IsFiniteMeasure (imageLaw b l V (Icc a c)) := by
    unfold imageLaw;infer_instance
  let : IsFiniteMeasure μ := fin _ _
  let : IsFiniteMeasure (imageLaw b l V (Icc 0 1)) := fin _ _
  let D := 2*C+1
  have hD : 0 < D := by unfold D;positivity
  have m := measurable_planar b l V
  filter_upwards [ae_of_ae_map (μ:=Fibres.length) m.aemeasurable (H.compare μ hs'),
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx hx'
  filter_upwards [trend.eventually ((scale_zero hD).eventually hx),
    trend.eventually (absorb hs (8*D^s))] with q h h'
  have hp := pow_pos hl₀ q
  have hlower : ENNReal.ofReal (avg b l (C*l^q) (V+phaseOrbit b x)) ≤
      μ (ball (planar b l V x) (D*l^q)) :=
    (sandwich hb hl hl' (mul_pos hC hp) _).2.trans (compare_return hb hl hl' hp V hx')
  have upper := (ENNReal.toReal_mono (measure_ne_top _ _) hlower).trans h
  change _ ≤ (D*l^q)^s at upper
  rw [Real.mul_rpow hD.le hp.le] at upper
  rw [ENNReal.toReal_ofReal' ] at upper
  have hi := (le_max_left _ _).trans upper
  have e : Real.exp (-(q*t*(-Real.log l))) = (l^q)^t := by
    rw [Real.rpow_def_of_pos hp,Real.log_pow];congr 1;ring
  change avg b l (C*l^q) (V+phaseOrbit b x) < Real.exp (-(q*t*(-Real.log l)))/4
  rw [e]
  have h'' : 8*D^s*(l^q)^s ≤ (l^q)^t := h'
  linarith [Real.rpow_pos_of_pos hp t]

theorem stationary_passes {b l C d t : ℝ} (hb : 1 < b) (hl : b⁻¹ < l)
    (hl' : l < 1) (hC : 0 < C) (ht : t < d) (H : StationaryHeight b l d)
    {P : ProbabilityMeasure PhaseTorus} (hP : P ∈ stationaryLaws b) :
    ∀ᵐ V ∂(P : Measure PhaseTorus), ∀ᶠ q : ℕ in atTop, V ∈ passes b l C t q := by
  let A := {V | ∀ᶠ q : ℕ in atTop, V ∈ passes b l C t q}
  have ma : MeasurableSet A := by
    have e : A = ⋃ n, ⋂ q ≥ n, passes b l C t q := by
      ext V
      simp only [A,mem_ofPred,mem_iUnion,mem_iInter,eventually_atTop]
    rw [e]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun q =>
      MeasurableSet.iInter fun _ => (passes_open hb hl hl' _ _ q).measurableSet
  have mp : Continuous (phaseOrbit b) :=
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_const.mul continuous_id)
  have joint : MeasurableSet {z : PhaseTorus × ℝ | z.1+phaseOrbit b z.2 ∈ A} :=
    (measurable_fst.add (mp.measurable.comp measurable_snd)) ma
  have he : ∀ᵐ x ∂Fibres.length, ∀ᵐ V ∂(P : Measure PhaseTorus), V+phaseOrbit b x ∈ A :=
    (Measure.ae_ae_comm joint).mp ((H P hP).mono fun _ hv => physical_passes hb hl hl' hC ht hv)
  obtain ⟨x,hx⟩ := he.exists
  let w : phaseGroup b := ⟨phaseOrbit b x,(phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  have h := hP.2 w
  change ∀ᵐ V ∂(P : Measure PhaseTorus), V ∈ A
  rw [← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable ma).mpr hx

end ComplexWeierstrass.Transfer

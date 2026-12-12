import ComplexWeierstrass.Select
import Takagi.ErgodicDecomposition
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Physical invariance on the components of a stationary law.
Adapted from Takagi.HaarErgodic and Takagi.StationaryComponents.
The comparison uses the Weierstrass window and phase group. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction ProbabilityTheory

private def testWindow (k : ℕ) := Finset.Ico (windowStart 2 k) (windowStop 1 k)

/-- Average over the physical window with A = 2 and B = 1. -/
def orbitAverage (f : PhaseTorus →ᵇ ℝ) (k : ℕ) (V : PhaseTorus) :=
  ((testWindow k).card : ℝ)⁻¹ * ∑ j ∈ testWindow k, f (phaseShift^[j] V)

theorem orbitAverage_cont (f : PhaseTorus →ᵇ ℝ) (k : ℕ) : Continuous (orbitAverage f k) :=
  continuous_const.mul (continuous_finsetSum _ (fun j _ => f.continuous.comp (phaseShift.continuous.iterate j)))

theorem iterate_physical {b : ℝ} (hb : b≠0) (V : PhaseTorus) (x : ℝ) (j : ℕ) :
    phaseShift^[j] (V+phaseOrbit b x) = physicalPhase b V x j := by
  induction j with
  | zero =>
    ext k
    simp [physicalPhase]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    funext k
    change V (k+1+j)+((b^(k+1)*(b^j*x):ℝ):PhaseCircle) =
      V (k+((j+1:ℕ):ℤ))+((b^k*(b^(j+1)*x):ℝ):PhaseCircle)
    rw [zpow_add_one₀ hb,pow_succ]
    push_cast; ring_nf

private lemma orbitAverage_bdd (f : PhaseTorus →ᵇ ℝ) (k : ℕ) (V : PhaseTorus) :
    ‖orbitAverage f k V‖ ≤ ‖f‖ := by
  let S := testWindow k
  change ‖(S.card:ℝ)⁻¹ * _‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤(S.card:ℝ)⁻¹)]
  have sumBound : ‖∑ j ∈ S, f (phaseShift^[j] V)‖ ≤ S.card*‖f‖ := by
    apply (norm_sum_le _ _).trans
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := S) (fun j _ => f.norm_coe_le_norm (phaseShift^[j] V))
  by_cases h : S.card=0
  · simp [h]
  · have nz : (S.card:ℝ)≠0 := by exact_mod_cast h
    simpa [←mul_assoc,nz] using mul_le_mul_of_nonneg_left sumBound (inv_nonneg.mpr (Nat.cast_nonneg S.card))

private lemma orbitAverage_integral (ν : Measure PhaseTorus) [IsProbabilityMeasure ν]
    (inv : MeasurePreserving phaseShift ν ν) (f : PhaseTorus →ᵇ ℝ) {k : ℕ} (h : (testWindow k).Nonempty) :
    (∫ V, orbitAverage f k V ∂ν) = ∫ V, f V ∂ν := by
  let S := testWindow k
  have intg (j : ℕ) : Integrable (fun V => f (phaseShift^[j] V)) ν :=
    (f.continuous.comp (phaseShift.continuous.iterate j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have same (j : ℕ) : (∫ V, f (phaseShift^[j] V) ∂ν) = ∫ V, f V ∂ν := by
    rw [←integral_map (inv.iterate j).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      (inv.iterate j).map_eq]
  unfold orbitAverage
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => intg j)]
  simp_rw [same]
  simp [Finset.card_ne_zero.mpr h,nsmul_eq_mul]

/-- A measurable property holding for almost every horizontal translate of
almost every phase has full mass for the original translation-invariant law. -/
theorem ae_of_physical_translates {b : ℝ} (μ : Measure PhaseTorus) [IsFiniteMeasure μ]
    (invariant : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) μ μ)
    {G : Set PhaseTorus} (mg : MeasurableSet G)
    (mixed : ∀ᵐ V ∂μ, ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) (0+1)), V + phaseOrbit b x ∈ G) :
    ∀ᵐ V ∂μ, V ∈ G := by
  have ct : Continuous (phaseOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have comm := (Measure.ae_ae_comm (p := fun (V : PhaseTorus) (x : ℝ) => V + phaseOrbit b x ∈ G)
    (mg.preimage (continuous_fst.add (ct.comp continuous_snd)).measurable)).1 mixed
  obtain ⟨x,_,H⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioc (0:ℝ) (0+1))≠0 by simp [Real.volume_Ioc]) comm
  have trans := invariant ⟨phaseOrbit b x,
    (phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  have mapFull := (ae_map_iff trans.measurable.aemeasurable mg).2 H
  rwa [trans.map_eq] at mapFull

theorem integral_of_orbitAverage_limit (ν : Measure PhaseTorus) [IsProbabilityMeasure ν]
    (inv : MeasurePreserving phaseShift ν ν) (f : PhaseTorus →ᵇ ℝ) (m : ℝ)
    (hlim : ∀ᵐ V ∂ν, Tendsto (fun k => orbitAverage f k V) atTop (𝓝 m)) :
    (∫ V, f V ∂ν) = m := by
  have lim : Tendsto (fun k => ∫ V, orbitAverage f k V ∂ν) atTop (𝓝 (∫ _ : PhaseTorus, m ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (orbitAverage_cont f k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall (orbitAverage_bdd f k)) hlim
  have order := (GraphWindow.endpoint_limits (q:=1) (a:=1) (d:=2) (by decide) zero_lt_one (by norm_num)).2.2.1
  have same : Tendsto (fun k => ∫ V, orbitAverage f k V ∂ν) atTop (𝓝 (∫ V, f V ∂ν)) :=
    tendsto_const_nhds.congr' (order.mono (fun k hk =>
      (orbitAverage_integral ν inv f (k := k) (Finset.nonempty_Ico.mpr hk)).symm))
  simpa using tendsto_nhds_unique same lim

local instance phaseMetric : MetricSpace PhaseTorus := metrizableSpaceMetric PhaseTorus

private def translateDiff {b : ℝ} (f : C(PhaseTorus,ℝ)) (w : phaseGroup b) : PhaseTorus →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => f (z+w.val)-f z,(f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous⟩

private lemma stationary_orbit_difference {b : ℝ} (hb : 1<b) (μ : Measure PhaseTorus) [IsFiniteMeasure μ]
    (tr : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) μ μ)
    (f : C(PhaseTorus,ℝ)) (w : phaseGroup b) :
    ∀ᵐ V ∂μ, Tendsto (fun k => orbitAverage (translateDiff f w) k V) atTop (𝓝 0) := by
  let G := {V | Tendsto (fun k => orbitAverage (translateDiff f w) k V) atTop (𝓝 0)}
  have mg : MeasurableSet G := measurableSet_tendsto _ (fun k => (orbitAverage_cont _ k).measurable)
  apply ae_of_physical_translates μ tr mg
  apply Eventually.of_forall
  intro V
  let l := windowStart 2
  let r := windowStop 1
  obtain ⟨hl,hr,order,_,left,right⟩ := GraphWindow.endpoint_limits (q:=1) (a:=1) (d:=2) (by decide) zero_lt_one (by norm_num)
  let F : C(PhaseTorus,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  filter_upwards [prescribed_phase_window_invariance hb V l r hl hr
    (order.mono (fun _ hk => hk.le)) left right 0] with x test
  apply ((Complex.continuous_re.tendsto 0).comp (test F w)).congr
  intro k
  let θ := physicalPhase b V x
  let S := Finset.Ico (l k) (r k)
  change ((((r k-l k:ℕ):ℂ)⁻¹)*(∑ j ∈ S, ((f (θ j+w.val):ℂ)-(f (θ j):ℂ)))).re =
    ((S.card:ℝ)⁻¹)*∑ j ∈ S, (f (phaseShift^[j] (V+phaseOrbit b x)+w.val)-
      f (phaseShift^[j] (V+phaseOrbit b x)))
  simp only [iterate_physical (zero_lt_one.trans hb).ne',←Complex.ofReal_natCast,←Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_sum,Complex.sub_re,Complex.ofReal_re,S,Nat.card_Ico]
  rfl

private lemma continuous_translate_test {b : ℝ} (ν : Measure PhaseTorus) [IsFiniteMeasure ν] :
    Continuous (fun t : C(PhaseTorus,ℝ) × phaseGroup b => ∫ z, translateDiff t.1 t.2 z ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ => 2*(‖t.1‖+1))
  · exact Eventually.of_forall (fun u => (translateDiff u.1 u.2).continuous.aestronglyMeasurable)
  · have near : ∀ᶠ u : C(PhaseTorus,ℝ) × phaseGroup b in 𝓝 t, ‖u.1‖ < ‖t.1‖+1 :=
      (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by linarith))
    filter_upwards [near] with u hu
    apply Eventually.of_forall
    intro z
    change ‖u.1 (z+u.2.val)-u.1 z‖ ≤ _
    linarith [norm_sub_le (u.1 (z+u.2.val)) (u.1 z),u.1.norm_coe_le_norm (z+u.2.val),u.1.norm_coe_le_norm z]
  · exact integrable_const _
  · apply Eventually.of_forall
    intro z
    change ContinuousAt (fun u : C(PhaseTorus,ℝ) × phaseGroup b => u.1 (z+u.2.val)-u.1 z) t
    fun_prop

private lemma physical_invariant_of_integrals {b : ℝ} (ν : Measure PhaseTorus) [IsProbabilityMeasure ν]
    (vanish : ∀ (f : C(PhaseTorus,ℝ)) (w : phaseGroup b), (∫ z, translateDiff f w z ∂ν)=0) :
    ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) ν ν := by
  intro w
  have ct : Continuous (fun z : PhaseTorus => z+w.val) := continuous_id.add continuous_const
  refine ⟨ct.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map ct.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have zero := vanish f.toContinuousMap w
  change (∫ z, (f (z+w.val)-f z) ∂ν)=0 at zero
  have intg : Integrable (fun z : PhaseTorus => f (z+w.val)) ν :=
    (f.continuous.comp ct).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub intg (f.integrable _)] at zero
  exact sub_eq_zero.mp zero

/-- Shift-invariant reweightings of a stationary phase law retain physical invariance. -/
theorem stationary_of_invariant_density {b : ℝ} (hb : 1<b)
    (μ ν : ProbabilityMeasure PhaseTorus) (stat : μ ∈ stationaryLaws b)
    (inv : MeasurePreserving phaseShift (ν : Measure PhaseTorus) ν) (ac : (ν : Measure PhaseTorus) ≪ μ) :
    ν ∈ stationaryLaws b := by
  refine ⟨inv,physical_invariant_of_integrals _ fun f w => ?_⟩
  exact integral_of_orbitAverage_limit _ inv _ 0 (ac.ae_le (stationary_orbit_difference hb _ stat.2 f w))

/-- If a stationary law is represented by a mixture of shift-invariant
probabilities, almost every component is invariant under every physical
translation. No absolute continuity of the components is assumed. -/
theorem stationary_decomposition_invariance {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    [IsProbabilityMeasure η] (κ : Kernel Ω PhaseTorus) [IsMarkovKernel κ]
    {b : ℝ} (hb : 1<b)
    (tr : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) (κ ∘ₘ η) (κ ∘ₘ η))
    (sh : ∀ᵐ a ∂η, MeasurePreserving phaseShift (κ a) (κ a)) :
    ∀ᵐ a ∂η, ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) (κ a) (κ a) := by
  let T := C(PhaseTorus,ℝ) × phaseGroup b
  obtain ⟨tests,dense⟩ := exists_dense_seq T
  have limits (j : ℕ) := Measure.ae_ae_of_ae_comp
    (stationary_orbit_difference hb (κ ∘ₘ η) tr (tests j).1 (tests j).2)
  filter_upwards [ae_all_iff.2 limits,sh] with a H inv
  have vanish (t : T) : (∫ z, translateDiff t.1 t.2 z ∂κ a)=0 := by
    apply dense.induction_on (p := fun u : T => (∫ z, translateDiff u.1 u.2 z ∂κ a)=0)
      t (isClosed_eq (continuous_translate_test _) continuous_const) _
    intro j
    exact integral_of_orbitAverage_limit _ inv _ 0 (H j)
  exact physical_invariant_of_integrals _ (fun f w => vanish (f,w))

end ComplexWeierstrass.Transfer

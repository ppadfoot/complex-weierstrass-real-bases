import ComplexWeierstrass.Physical
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Adapted from Takagi.EmpiricalPhase, PhaseAverages and StationaryWindows.
Empirical probability laws of the prescribed physical phase. Weak
cluster points preserve the shift and every translation in the orbit group. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass GraphWindow
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

local instance empiricalMeas (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance empiricalBorel (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩
local instance empiricalInv (b : ℝ) : Measure.IsAddLeftInvariant (phaseHaar b) := by
  unfold phaseHaar; infer_instance

local instance empiricalProb (b : ℝ) : IsProbabilityMeasure (phaseHaar b) := ⟨phaseHaar_univ b⟩

abbrev PhaseCircle := AddCircle (1:ℝ)
abbrev windowStart := GraphWindow.left 1
abbrev windowStop := GraphWindow.right 1

theorem prescribed_phase_window_invariance {b : ℝ} (hb : 1 < b) (V : PhaseTorus)
    (l r : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (order : ∀ᶠ n in atTop, l n ≤ r n) {a d : ℝ}
    (ha : Tendsto (fun n ↦ (l n:ℝ)/((r n-l n:ℕ):ℝ)) atTop (𝓝 a))
    (hd : Tendsto (fun n ↦ (r n:ℝ)/((r n-l n:ℕ):ℝ)) atTop (𝓝 d)) (v : ℝ) :
    let θ (x : ℝ) (j : ℕ) : PhaseTorus := (fun k : ℤ => V (k+j)) + phaseOrbit b (b^j*x)
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ (f : C(PhaseTorus,ℂ)) (w : phaseGroup b),
      Tendsto (fun n ↦ ((r n-l n:ℕ):ℂ)⁻¹ * ∑ j ∈ Finset.Ico (l n) (r n),
        (f (θ x j + w.val) - f (θ x j))) atTop (𝓝 0) := by
  let ψ (j : ℕ) (k : ℤ) := V (k+j)
  filter_upwards [phase_window_haar_comparison b b hb ψ l r hl hr order ha hd v] with x hx
  intro f w
  let F : C(PhaseTorus,ℂ) := ⟨fun z => f (z+w.val) - f z,
    (f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous⟩
  have H (s : PhaseTorus) : (∫ z : phaseGroup b, F (s+z.val) ∂phaseHaar b) = 0 := by
    let g (z : phaseGroup b) := f (s+z.val)
    have hg : Continuous g := f.continuous.comp (continuous_const.add continuous_subtype_val)
    have h₁ := (hg.comp (continuous_id.add (continuous_const (y:=w)))).integrable_of_hasCompactSupport
      (μ:=phaseHaar b) (HasCompactSupport.of_compactSpace _)
    have h₂ := hg.integrable_of_hasCompactSupport (μ:=phaseHaar b) (HasCompactSupport.of_compactSpace _)
    have eq (z : phaseGroup b) : F (s+z.val) = g (z+w) - g z := by
      change f ((s + z.val) + w.val) - _ = f (s + (z.val+w.val)) - _
      rw [add_assoc]
    simp_rw [eq]
    change Integrable (fun z : phaseGroup b => g (z+w)) (phaseHaar b) at h₁
    rw [integral_sub h₁ h₂,integral_add_right_eq_self,sub_self]
  have hh := hx F
  simp only [H,sub_zero] at hh
  exact hh

/-- Uniform sampling of a phase over a finite set of times. Empty initial
windows use the time-zero point. The physical windows are eventually nonempty. -/
def samplePhase (S : Finset ℕ) (θ : ℕ → PhaseTorus) : ProbabilityMeasure PhaseTorus :=
  if h : S.Nonempty then
    ⟨(PMF.uniformOfFinset S h).toMeasure.map θ,
      Measure.isProbabilityMeasure_map (measurable_of_countable (f := θ)).aemeasurable⟩
  else ⟨Measure.dirac (θ 0),inferInstance⟩

theorem integral_samplePhase (S : Finset ℕ) (h : S.Nonempty) (θ : ℕ → PhaseTorus)
    (f : PhaseTorus →ᵇ ℝ) :
    ∫ z, f z ∂(samplePhase S θ : Measure PhaseTorus) =
      (S.card:ℝ)⁻¹*∑ j ∈ S, f (θ j) := by
  let m := (PMF.uniformOfFinset S h).toMeasure
  have meas := (measurable_of_countable (f := θ)).aemeasurable (μ := m)
  have ok : Integrable (fun j => f (θ j)) m := (f.integrable (m.map θ)).comp_aemeasurable meas
  have e : samplePhase S θ = ⟨(PMF.uniformOfFinset S h).toMeasure.map θ,
      Measure.isProbabilityMeasure_map (measurable_of_countable (f := θ)).aemeasurable⟩ := by
    unfold samplePhase
    exact dif_pos h
  rw [e]
  change ∫ z, f z ∂m.map θ = _
  rw [integral_map meas f.continuous.measurable.aestronglyMeasurable,
    PMF.integral_eq_tsum _ _ ok, tsum_eq_sum (s := S), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [PMF.uniformOfFinset_apply_of_mem _ hj,smul_eq_mul]
  · intro j hj
    simp [hj]

def physicalPhase (b : ℝ) (V : PhaseTorus) (x : ℝ) (j : ℕ) : PhaseTorus :=
  (fun k : ℤ => V (k+j))+phaseOrbit b (b^j*x)

noncomputable def phaseShift : C(PhaseTorus,PhaseTorus) :=
  ⟨fun z j => z (j+1),continuous_pi (fun j => continuous_apply (j+1))⟩

private lemma physicalPhase_succ {b : ℝ} (hb : b≠0) (V : PhaseTorus) (x : ℝ) (j : ℕ) :
    phaseShift (physicalPhase b V x j) = physicalPhase b V x (j+1) := by
  funext k
  change V (k+1+j)+((b^(k+1)*(b^j*x):ℝ):PhaseCircle) =
    V (k+((j+1:ℕ):ℤ))+((b^k*(b^(j+1)*x):ℝ):PhaseCircle)
  rw [zpow_add_one₀ hb,pow_succ]
  push_cast
  ring_nf

/-- Weak limits turn asymptotic invariance of all test integrals into an
equality of Borel measures. -/
private lemma limit_preserves (seq : ℕ → ProbabilityMeasure PhaseTorus) (T : C(PhaseTorus,PhaseTorus))
    (asym : ∀ f : PhaseTorus →ᵇ ℝ, Tendsto (fun k =>
      (∫ z, f (T z) ∂(seq k : Measure PhaseTorus)) - ∫ z, f z ∂(seq k : Measure PhaseTorus))
      atTop (𝓝 0)) {μ : ProbabilityMeasure PhaseTorus} (cluster : MapClusterPt μ atTop seq) :
    MeasurePreserving T (μ : Measure PhaseTorus) μ := by
  obtain ⟨L,below,lim⟩ := mapClusterPt_iff_ultrafilter.1 cluster
  refine ⟨T.continuous.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map T.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have F := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim
  have full := (F (f.compContinuous T)).sub (F f)
  exact sub_eq_zero.mp (tendsto_nhds_unique full ((asym f).mono_left below))

/-- The empirical probability in the physical graph window. -/
def physicalWindowLaw (b A B : ℝ) (V : PhaseTorus) (x : ℝ) (k : ℕ) : ProbabilityMeasure PhaseTorus :=
  samplePhase (Finset.Ico (windowStart A k) (windowStop B k)) (physicalPhase b V x)

theorem width_growth {A B : ℝ} (hB : 0 < B) (hBA : B < A) :
    Tendsto (fun k => windowStop B k - windowStart A k) atTop atTop := by
  have pos : 0 < B⁻¹-A⁻¹ := by simpa only [one_div] using sub_pos.mpr (one_div_lt_one_div_of_lt hB hBA)
  obtain ⟨_,_,_,width,_⟩ := GraphWindow.endpoint_limits (q:=1) (by decide) hB hBA
  simp only [Nat.cast_one,one_mul] at width
  have hh := width.pos_mul_atTop pos (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro m
  filter_upwards [hh.eventually (eventually_ge_atTop (m:ℝ)),eventually_gt_atTop 0] with k hk hk'
  simp only [div_mul_cancel₀ _ (Nat.cast_pos.mpr hk' : (0:ℝ) < k).ne'] at hk
  exact Nat.cast_le.mp hk

/-- Every weak accumulation point of the true phase-window laws is jointly
invariant under the shift and all physical orbit translations. This includes
an arbitrary prescribed phase and the deterministic zero phase. -/
theorem physical_window_stationarity {b A B : ℝ} (hb : 1<b) (hB : 0<B) (hBA : B<A)
    (V : PhaseTorus) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ μ : ProbabilityMeasure PhaseTorus,
    MapClusterPt μ atTop (physicalWindowLaw b A B V x) →
      MeasurePreserving phaseShift (μ : Measure PhaseTorus) μ ∧
        ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) (μ : Measure PhaseTorus) μ := by
  let l := windowStart A
  let r := windowStop B
  obtain ⟨hl,hr,order,_,left,right⟩ := endpoint_limits (q:=1) (by decide) hB hBA
  have len := width_growth hB hBA
  have ae := prescribed_phase_window_invariance hb V l r hl hr (order.mono (fun _ h => h.le)) left right v
  filter_upwards [ae] with x invariance
  intro μ cl
  let θ := physicalPhase b V x
  let seq := physicalWindowLaw b A B V x
  let S (k : ℕ) := Finset.Ico (l k) (r k)
  have calcInt (f : PhaseTorus →ᵇ ℝ) (k : ℕ) (hk : l k<r k) :
      ∫ z, f z ∂(seq k : Measure PhaseTorus) = ((r k-l k:ℕ):ℝ)⁻¹*∑ j ∈ S k, f (θ j) := by
    simpa [S,Nat.card_Ico,seq,physicalWindowLaw,θ,l,r] using integral_samplePhase (S k) (Finset.nonempty_Ico.mpr hk) θ f
  have diffInt (T : C(PhaseTorus,PhaseTorus)) (f : PhaseTorus →ᵇ ℝ) (k : ℕ) (hk : l k<r k) :
      (∫ z, f (T z) ∂(seq k : Measure PhaseTorus)) - (∫ z, f z ∂(seq k : Measure PhaseTorus)) =
        ((r k-l k:ℕ):ℝ)⁻¹*∑ j ∈ S k, (f (T (θ j))-f (θ j)) := by
    rw [Finset.sum_sub_distrib,mul_sub,←calcInt f k hk]
    exact congrArg (fun u => u-∫ z, f z ∂(seq k : Measure PhaseTorus)) (calcInt (f.compContinuous T) k hk)
  constructor
  · apply limit_preserves seq phaseShift _ cl
    intro f
    have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp len
    have lim := grow.const_div_atTop (2*‖f‖)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ lim
    filter_upwards [order] with k hk
    rw [diffInt phaseShift f k hk]
    have shift (j : ℕ) : phaseShift (θ j)=θ (j+1) := physicalPhase_succ (zero_lt_one.trans hb).ne' V x j
    simp_rw [shift]
    rw [show ∑ j ∈ S k, (f (θ (j+1))-f (θ j))=f (θ (r k))-f (θ (l k)) from
      Finset.sum_Ico_sub (fun j => f (θ j)) hk.le]
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤((r k-l k:ℕ):ℝ)⁻¹),div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [norm_sub_le (f (θ (r k))) (f (θ (l k))), f.norm_coe_le_norm (θ (r k)), f.norm_coe_le_norm (θ (l k))]
  · intro w
    let T : C(PhaseTorus,PhaseTorus) := ⟨fun z => z+w.val,continuous_id.add continuous_const⟩
    apply limit_preserves seq T _ cl
    intro f
    let fC : C(PhaseTorus,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
    have h := (Complex.continuous_re.tendsto 0).comp (invariance fC w)
    apply h.congr'
    filter_upwards [order] with k hk
    rw [diffInt T f k hk]
    dsimp only [Function.comp_def]
    change ((((r k-l k:ℕ):ℂ)⁻¹)*(∑ j ∈ S k, ((f (θ j+w.val):ℂ)-(f (θ j):ℂ)))).re=_
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
    simp [T]


open scoped Classical in
theorem samplePhase_mass (S : Finset ℕ) (h : S.Nonempty) (θ : ℕ → PhaseTorus)
    {G : Set PhaseTorus} (hm : MeasurableSet G) :
    (samplePhase S θ : Measure PhaseTorus) G =
      (((S.filter (fun j => θ j ∈ G)).card : ℝ≥0∞) / S.card) := by
  have e : samplePhase S θ = ⟨(PMF.uniformOfFinset S h).toMeasure.map θ,
      Measure.isProbabilityMeasure_map (measurable_of_countable (f := θ)).aemeasurable⟩ := by
    unfold samplePhase
    exact dif_pos h
  rw [e]
  change (Measure.map θ (PMF.uniformOfFinset S h).toMeasure) G = _
  rw [Measure.map_apply (measurable_of_countable (f := θ)) hm,
      PMF.toMeasure_uniformOfFinset_apply h _ ((measurable_of_countable (f := θ)) hm)]
  rfl

end ComplexWeierstrass.Transfer

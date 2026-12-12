import ComplexWeierstrass.Difference
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-! Spectral isolation at the reciprocal amplitude. Only the Riemann–Lebesgue
lemma for the indicator of the time set is required. -/
noncomputable section
namespace ComplexWeierstrass
open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

theorem small_frequency_integrals {E : Set ℝ} (hm : MeasurableSet E)
    {ε : ℝ} (he : 0 < ε) : ∃ R : ℝ, ∀ w : ℝ, R < |w| →
      ‖∫ x in E, firstWave (w*x)‖ ≤ ε := by
  let g := E.indicator (fun _ => (1:ℂ))
  have hl := Real.tendsto_integral_exp_smul_cocompact g
  let F (w : ℝ) := ∫ v : ℝ, Real.fourierChar (-(v*w)) • g v
  have H : {w | ‖F w‖ < ε} ∈ Bornology.cobounded ℝ := by
    rw [Metric.cobounded_eq_cocompact]
    exact hl.norm.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨R,hR⟩ := (Bornology.isBounded_compl_iff.mpr H).exists_norm_le
  refine ⟨R,?_⟩
  intro w hw
  have h : ‖F (-w)‖ < ε := by
    by_contra hh
    exact (not_le_of_gt hw) (by simpa [Real.norm_eq_abs] using hR (-w) hh)
  have eq : F (-w) = ∫ x in E, firstWave (w*x) := by
    rw [← integral_indicator hm]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ E
    · simp [g,hx,Circle.smul_def,Real.fourierChar_apply,firstWave]
      ring_nf
    · simp [g,hx]
  rw [← eq]; exact h.le

theorem lacunary_gap {b : ℝ} (hb : 1 < b) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≠ n → R < |b^j-b^n| := by
  have hb0 := zero_lt_one.trans hb
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (R/(b-1)) hb
  have h0 := (div_lt_iff₀ (sub_pos.mpr hb)).mp hN
  have aux {i j : ℕ} (h : N ≤ i) (h' : i < j) : R < b^j-b^i := by
    have low := h0.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb.le h) (sub_nonneg.mpr hb.le))
    have high := pow_le_pow_right₀ hb.le (show i+1 ≤ j from h')
    rw [pow_succ] at high
    linarith
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  intro j hj
  rcases lt_or_gt_of_ne hj with h|h
  · have H := aux (i := n-1) (j := n) (by omega) (by omega)
    rw [abs_sub_comm]
    exact (H.trans_le (sub_le_sub_left (pow_le_pow_right₀ hb.le (show j ≤ n-1 by omega)) _)).trans_le
      (le_abs_self _)
  · exact (aux (by omega : N ≤ n) h).trans_le (le_abs_self _)

theorem isolate_lower {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) {E : Set ℝ}
    (hm : MeasurableSet E) (hf : volume E < ∞) (hp : 0 < volume.real E) :
    ∀ᶠ n : ℕ in atTop, volume.real E ≤ ‖∫ x in E, testDiff b θ n x‖ := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hk : 0 ≤ diffBound b := (norm_nonneg _).trans (bounded_diff hb θ 0 0)
  let ε := volume.real E / (diffBound b + 1)
  have he : 0 < ε := div_pos hp (by positivity)
  have he' : diffBound b * ε ≤ volume.real E := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨R,hR⟩ := small_frequency_integrals hm he
  filter_upwards [lacunary_gap hb R] with n hn
  let c := diffCoeff b θ n
  let F (j : ℕ) (x : ℝ) := c j * firstWave ((b^j-b^n)*x)
  have nf (j : ℕ) (x : ℝ) : ‖F j x‖ = ‖c j‖ := by simp [F]
  obtain ⟨h,h'⟩ := coeff_bound hb θ n
  have int (j : ℕ) : Integrable (F j) (volume.restrict E) := by
    have cont : Continuous (F j) :=
      continuous_const.mul (firstWave_lipschitz.continuous.comp (continuous_const.mul continuous_id))
    exact Integrable.of_bound cont.aestronglyMeasurable _ (.of_forall fun x => (nf j x).le)
  have sum : Summable (fun j => ∫ x in E, ‖F j x‖) := by
    simp_rw [nf,setIntegral_const,smul_eq_mul]
    exact h.mul_left _
  let A (j : ℕ) := ∫ x in E, F j x
  have HS : HasSum A (∫ x in E, testDiff b θ n x) := by
    have eq : testDiff b θ n = fun x => ∑' j, F j x :=
      funext fun x => (diff_expansion hb θ n x).tsum_eq.symm
    rw [eq]
    exact hasSum_integral_of_summable_integral_norm int sum
  have diag : ‖A n‖ = 4*volume.real E := by
    simp only [A,F,sub_self,zero_mul,firstWave_zero,mul_one,setIntegral_const,norm_smul,
      Real.norm_eq_abs,abs_of_pos hp,c,coeff_diagonal hb]
    ring
  let T (j : ℕ) := if j = n then 0 else A j
  have bd (j : ℕ) : ‖T j‖ ≤ ‖c j‖ * ε := by
    by_cases e : j = n
    · simp only [T,if_pos e,norm_zero]; positivity
    · simp only [T,if_neg e,A,F,integral_const_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hR _ (hn _ e)) (norm_nonneg _)
  have st := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd (h.mul_right ε)
  have rem : ‖∑' j, T j‖ ≤ volume.real E := by
    apply (norm_tsum_le_tsum_norm st).trans
    apply (st.tsum_le_tsum bd (h.mul_right ε)).trans
    rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right h' he.le).trans he'
  have e : (∫ x in E, testDiff b θ n x) = A n + ∑' j, T j :=
    HS.tsum_eq.symm.trans (HS.summable.tsum_eq_add_tsum_ite n)
  rw [e]
  have z := norm_sub_le (A n + ∑' j, T j) (∑' j, T j)
  rw [add_sub_cancel_right] at z
  linarith



theorem translate_loss {E : Set ℝ} (hm : MeasurableSet E) (hf : volume E < ∞)
    {h : ℕ → ℝ} (lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => volume.real (E \ ((fun x => x+h n) ⁻¹' E))) atTop (𝓝 0) := by
  let T (u : ℝ) : C(ℝ,ℝ) := ⟨fun x => x+u,continuous_id.add continuous_const⟩
  have ct : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun p : ℝ × ℝ => p.2+p.1) from continuous_snd.add continuous_fst)
  have pres (u : ℝ) : MeasurePreserving (T u) volume volume := measurePreserving_add_right _ u
  have t := tendsto_measure_symmDiff_preimage_nhds_zero (ct.continuousAt.tendsto.comp lim)
    (.of_forall fun n => pres (h n)) (pres 0) hm.nullMeasurableSet hf.ne
  have sub (n : ℕ) : E \ ((fun x => x+h n) ⁻¹' E) ⊆
      symmDiff (T (h n) ⁻¹' E) (T 0 ⁻¹' E) := by
    intro x hx
    exact Or.inr ⟨by simpa [T] using hx.1,hx.2⟩
  have t' : Tendsto (fun n => volume (E \ ((fun x => x+h n) ⁻¹' E))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => bot_le) (fun n => measure_mono (sub n))
  simpa [measureReal_def,Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp t'

/-- No positive finite length set can be contained in a level of the
critical curve. In particular the derivative at exponent two is nonzero
almost everywhere. -/
theorem critical_level_null {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ)
    {E : Set ℝ} (hm : MeasurableSet E) (hf : volume E < ∞)
    {z : ℂ} (constant : ∀ x ∈ E, curve b 1 θ x = z) : volume E = 0 := by
  by_contra bad
  have hp := ENNReal.toReal_pos bad hf.ne
  have lo := isolate_lower hb θ hm hf hp
  let h := stepSize b
  have hb0 := zero_lt_one.trans hb
  have lim : Tendsto h atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hb0).le
      ((inv_lt_one₀ hb0).mpr hb)).div_const 2
    change Tendsto (fun n : ℕ => (b^n)⁻¹/2) atTop (𝓝 0)
    simpa only [inv_pow,zero_div] using H
  let U (u : ℝ) := E \ ((fun x => x+u) ⁻¹' E)
  have mU (u : ℝ) : MeasurableSet (U u) := hm.diff
    ((measurable_id.add measurable_const) hm)
  have t := translate_loss hm hf lim
  have t' := translate_loss hm hf (show Tendsto (fun n => h n + h n) atTop (𝓝 0) by
    simpa only [add_zero] using lim.add lim)
  have small : Tendsto (fun n => diffBound b * (volume.real (U (h n)) +
      volume.real (U (h n+h n)))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (t.add t').const_mul (diffBound b)
  obtain ⟨n,hl,hs⟩ := (lo.and (small.eventually (gt_mem_nhds hp))).exists
  let A := U (h n) ∪ U (h n+h n)
  have hA := (mU (h n)).union (mU (h n+h n))
  have eq : (∫ x in E, testDiff b θ n x) = ∫ x in E ∩ A, testDiff b θ n x := by
    rw [← setIntegral_indicator hA]
    apply setIntegral_congr_fun hm
    intro x hx
    by_cases H : x ∈ A
    · rw [indicator_of_mem H]
    rw [indicator_of_notMem H]
    have h₁ : x+h n ∈ E := by
      by_contra he
      exact H (Or.inl ⟨hx,he⟩)
    have h₂ : x+(h n+h n) ∈ E := by
      by_contra he
      exact H (Or.inr ⟨hx,he⟩)
    unfold testDiff
    rw [constant _ h₁,constant _ h₂,constant _ hx]
    ring
  rw [eq] at hl
  have bound := norm_setIntegral_le_of_norm_le_const
    ((measure_mono (inter_subset_left (s := E) (t := A))).trans_lt hf)
    (fun x _ => bounded_diff hb θ n x)
  have ma : E ∩ A = A := inter_eq_self_of_subset_right (by
    rintro x (hx|hx) <;> exact hx.1)
  have hle := hl.trans bound
  rw [ma] at hle
  have hk : 0 ≤ diffBound b := (norm_nonneg _).trans (bounded_diff hb θ n 0)
  exact (not_lt_of_ge (hle.trans (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) hk))) hs




theorem critical_nonzero {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ)
    {E : Set ℝ} (hE : Bornology.IsBounded E) :
    ∀ᵐ x ∂volume.restrict E, curve b 1 θ x ≠ 0 := by
  let Z := curve b 1 θ ⁻¹' ({0} : Set ℂ)
  have mz : MeasurableSet Z := (continuous_curve hb zero_lt_one θ).measurable
    (measurableSet_singleton _)
  have h := critical_level_null hb θ (mz.inter isClosed_closure.measurableSet)
    ((measure_mono inter_subset_right).trans_lt (hE.closure.measure_lt_top (μ := volume)))
    (z := 0) (fun _ hx => hx.1)
  have he : volume.restrict E Z = 0 := by
    rw [Measure.restrict_apply mz]
    exact measure_mono_null (inter_subset_inter_right Z subset_closure) h
  rw [ae_iff]
  simp only [not_not]
  exact he

/-- All six conclusions in the smooth range. There is no assumption on
the critical image dimension or on the arithmetic of b or a. -/
theorem smooth_dimensions {b a : ℝ} (hb : 1 < b) (ha : 1 < a) (θ : ℕ → ℝ)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1 := by
  have hz : LocallyLipschitz (0 : ℝ → ℂ) := LocallyLipschitz.const _
  have small := descending_image hb ha θ hE hp (fun _ _ => critical_nonzero hb θ hE)
  have im := image_endpoint_of_mass hb ha.le θ hz hE hp (by simpa using small)
  simpa only [add_zero] using And.intro im (graph_endpoint_dimensions hb ha.le θ hz hE hp)

theorem smooth_input : SmoothImageInput := by
  intro b a hb ha θ R hR
  have hp : volume (Icc (-R) R) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior volume
      (by rw [interior_Icc]; exact ⟨0,neg_lt_zero.mpr hR,hR⟩)).ne'
  exact (smooth_dimensions hb ha θ (isBounded_Icc _ _) hp).1.2.2.smallBalls

/-- The two unresolved assertions for A, after proving the whole smooth case. -/
theorem theoremA_iff_two_inputs : TheoremA ↔ RoughGraphInput ∧ CriticalImageInput := by
  rw [theoremA_iff_inputs]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,smooth_input⟩⟩

end ComplexWeierstrass

import ComplexWeierstrass.Covers
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Local upper estimates from finite covers. The interpolation and light-centre
argument are adapted from Weierstrass.GraphMeasureUpper to general metrics. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

def LocalUpper (μ : Measure X) (x : X) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → ∀ᶠ r : ℝ in 𝓝[>] 0,
    Real.log (μ (ball x r)).toReal / Real.log r ≤ s

private theorem light_centers_of_cover {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [Fintype ι] (μ : Measure X) (T : Set X) (cover : ι → Set X)
    {R : ℝ} (τ : ℝ≥0∞) (coverT : T ⊆ ⋃ i, cover i)
    (diam : ∀ i, ediam (cover i) < ENNReal.ofReal R) :
    μ {x ∈ T | μ (ball x R) < τ} ≤ Fintype.card ι • τ := by
  classical
  let B := {x ∈ T | μ (ball x R) < τ}
  have hsub : B ⊆ ⋃ i, B ∩ cover i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (coverT hx.1)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hcell (i : ι) : μ (B ∩ cover i) ≤ τ := by
    by_cases h : (B ∩ cover i).Nonempty
    · obtain ⟨z, hz⟩ := h
      refine (measure_mono (t := ball z R) ?_).trans hz.1.2.le
      intro y hy
      exact edist_lt_ofReal.mp ((edist_le_ediam_of_mem hy.2 hz.2).trans_lt (diam i))
    · simp [not_nonempty_iff_eq_empty.mp h]
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcell i)).trans_eq (by rw [Finset.card_univ])))

private theorem log_bound_of_geometric_mass (μ : Measure X) [IsFiniteMeasure μ]
    {z : X} {s d q : ℝ} (hs : 0 < s) (hsd : s < d) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((q^n)^s) ≤ μ (ball z (q^n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Real.log (μ (ball z r)).toReal / Real.log r ≤ d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨M,hM⟩ := exists_nat_gt (s/(d-s))
  let L := max N M
  have hsmall : 0 < q^L := pow_pos hq L
  filter_upwards [Ioo_mem_nhdsGT hsmall, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r hr hr1
  obtain ⟨n,hnlow,hnhi⟩ := exists_nat_pow_near_of_lt_one hr.1 hr1.2.le hq hq'
  have hn : L ≤ n := by
    by_contra! contra
    have hp : q^L ≤ q^(n+1) := pow_le_pow_of_le_one hq.le hq'.le (by omega)
    linarith [hr.2]
  have hN1 : N ≤ n+1 := (Nat.le_max_left N M).trans (hn.trans (Nat.le_succ _))
  have mass := hN (n+1) hN1
  have lower : ENNReal.ofReal ((q^(n+1))^s) ≤ μ (ball z r) :=
    mass.trans (measure_mono (ball_subset_ball hnlow.le))
  have lr : (q^(n+1))^s ≤ (μ (ball z r)).toReal := by
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (pow_pos hq _).le _)] using
      (ENNReal.toReal_mono (measure_ne_top _ _) lower)
  have scaled : (q^n)^d ≤ (q^(n+1))^s := by
    rw [← Real.rpow_natCast_mul hq.le n d, ← Real.rpow_natCast_mul hq.le (n+1) s]
    apply Real.rpow_le_rpow_of_exponent_ge hq hq'.le
    push_cast
    have hm' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_max_right N M).trans hn
    have := (div_lt_iff₀ (sub_pos.mpr hsd)).mp (hM.trans_le hm')
    linarith
  have rb : r^d ≤ (μ (ball z r)).toReal :=
    ((Real.rpow_le_rpow hr.1.le hnhi (hs.trans hsd).le).trans scaled).trans lr
  apply (div_le_iff_of_neg (Real.log_neg hr.1 hr1.2)).mpr
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hr.1 d) rb
  rwa [Real.log_rpow hr.1] at hlog


omit [MeasurableSpace X] in
theorem PowerCover.small {T : Set X} {d : ℝ} (H : PowerCover T d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ (ι : Type) (_ : Fintype ι) (cover : ι → Set X), T ⊆ ⋃ i, cover i ∧
        (∀ i, ediam (cover i) < ENNReal.ofReal r) ∧ (Fintype.card ι : ℝ) ≤ K * r ^ (-d) := by
  obtain ⟨D,K,hD,hK,H⟩ := H
  have hp : 0 < D+1 := by linarith
  refine ⟨K*((D+1)⁻¹)^(-d),by positivity,?_⟩
  intro r hr hr1
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := H (r/(D+1)) (by positivity)
    ((div_le_one hp).mpr (by linarith))
  refine ⟨ι,fi,c,hc,fun i => (hd i).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr ?_),
    hN.trans_eq ?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hp]; nlinarith
  · rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity)];ring

theorem PowerCover.geometric_mass {T : Set X} {d : ℝ} (H : PowerCover T d)
    (μ : Measure X) {s q : ℝ} (hs : d < s) (hq : 0 < q) (hq' : q < 1) :
    ∀ᵐ z ∂μ, z ∈ T → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((q^n)^s) ≤ μ (ball z (q^n)) := by
  obtain ⟨K,hK,cover⟩ := H.small
  let bad (n : ℕ) := {z ∈ T | μ (ball z (q^n)) < ENNReal.ofReal ((q^n)^s)}
  let h := q^(-d+s)
  have hh : 0 ≤ h := Real.rpow_nonneg hq.le _
  have hh' : h < 1 := Real.rpow_lt_one hq.le hq' (by linarith)
  have cost (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (K*h^n) := by
    have hr := pow_pos hq n
    obtain ⟨ι,fi,c,hc,hd,hN⟩ := cover (q^n) hr (pow_le_one₀ hq.le hq'.le)
    apply (light_centers_of_cover μ T c (ENNReal.ofReal ((q^n)^s)) hc hd).trans
    rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hr.le s)).trans_eq ?_
    unfold h
    rw [Real.rpow_pow_comm hq.le (-d+s) n,Real.rpow_add hr,mul_assoc]
  have finite : (∑' n, μ (bad n)) ≠ ⊤ := ne_top_of_le_ne_top
    (((summable_geometric_of_lt_one hh hh').mul_left K).tsum_ofReal_ne_top)
      (ENNReal.tsum_le_tsum cost)
  filter_upwards [ae_eventually_notMem finite] with z hz
  intro zT
  filter_upwards [hz] with n hn
  exact le_of_not_gt (fun hbad => hn ⟨zT,hbad⟩)

/-- The reference measure need not have the same distribution as length. -/
theorem PowerCover.ae_upper {T : Set X} {d : ℝ} (H : PowerCover T d) (hd : 0 ≤ d)
    (μ : Measure X) [IsFiniteMeasure μ] (full : ∀ᵐ z ∂μ, z ∈ T) :
    ∀ᵐ z ∂μ, LocalUpper μ z d := by
  have all : ∀ᵐ z ∂μ, ∀ v : ℚ, d < (v:ℝ) →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (((1/2:ℝ)^n)^(v:ℝ)) ≤ μ (ball z ((1/2:ℝ)^n)) := by
    apply ae_all_iff.mpr
    intro v
    by_cases h : d < (v : ℝ)
    · filter_upwards [full,H.geometric_mass μ h (q := 1/2) (by norm_num) (by norm_num)]
        with z hz h' using fun _ => h' hz
    · exact .of_forall (fun _ hv => (h hv).elim)
  filter_upwards [all] with z hz
  intro s hs
  obtain ⟨v,hv,vs⟩ := exists_rat_btwn hs
  exact log_bound_of_geometric_mass μ (hd.trans_lt hv) vs
    (q := 1/2) (by norm_num) (by norm_num) (hz v hv)

/-- Normalized Lebesgue measure and the law of an observation. -/
def lengthLaw (E : Set ℝ) : Measure ℝ := (volume E)⁻¹ • volume.restrict E

def observed (F : ℝ → X) (E : Set ℝ) : Measure X := (lengthLaw E).map F

theorem length_probability {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    IsProbabilityMeasure (lengthLaw E) := by
  constructor
  rw [lengthLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel hp (hE.measure_lt_top (μ := volume)).ne]

theorem observed_probability [BorelSpace X] {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    IsProbabilityMeasure (observed F E) := by
  let := length_probability hE hp
  exact Measure.isProbabilityMeasure_map hF.measurable.aemeasurable

theorem observed_full [BorelSpace X] {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) :
    ∀ᵐ z ∂observed F E, z ∈ F '' closure E := by
  have h := (hE.isCompact_closure.image hF).isClosed.measurableSet
  apply ae_iff.mpr
  change observed F E (F '' closure E)ᶜ = 0
  rw [observed,Measure.map_apply hF.measurable h.compl,lengthLaw,Measure.smul_apply,
    Measure.restrict_apply (hF.measurable h.compl)]
  have he : F ⁻¹' (F '' closure E)ᶜ ∩ E = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => hx.1 ⟨x,subset_closure hx.2,rfl⟩)
  rw [he,measure_empty,smul_zero]

def track (f : ℝ → ℂ) (x : ℝ) : ℝ × ℂ := (x,f x)

theorem local_upper {b a d : ℝ} (hb : 1 < b) (hd : 0 < d) (hd1 : d < 1)
    (hda : d ≤ a) (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    let f := curve b a θ + g
    (∀ᵐ z ∂observed f E, LocalUpper (observed f E) z (min 2 (1/d))) ∧
    (∀ᵐ z ∂observed (track f) E, LocalUpper (observed (track f) E) z (min (3-2*d) (1/d))) := by
  let f := curve b a θ + g
  have hf : Continuous f := (continuous_curve hb (hd.trans_le hda) θ).add hg.continuous
  have ht : Continuous (track f) := continuous_id.prodMk hf
  let := observed_probability hf hE hp
  let := observed_probability ht hE hp
  obtain ⟨A,B⟩ := curve_covers hb hd hd1 hda θ hg hE.closure
  exact ⟨A.ae_upper (by positivity) (observed f E) (observed_full hf hE),
    B.ae_upper (le_min (by linarith) (by positivity)) (observed (track f) E)
      (observed_full ht hE)⟩

end ComplexWeierstrass

import ComplexWeierstrass.ResponseCaps

/-! Large measurable restrictions at every sufficiently small inner scale. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Return Past
open scoped ENNReal NNReal Topology

variable {b l t δ K : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem large_tol {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {d : ℝ} (hd : d < 1) {E : ℕ → Set X} (H : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ E n) :
    ∀ᶠ n in atTop, d ≤ μ.real (E n) := by
  let G (n : ℕ) := ⋂ j, ⋂ (_ : n ≤ j), E j
  have hm : Monotone G := by
    intro i j hij x hx
    exact mem_iInter.mpr fun k => mem_iInter.mpr fun hk =>
      mem_iInter.mp (mem_iInter.mp hx k) (hij.trans hk)
  have he : ∀ᵐ x ∂μ, x ∈ ⋃ n, G n := by
    filter_upwards [H] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr fun j => mem_iInter.mpr (hn j)⟩
  have ht := tendsto_measure_iUnion_atTop (μ:=μ) hm
  rw [show μ (⋃ n, G n) = 1 by
    rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem he,measure_univ]] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [ENNReal.toReal_one] at hr
  filter_upwards [hr.eventually (eventually_gt_nhds hd)] with n hn
  exact hn.le.trans (measureReal_mono (show G n ⊆ E n from fun _ hx =>
    mem_iInter.mp (mem_iInter.mp hx n) le_rfl))

theorem real_inter_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B : Set X} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have h := measureReal_union_le (μ:=μ) Aᶜ Bᶜ
  rw [← compl_inter,probReal_compl_eq_one_sub (ma.inter mb),probReal_compl_eq_one_sub ma,
    probReal_compl_eq_one_sub mb] at h
  linarith

theorem large_caps (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) (pK : 0 < K) (pd : 0 < δ) (hd : δ < K)
    {d : ℝ} (hd' : d < 1) :
    ∀ᶠ n in atTop, ∃ E : Set (PhaseTorus × ℝ), MeasurableSet E ∧
      E ⊆ univ ×ˢ Icc (0:ℝ) 1 ∧ d ≤ (P.prod Fibres.length).real E ∧
      UniformCaps b l E (target K n) (target (K*t-δ) n) (target (K-δ) n) := by
  let v := 1-δ/(2*K)
  have pv : 0 < v := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hv : v < 1 := sub_lt_self _ (by positivity)
  have gap : K-δ < K*v := by
    unfold v
    rw [mul_sub,mul_one,show K*(δ/(2*K)) = δ/2 by field_simp]
    linarith
  obtain ⟨E,B,closed,mono,sub,full,pos,stripH⟩ := common_measures hb hl hl' pv hv
  have big : ∀ᵐ z ∂P.prod Fibres.length, ∀ᶠ j in atTop, z ∈ E j := by
    apply (Measure.ae_prod_iff_ae_ae (by
      simp only [eventually_atTop,ofPred_exists,ofPred_forall]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
        MeasurableSet.iInter fun _ => (closed k).measurableSet)).mpr
    apply ae_of_all
    intro V
    filter_upwards [full V] with x hx
    obtain ⟨j,hj⟩ := hx
    exact (eventually_ge_atTop j).mono fun k hk => mono hk hj
  obtain ⟨j,hj⟩ := (large_tol (show (d+1)/2 < 1 by linarith) big).exists
  let F (n : ℕ) := {z : PhaseTorus × ℝ |
    (Fibres.length.map (planar b l z.1)).real (closedBall (planar b l z.1 z.2)
      (2*target K n)) ≤ target (K*t-δ) n}
  have mf (n : ℕ) : MeasurableSet (F n) :=
    measurableSet_le (height_test_measurable ..) measurable_const
  have h := (Decay.goal K).scale (by norm_num : (0:ℝ) < 2)
  have upper := height_decay hb hl hl' erg inv h pK Fibres.length le_rfl
    Measure.restrict_le_self.absolutelyContinuous
  have bigF : ∀ᵐ z ∂P.prod Fibres.length, ∀ᶠ n in atTop, z ∈ F n := by
    apply (Measure.ae_prod_iff_ae_ae (by
      simp only [eventually_atTop,ofPred_exists,ofPred_forall]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
        MeasurableSet.iInter fun _ => mf k)).mpr
    filter_upwards [upper] with V hV
    filter_upwards [hV] with x hx
    exact (hx.lt (Decay.goal (K*t-δ)) (by rw [ht];linarith)).mono fun _ hn => hn.le
  filter_upwards [large_tol (show (d+1)/2 < 1 by linarith) bigF,
    ((h.power v).scale (pos j)).lt (Decay.goal (K-δ)) gap,
    h.lt (Decay.constant zero_lt_one) pK] with n hn H R
  have me := (closed j).measurableSet
  have sz := real_inter_bound (μ:=P.prod Fibres.length) me (mf n)
  refine ⟨E j ∩ F n,me.inter (mf n),inter_subset_left.trans (sub j),by linarith,?_⟩
  apply points_caps b l (E j) (target K n) (target (K*t-δ) n)
  intro V a c unit z
  exact (stripH j V a c unit z _ (by unfold target; positivity) R.le).trans
    (ENNReal.ofReal_le_ofReal H.le)

end ComplexWeierstrass.Response

import ComplexWeierstrass.ResponseChoose

/-! Passing the joint test to the normalized time law in a single height ball. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {V : PhaseTorus}
  {E F : Set Base} {n : ℕ} {r m : ℝ}

theorem many_draws {T : Set (Base × Draw)} (mt : MeasurableSet T)
    (many : ∀ᵐ x ∂μ, 7/8 ≤ draws.real (Prod.mk (V,x) ⁻¹' T)) :
    1/2 ≤ directions.real {p : Param | ‖p‖ ≤ 2 ∧ 1/2 ≤
      (μ.prod Fibres.length).real {z : ℝ × ℝ | ((V,z.1),z.2,p) ∈ T}} := by
  let G := {z : (ℝ × ℝ) × Param | ((V,z.1.1),z.1.2,z.2) ∈ T}
  have mg : MeasurableSet G :=
    ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) mt
  have large : 7/8 ≤ ((μ.prod Fibres.length).prod directions).real G := by
    have eq : ((μ.prod Fibres.length).prod directions).real G =
        ∫ x, draws.real (Prod.mk (V,x) ⁻¹' T) ∂μ := by
      rw [section_mean mg,integral_prod _ (section_integrable mg)]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      exact (section_mean (μ:=Fibres.length) (ν:=directions)
        (measurable_prodMk_left (x:=(V,x)) mt)).symm
    rw [eq]
    have h : MeasurableSet {z : ℝ × Draw | ((V,z.1),z.2) ∈ T} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) mt
    have hh := integral_mono_ae (integrable_const (7/8:ℝ))
        (section_integrable (μ:=μ) (ν:=draws) h) many
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh
  have h := section_bound (μ:=directions) (ν:=μ.prod Fibres.length) (measurable_swap mg)
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [Measure.measurePreserving_swap.measureReal_preimage mg.nullMeasurableSet,
    show (1:ℝ)-1/2=1/2 by norm_num] at h
  let J := {p : Param | 1/2 ≤ (μ.prod Fibres.length).real (Prod.mk p ⁻¹' (Prod.swap ⁻¹' G))}
  have hh : 1/2 ≤ directions.real J := by unfold J;linarith
  refine hh.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [params_bound] with p hp
  exact fun H => ⟨hp,H⟩

theorem hits_meas {f g : ℝ → Plane} (mf : Measurable f) (mg : Measurable g)
    (y : Plane) (d r m : ℝ) : MeasurableSet (localHits f g y d r m) := by
  have me : MeasurableSet {z : ℝ × ℝ | dist (g z.2) (g z.1) ≤ r} :=
    measurableSet_le ((mg.comp measurable_snd).dist (mg.comp measurable_fst)) measurable_const
  have hh : Measurable (fun x => (Fibres.length.map g).real (closedBall (g x) r)) := by
    simp_rw [Measure.real_def,Measure.map_apply mg measurableSet_closedBall]
    exact (measurable_measure_prodMk_left (ν:=Fibres.length) me).ennreal_toReal
  exact measurableSet_Icc.inter ((measurableSet_le (mf.dist measurable_const) measurable_const).inter
    (measurableSet_le measurable_const hh))

theorem favourable (hb : 1 < b) (b₁ : b⁻¹ < l) (b₂ : l < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ (V : PhaseTorus) (c : ℂ) (n : ℕ) (E F : Set Base),
      MeasurableSet E → MeasurableSet F →
      ∀ (y : Plane) (r m : ℝ),
      (∀ z ∈ F, z.2 ∈ Icc (0:ℝ) 1 ∧ m ≤ (Fibres.length.map (planar b l z.1)).real
        (closedBall (planar b l z.1 z.2) (l^n*(r/8)))) →
      (∀ z ∈ E, z.2 ∈ Icc (0:ℝ) 1) →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, dist (planar b l V x) y ≤ l^n) →
      (∀ᵐ x ∂μ, 7/8 ≤ draws.real (Prod.mk (V,x) ⁻¹' trial b l c n E F)) →
      1/2 ≤ directions.real (fav b l V c n
        ((samples μ Fibres.length (inside b V n E)).map (pointAt b n)) y ((J+1)*l^n) r m) := by
  obtain ⟨J,pj,H⟩ := uniform_scale_bound hb b₁ b₂
  refine ⟨J,pj,?_⟩
  intro V c n E F me mf y r m good sub μ hμ tube many
  have mt := (ready_meas b n me).inter (fine_meas b l c n mf)
  refine (many_draws mt many).trans (measureReal_mono ?_)
  intro p hp
  refine ⟨hp.1,hp.2.trans ?_⟩
  have hm := hits_meas (measurable_planar b l V) (measurable_planar b l (vary V c (l^n) p))
    y ((J+1)*l^n) (l^n*(r/8)) m
  rw [Measure.real_def,Measure.real_def,Measure.map_apply (pointAt_meas ..) hm,samples,
    Measure.restrict_apply (pointAt_meas _ _ hm)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae tube] with z hz
  rintro ⟨hE,hF⟩
  refine ⟨⟨(good _ hF).1,?_,(good _ hF).2⟩,hE⟩
  have hu : z.2 ∈ Icc (0:ℝ) 1 := sub _ hE
  have h := pointAt_dist (zero_lt_one.trans hb) n (z:=z) hu
  rw [Real.dist_eq] at h
  have h₁ : dist (planar b l V (pointAt b n z)) (planar b l V z.1) ≤ J*l^n :=
    max_le (H V n _ _ h) (H (offset V) n _ _ h)
  exact (dist_triangle _ (planar b l V z.1) _).trans ((add_le_add h₁ hz).trans_eq (by ring))

end ComplexWeierstrass.Response

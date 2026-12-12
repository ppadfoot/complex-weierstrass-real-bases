import ComplexWeierstrass.FiniteObstruction

/-! Selection under simultaneous translation and shift. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass MeasureTheory Filter Set Transfer
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem large_eventually {E : ℕ → Set X} (H : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ E n) :
    ∀ᶠ n in atTop, 31/32 ≤ μ.real (E n) := by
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
  filter_upwards [hr.eventually (eventually_gt_nhds (by norm_num : (31:ℝ)/32 < 1))] with n hn
  exact hn.le.trans (measureReal_mono (show G n ⊆ E n from fun _ hx =>
    mem_iInter.mp (mem_iInter.mp hx n) le_rfl))

omit [IsProbabilityMeasure μ] in
theorem section_mean {E : Set (X × Y)} (me : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ := by
  unfold Measure.real
  rw [integral_toReal (measurable_measure_prodMk_left me).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _),Measure.prod_apply me]

theorem section_integrable {E : Set (X × Y)} (me : MeasurableSet E) :
    Integrable (fun x => ν.real (Prod.mk x ⁻¹' E)) μ := by
  refine Integrable.of_bound (measurable_measure_prodMk_left me).ennreal_toReal.aestronglyMeasurable
    1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem section_choice {A : Set X} (ma : MeasurableSet A) (ha : 31/32 ≤ μ.real A)
    {E : Set (X × Y)} (me : MeasurableSet E) (he : 31/32 ≤ (μ.prod ν).real E) :
    1/2 < μ.real (A ∩ {x | 7/8 ≤ ν.real (Prod.mk x ⁻¹' E)}) := by
  let B := {x | 7/8 ≤ ν.real (Prod.mk x ⁻¹' E)}
  have mb : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left me).ennreal_toReal
  let f (x : X) := ν.real (Prod.mk x ⁻¹' Eᶜ)
  have hs : Bᶜ ⊆ {x | 1/8 ≤ f x} := by
    intro x hx
    have h : ¬7/8 ≤ ν.real (Prod.mk x ⁻¹' E) := hx
    unfold f
    rw [mem_ofPred_eq,preimage_compl,probReal_compl_eq_one_sub (measurable_prodMk_left me)]
    linarith
  have hg := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (section_integrable (μ:=μ) (ν:=ν) me.compl) (1/8:ℝ)
  rw [← section_mean me.compl,probReal_compl_eq_one_sub me] at hg
  have hx := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) hs)
    (by norm_num : (0:ℝ) ≤ 1/8)).trans hg
  have hu := measureReal_union_le (μ:=μ) Aᶜ Bᶜ
  rw [← compl_inter,probReal_compl_eq_one_sub (ma.inter mb),probReal_compl_eq_one_sub ma] at hu
  change 1/2 < μ.real (A ∩ B)
  linarith

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {b : ℝ}

theorem shift_select (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (n : ℕ) {A : Set (PhaseTorus × ℝ)} (ma : MeasurableSet A)
    (large : 31/32 ≤ (P.prod Fibres.length).real A) :
    ∃ (U : PhaseTorus) (G : Set ℝ), MeasurableSet G ∧ G ⊆ Icc (0:ℝ) 1 ∧ 1/2 ≤ volume.real G ∧
      ∀ x ∈ G, (phaseShift^[n] U,x) ∈ A ∧
        7/8 ≤ (law b).real {z : group b | (phaseShift^[n] (U+z.val),x) ∈ A} := by
  let μ := P.prod Fibres.length
  let T := phaseShift^[n]
  let B := (Prod.map T (id : ℝ → ℝ)) ⁻¹' A
  let E := {p : (PhaseTorus × ℝ) × group b | (T (p.1.1 + p.2.val),p.1.2) ∈ A}
  have ht := erg.toMeasurePreserving.iterate n
  have mp := ht.prod (MeasurePreserving.id Fibres.length)
  have mb : MeasurableSet B := mp.measurable ma
  have me : MeasurableSet E := by
    have m : Measurable (fun p : (PhaseTorus × ℝ) × group b => p.2.val) :=
      (continuous_subtype_val.comp continuous_snd).measurable
    exact ((ht.measurable.comp ((measurable_fst.comp measurable_fst).add m)).prodMk
      (measurable_snd.comp measurable_fst)) ma
  have eq : (μ.prod (law b)).real E = μ.real A := by
    have h (z : group b) : μ ((fun p => (p,z)) ⁻¹' E) = μ A :=
      ((ht.comp (inv ⟨z.val,z.property.1⟩)).prod
        (MeasurePreserving.id Fibres.length)).measure_preimage ma.nullMeasurableSet
    rw [Measure.real_def,Measure.prod_apply_symm me]
    simp_rw [h]
    simp [Measure.real_def]
  let J := B ∩ {x | 7/8 ≤ (law b).real (Prod.mk x ⁻¹' E)}
  have mj : MeasurableSet J := mb.inter
    (measurableSet_le measurable_const (measurable_measure_prodMk_left me).ennreal_toReal)
  have hj : 1/2 < μ.real J := section_choice mb
    (large.trans_eq (mp.measureReal_preimage ma.nullMeasurableSet).symm) me (large.trans_eq eq.symm)
  obtain ⟨U,hu⟩ : ∃ U, 1/2 ≤ Fibres.length.real (Prod.mk U ⁻¹' J) := by
    by_contra! h
    apply hj.not_ge
    rw [show μ = _ from rfl,section_mean mj]
    simpa using integral_mono (section_integrable (ν:=Fibres.length) (μ:=P) mj)
      (integrable_const (1/2:ℝ)) (fun U => (h U).le)
  refine ⟨U,(Prod.mk U ⁻¹' J) ∩ Icc 0 1,(measurable_prodMk_left mj).inter measurableSet_Icc,
    inter_subset_right,?_,fun _ hx => hx.1⟩
  rwa [Fibres.length,measureReal_restrict_apply (measurable_prodMk_left mj)] at hu

end ComplexWeierstrass.Past

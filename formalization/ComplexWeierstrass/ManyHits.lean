import ComplexWeierstrass.LocalGeometry

/-! Passing from a large set of perturbations at each time to a large
set of times for many perturbations. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear Return
open scoped ENNReal Topology ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem many_sections {E : Set (X × Y)} (me : MeasurableSet E)
    (H : ∀ᵐ y ∂ν, 7/8 ≤ μ.real ((fun x => (x,y)) ⁻¹' E)) :
    1/2 ≤ μ.real {x | 3/4 ≤ ν.real (Prod.mk x ⁻¹' E)} := by
  let f (x : X) := ν.real (Prod.mk x ⁻¹' E)
  let g (y : Y) := μ.real ((fun x => (x,y)) ⁻¹' E)
  have mf : Measurable f := (measurable_measure_prodMk_left me).ennreal_toReal
  have mg : Measurable g := (measurable_measure_prodMk_right me).ennreal_toReal
  have uf (x : X) : f x ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have ug (y : Y) : g y ≤ 1 := (measureReal_mono (μ:=μ) (subset_univ _)).trans_eq probReal_univ
  have ig : Integrable g ν := Integrable.of_bound mg.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (show 0 ≤ g z from measureReal_nonneg)];exact ug z)
  have jf : Integrable f μ := Integrable.of_bound mf.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (show 0 ≤ f z from measureReal_nonneg)];exact uf z)
  have eq : ∫ x, f x ∂μ = ∫ y, g y ∂ν := by
    unfold f g Measure.real
    rw [integral_toReal (measurable_measure_prodMk_left me).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _),← Measure.prod_apply me,Measure.prod_apply_symm me,
      integral_toReal (measurable_measure_prodMk_right me).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  let A := {x | 3/4 ≤ f x}
  have ma : MeasurableSet A := measurableSet_le measurable_const mf
  have low : (7:ℝ)/8 ≤ ∫ x, f x ∂μ := by
    rw [eq]
    simpa using integral_mono_ae (integrable_const _) ig H
  have hi' := (integrable_const (μ:=μ) (3/4:ℝ)).add
    ((integrable_const (μ:=μ) (1/4:ℝ)).indicator ma)
  have up : ∫ x, f x ∂μ ≤ ∫ x, 3/4 + A.indicator (fun _ => (1/4:ℝ)) x ∂μ := by
    apply integral_mono jf hi'
    intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      linarith [uf x]
    · rw [indicator_of_notMem hx,add_zero]
      exact le_of_not_ge hx
  rw [integral_add (integrable_const _) ((integrable_const _).indicator ma),
    integral_const,probReal_univ,integral_indicator_const _ ma,smul_eq_mul,smul_eq_mul] at up
  change 1/2 ≤ μ.real A
  linarith

variable {b l d r m : ℝ} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]

def valueMass (b l : ℝ) (V : PhaseTorus) (x r : ℝ) :=
  (Fibres.length.map (planar b l V)).real (closedBall (planar b l V x) r)

theorem mass_measurable (b l r : ℝ) {V : X → PhaseTorus} {x : X → ℝ}
    (mv : Measurable V) (mx : Measurable x) :
    Measurable (fun u => valueMass b l (V u) (x u) r) := by
  let F (z : X × ℝ) := planar b l (V z.1) z.2
  have mf : Measurable F := Fibres.measurable_family b l mv
  have mg : MeasurableSet {z : X × ℝ | dist (F z) (F (z.1,x z.1)) ≤ r} :=
    measurableSet_le (mf.dist (mf.comp (measurable_fst.prodMk (mx.comp measurable_fst)))) measurable_const
  have eq (u : X) : valueMass b l (V u) (x u) r =
      Fibres.length.real {v | dist (F (u,v)) (F (u,x u)) ≤ r} := by
    rw [valueMass,Measure.real_def,Measure.map_apply (measurable_planar ..) measurableSet_closedBall]
    rfl
  simp_rw [eq]
  exact (measurable_measure_prodMk_left (ν:=Fibres.length) mg).ennreal_toReal

theorem many_hits (U : PhaseTorus) (n : ℕ) (y : Plane)
    (times : ∀ᵐ x ∂ν₀, x ∈ Icc (0:ℝ) 1)
    (tube : ∀ᵐ x ∂ν₀, dist (planar b l (phaseShift^[n] U) x) y ≤ d)
    (H : ∀ᵐ x ∂ν₀, 7/8 ≤ (law b).real {z : group b |
      m ≤ valueMass b l (phaseShift^[n] (U+z.val)) x r}) :
    1/2 ≤ (law b).real (favoured b l U n ν₀ y d r m (3/4)) := by
  let E := {p : group b × ℝ | p.2 ∈ localHits (planar b l (phaseShift^[n] U))
    (planar b l (phaseShift^[n] (U+p.1.val))) y d r m}
  have mv : Measurable (fun p : group b × ℝ => phaseShift^[n] (U+p.1.val)) :=
    ((phaseShift.continuous.iterate n).comp
      (continuous_const.add (continuous_subtype_val.comp continuous_fst))).measurable
  have me : MeasurableSet E := (measurable_snd measurableSet_Icc).inter
    ((measurableSet_le (((measurable_planar ..).comp measurable_snd).dist measurable_const)
      measurable_const).inter (measurableSet_le measurable_const
        (mass_measurable b l r mv measurable_snd)))
  apply many_sections (μ:=law b) (ν:=ν₀) me
  filter_upwards [times,tube,H] with x hx hy hh
  exact hh.trans (measureReal_mono fun z hz => ⟨hx,hy,hz⟩)

end ComplexWeierstrass.Past

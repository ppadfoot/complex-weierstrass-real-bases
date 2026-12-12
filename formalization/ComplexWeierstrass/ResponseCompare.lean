import ComplexWeierstrass.LocalPairs
import ComplexWeierstrass.ResponseZoom

/-! Transferring the model bound to pairs of points of the translated curve. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {r g B S L : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {A : Set (ℝ × ℝ)} {D : ℝ → Columns} {Y : ℝ × ℝ → Plane}


open Past

variable {b l : ℝ} {c : ℂ}

theorem compare_pairs {φ : ℝ × ℝ → ℝ} (mφ : Measurable φ)
    {M : ℝ × ℝ → Point} (mm : Measurable M) {f : ℝ → Plane} (mf : Measurable f)
    {ξ : Measure (ℝ × ℝ)} [IsFiniteMeasure ξ] {p : Param} {s : ℝ} (ps : 0 < s)
    (approx : ∀ᵐ z ∂ξ, φ z ∈ Icc (0:ℝ) 1 →
      dist (f (φ z)) (s • output p (M z)) ≤ s*(r/4)) :
    ((ξ.map φ).prod (ξ.map φ)).real (nearPairs f (s*(r/2))) ≤
      ((ξ.map M).prod (ξ.map M)).real (similar r p) := by
  have mn : MeasurableSet (nearPairs f (s*(r/2))) :=
    (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
      (measurableSet_le ((mf.comp measurable_fst).dist (mf.comp measurable_snd)) measurable_const))
  rw [Measure.map_prod_map ξ ξ mφ mφ,Measure.map_prod_map ξ ξ mm mm,
    Measure.real_def,Measure.real_def,Measure.map_apply (mφ.prodMap mφ) mn,
    Measure.map_apply (mm.prodMap mm) (similar_meas ..)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae approx,
    Measure.quasiMeasurePreserving_snd.ae approx] with z h₁ h₂
  rintro ⟨hx,hy,h⟩
  have H := (dist_triangle4_left _ _ _ _).trans (add_le_add h (add_le_add (h₁ hx) (h₂ hy)))
  rw [dist_smul₀,Real.norm_of_nonneg ps.le] at H
  change dist (output p (M z.2)) (output p (M z.1)) ≤ r
  rw [dist_comm]
  exact (mul_le_mul_iff_right₀ ps).mp (H.trans_eq (by ring))

theorem similar_integrable (η : Measure Point) [IsFiniteMeasure η] (r : ℝ) :
    Integrable (fun p => (η.prod η).real (similar r p)) directions := by
  let T := {z : (Point × Point) × Param | z.1 ∈ similar r z.2}
  have mt : MeasurableSet T := by
    unfold T
    simp only [similar,mem_ofPred_eq,output,move]
    exact measurableSet_le (by fun_prop) measurable_const
  have m : Measurable (fun p => (η.prod η) (similar r p)) := measurable_measure_prodMk_right mt
  refine Integrable.of_bound m.ennreal_toReal.aestronglyMeasurable ((η.prod η).real univ)
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

theorem comparison (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ (V : PhaseTorus) (n : ℕ) (r : ℝ), C*q^n ≤ r/4 →
      ∀ᵐ p ∂directions, ∀ (ξ : Measure (ℝ × ℝ)) [IsFiniteMeasure ξ],
      (∀ᵐ z ∂ξ, z.2 ∈ Icc (0:ℝ) 1) →
      let φ := pointAt b n
      let M := model (columns b l V c) (valueAt b l V n)
      let f := planar b l (vary V c (l^n) p)
      ((ξ.map φ).prod (ξ.map φ)).real (nearPairs f (l^n*(r/2))) ≤
        ((ξ.map M).prod (ξ.map M)).real (similar r p) := by
  obtain ⟨C,q,pc,pq,hq,H⟩ := approximation hb hl hl' hs hs'
  refine ⟨C,q,pc,pq,hq,fun V n r h => ?_⟩
  filter_upwards [params_bound] with p hp
  intro ξ _ hx φ M f
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have pn := pow_pos pl n
  have mm : Measurable M :=
    ((columns_meas b l V c).comp measurable_fst).prodMk (valueAt_meas b l V n)
  refine compare_pairs (pointAt_meas ..) mm (measurable_planar ..) pn ?_
  exact hx.mono fun z hz hh => (H V n p hp z hz hh).trans (mul_le_mul_of_nonneg_left h pn.le)

end ComplexWeierstrass.Response

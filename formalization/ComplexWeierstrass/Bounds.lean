import ComplexWeierstrass.Curve
import ComplexWeierstrass.Cubes
import Weierstrass.MainTheorem

/-! Hausdorff bounds on the actual curve with arbitrary prescribed phases.
All graphs here are in ℝ × ℂ. A scalar graph is used only after projection. -/
noncomputable section
open Set Filter MeasureTheory Metric Weierstrass
open scoped Topology ENNReal NNReal
namespace ComplexWeierstrass

private theorem first : LipschitzWith 1 (Prod.fst : ℝ × ℂ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]; exact le_max_left _ _

private theorem second : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]; exact le_max_right _ _

theorem image_le_graph (f : ℝ → ℂ) (E : Set ℝ) :
    dimH (f '' E) ≤ dimH (spaceGraph f E) := by
  simpa only [spaceGraph,image_image] using second.dimH_image_le (spaceGraph f E)

theorem time_le_graph (f : ℝ → ℂ) (E : Set ℝ) :
    dimH E ≤ dimH (spaceGraph f E) := by
  simpa only [spaceGraph,image_image,image_id'] using first.dimH_image_le (spaceGraph f E)

theorem positive_length_dimH {E : Set ℝ} (hE : volume E ≠ 0) : dimH E = 1 := by
  apply le_antisymm
  · simpa only [Real.dimH_univ_eq_finrank,Module.finrank_self,Nat.cast_one] using
      dimH_mono (subset_univ E)
  · by_contra! h
    exact hE (measure_zero_of_dimH_lt (d := 1) (by simp; exact Measure.AbsolutelyContinuous.rfl) (by simpa using h))

theorem shear (f : ℝ → ℂ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) (E : Set ℝ) :
    dimH (spaceGraph (f + g) E) = dimH (spaceGraph f E) := by
  have F := first.locallyLipschitz
  have G := second.locallyLipschitz
  have H := hg.comp F
  have aux {h : ℝ × ℂ → ℝ × ℂ} (L : LocallyLipschitz h) (s : Set (ℝ × ℂ)) :
      dimH (h '' s) ≤ dimH s := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro x _
    obtain ⟨K,t,ht,hK⟩ := L x
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  apply le_antisymm
  · simpa only [spaceGraph,image_image,Function.comp_apply,Pi.add_apply]
      using aux (F.prodMk (G.add H)) (spaceGraph f E)
  · simpa only [spaceGraph,image_image,Function.comp_apply,Pi.add_apply,add_sub_cancel_right]
      using aux (F.prodMk (G.sub H)) (spaceGraph (f+g) E)

theorem holder_graph_time_bound (f : ℝ → ℂ) {C d : ℝ} (hC : 0 ≤ C)
    (hd : 0 < d) (hd1 : d ≤ 1) (H : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C * |x-y| ^ d)
    (E : Set ℝ) : dimH (spaceGraph f E) ≤ ENNReal.ofReal (1/d) := by
  let D : ℝ≥0 := ⟨d,hd.le⟩
  have hp : 0 < D := hd
  rw [ENNReal.ofReal_div_of_pos hd,ENNReal.ofReal_one,ENNReal.ofReal_eq_coe_nnreal hd.le]
  have he : dimH E ≤ 1 := by
    simpa only [Real.dimH_univ_eq_finrank,Module.finrank_self,Nat.cast_one] using
      dimH_mono (subset_univ E)
  apply le_trans _ (ENNReal.div_le_div_right he (D : ℝ≥0∞))
  apply dimH_image_le_of_locally_holder_on hp
  intro x _
  refine ⟨⟨1+C,by positivity⟩,ball x (1/2),mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds _ (by norm_num)),?_⟩
  intro y hy z hz
  have hyz : |y-z| ≤ 1 := by
    rw [← Real.dist_eq]
    linarith [dist_triangle_right y z x,mem_ball.mp hy,mem_ball.mp hz]
  change edist (y,f y) (z,f z) ≤ ENNReal.ofNNReal (NNReal.mk (1+C) (by positivity)) * edist y z ^ d
  rw [edist_dist,edist_dist,← ENNReal.ofReal_eq_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hd.le,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Prod.dist_eq,Real.dist_eq]
  change max (dist y z) (dist (f y) (f z)) ≤ (1+C)*|y-z|^d
  rw [Real.dist_eq,dist_eq_norm,add_mul,one_mul]
  have h := Real.self_le_rpow_of_le_one (abs_nonneg _) hyz hd1
  apply max_le
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · exact (H y z hyz).trans (le_add_of_nonneg_left (by positivity))

theorem upper_bounds {b a d : ℝ} (hb : 1 < b) (hd : 0 < d) (hd1 : d < 1)
    (hda : d ≤ a) (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) (E : Set ℝ) :
    dimH ((curve b a θ + g) '' E) ≤ ENNReal.ofReal (min 2 (1/d)) ∧
    dimH (spaceGraph (curve b a θ + g) E) ≤ ENNReal.ofReal (min (3-2*d) (1/d)) := by
  obtain ⟨C,hC,H⟩ := curve_holder hb hd hd1 hda
  have bound := holder_graph_time_bound _ hC.le hd hd1.le (H θ) E
  rw [ENNReal.ofReal_min, ENNReal.ofReal_min, shear _ hg]
  refine ⟨le_min ?_ ((image_le_graph _ _).trans ?_),
    le_min (dimH_complex_holder_graph_le _ hC.le hd.le hd1.le (H θ) E) bound⟩
  · apply (dimH_mono (subset_univ _)).trans
    rw [Real.dimH_univ_eq_finrank, Complex.equivRealProdCLM.toLinearEquiv.finrank_eq,
        Module.finrank_prod, Module.finrank_self]
    norm_num
  · rw [shear _ hg]; exact bound

/-- At the endpoint and beyond the dimension of the graph is exactly one. -/
theorem graph_endpoint {b a : ℝ} (hb : 1 < b) (ha : 1 ≤ a)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ} (hE : volume E ≠ 0) :
    dimH (spaceGraph (curve b a θ + g) E) = 1 := by
  apply le_antisymm
  · have lim : Tendsto (fun d : ℝ => ENNReal.ofReal (3-2*d)) (𝓝[<] 1) (𝓝 1) := by
      have hh : Continuous (fun d : ℝ => ENNReal.ofReal (3-2*d)) := ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun d : ℝ => 3-2*d))
      simpa [show (3:ℝ)-2=1 by norm_num] using (hh.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with d hd1 hd
    exact (upper_bounds hb hd hd1 (le_trans (le_of_lt hd1) ha) θ hg E).2.trans
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · exact (positive_length_dimH hE).ge.trans (time_le_graph _ _)



/-- Positive length in any bounded set suffices for the real graph projection.
The argument uses outer mass and needs no Borel hypothesis on the image. -/
theorem scalar_lower {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {E : Set ℝ} (hbd : Bornology.IsBounded E) (hE : volume E ≠ 0) :
    ENNReal.ofReal (2-a) ≤ dimH (graph b (b ^ (-a)) θ E) := by
  obtain ⟨hl,h1,he⟩ := subcritical_params hb ha ha1
  have hl0 := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  obtain ⟨C,hC⟩ := hbd.exists_norm_le
  let R := |C|+1
  let I := Icc (-R) R
  have hR : 0 < R := by dsimp [R]; positivity
  have sub : E ⊆ I := by
    intro x hx
    have H := hC x hx
    rw [Real.norm_eq_abs] at H
    exact abs_le.mp (H.trans ((le_abs_self C).trans (by dsimp [R]; linarith)))
  have hi : (interior I).Nonempty := by
    rw [show I = Icc (-R) R from rfl,interior_Icc]
    exact ⟨0,neg_lt_zero.mpr hR,hR⟩
  have hI : Bornology.IsBounded I := isBounded_Icc _ _
  have := graphMeasure_probability hl0.le h1 b θ hi hI
  have law := (graph_and_measure_real_base hb hl h1 θ I ordConnected_Icc hi).2 hI
  rw [← dimension_formula,he] at law
  apply law.le_dimH_of_positive_mass
  have h := Measure.le_map_apply_image (μ := (volume I)⁻¹ • volume.restrict I)
    (continuous_graphMap hl0.le h1 b θ).measurable.aemeasurable E
  rw [Measure.smul_apply,Measure.restrict_apply' measurableSet_Icc,
    inter_eq_self_of_subset_left sub,smul_eq_mul] at h
  exact ne_of_gt ((ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (hI.measure_lt_top (μ := volume)).ne) hE).trans_le h)

theorem graph_lower {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g)
    {E : Set ℝ} (hbd : Bornology.IsBounded E) (hE : volume E ≠ 0) :
    ENNReal.ofReal (2-a) ≤ dimH (spaceGraph (curve b a θ + g) E) := by
  rw [shear _ hg]
  let π₁ (p : ℝ × ℂ) : ℂ := ⟨p.1,p.2.re⟩
  have hπ : LipschitzWith 2 π₁ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq,dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [π₁,Complex.sub_re,Complex.sub_im,NNReal.coe_ofNat,two_mul]
    exact add_le_add (le_max_left _ _) ((Complex.abs_re_le_norm (x.2-y.2)).trans (le_max_right _ _))
  apply (scalar_lower hb ha ha1 θ hbd hE).trans
  have h := hπ.dimH_image_le (spaceGraph (curve b a θ) E)
  rw [spaceGraph,image_image] at h
  exact h

end ComplexWeierstrass

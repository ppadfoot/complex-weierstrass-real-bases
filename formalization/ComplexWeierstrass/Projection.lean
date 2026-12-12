import ComplexWeierstrass.Range

/-! Recover the projection lower bounds from the scalar formalization, and
reduce the rough case to small balls for the unperturbed space graph. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter Weierstrass
open scoped ENNReal NNReal Topology

theorem SmallBalls.pullback {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} {F : X → Y}
    (hF : LocallyLipschitz F) (H : SmallBalls (μ.map F) d) : SmallBalls μ d := by
  intro s hs hs'
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  have mf := hF.continuous.measurable
  filter_upwards [ae_of_ae_map mf.aemeasurable (H t (hs.trans ht.le) ht')] with x hx
  obtain ⟨K,U,hU,hK⟩ := hF x
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hU
  have K' : 0 < (K:ℝ)+1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ,(scale_zero K').eventually hx,absorb ht (((K:ℝ)+1)^t)]
    with r hr h h'
  have b : ball x r ⊆ F ⁻¹' ball (F x) (((K:ℝ)+1)*r) := by
    intro z hz
    have hz' := sub (ball_subset_ball hr.2.le hz)
    apply mem_ball.mpr
    apply (hK.dist_le_mul z hz' x (mem_of_mem_nhds hU)).trans_lt
    rw [add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le K.2).trans_lt
      (lt_add_of_pos_right _ hr.1)
  have bd : μ (ball x r) ≤ (μ.map F) (ball (F x) (((K:ℝ)+1)*r)) := by
    rw [Measure.map_apply mf measurableSet_ball]
    exact measure_mono b
  apply (ENNReal.toReal_mono (measure_ne_top _ _) bd).trans
  apply h.trans
  rwa [Real.mul_rpow K'.le hr.1.le]

theorem graph_smallBalls_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : LocallyLipschitz g)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) {s : ℝ}
    (H : SmallBalls (observed (track f) E) s) :
    SmallBalls (observed (track (f+g)) E) s := by
  have ht : Continuous (track (f+g)) := continuous_id.prodMk (hf.add hg.continuous)
  let := observed_probability ht hE hp
  let F (p : ℝ × ℂ) := (p.1,p.2 - g p.1)
  have h₁ : LipschitzWith 1 (Prod.fst : ℝ × ℂ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,Prod.dist_eq];exact le_max_left _ _
  have h₂ : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,Prod.dist_eq];exact le_max_right _ _
  have L : LocallyLipschitz F := h₁.locallyLipschitz.prodMk
    (h₂.locallyLipschitz.sub (hg.comp h₁.locallyLipschitz))
  apply SmallBalls.pullback L
  rw [observed,Measure.map_map L.continuous.measurable ht.measurable,
    show F ∘ track (f+g) = track f by ext x <;> simp [F,track]]
  exact H

theorem scalar_graph_smallBalls {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {E : Set ℝ} (hbd : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    SmallBalls (observed (track (curve b a θ)) E) (2-a) := by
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
  let := graphMeasure_probability hl0.le h1 b θ hi hI
  have law := (graph_and_measure_real_base hb hl h1 θ I ordConnected_Icc hi).2 hI
  rw [← dimension_formula,he] at law
  have exact' : Exact (graphMeasure b (b ^ (-a)) θ I) (2-a) := law
  let π₁ (p : ℝ × ℂ) : ℂ := ⟨p.1,p.2.re⟩
  have hπ : LipschitzWith 2 π₁ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq,dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [π₁,Complex.sub_re,Complex.sub_im,NNReal.coe_ofNat,two_mul]
    exact add_le_add (le_max_left _ _) ((Complex.abs_re_le_norm (x.2-y.2)).trans (le_max_right _ _))
  have ht : Continuous (track (curve b a θ)) :=
    continuous_id.prodMk (continuous_curve hb ha θ)
  let := observed_probability ht hbd hp
  apply SmallBalls.pullback hπ.locallyLipschitz
  apply exact'.smallBalls.of_ac
  rw [observed,Measure.map_map hπ.continuous.measurable ht.measurable]
  have ac : lengthLaw E ≪ lengthLaw I :=
    Measure.smul_absolutelyContinuous.trans ((Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume sub)).trans
        (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr
          (hI.measure_lt_top (μ := volume)).ne)))
  exact ac.map (continuous_graphMap hl0.le h1 b θ).measurable

/-- An unconditional lower bound on both laws for every real base and
every prescribed sequence, including all locally Lipschitz perturbations. -/
theorem projection_bounds {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    let f := curve b a θ + g
    SmallBalls (observed (track f) E) (2-a) ∧ SmallBalls (observed f E) 1 ∧
    1 ≤ dimH (f '' E) ∧ LowerBox (f '' E) 1 ∧ LowerBox (spaceGraph f E) (2-a) := by
  have hf := (continuous_curve hb ha θ).add hg.continuous
  let := observed_probability hf hE hp
  have h := graph_smallBalls_add (continuous_curve hb ha θ) hg hE hp
    (scalar_graph_smallBalls hb ha ha1 θ hE hp)
  have img := curve_range hb ha ha1 θ hg hE hp (by linarith : 1 < 2-a) h
  rw [show (2-a-1)/(1-a) = 1 by rw [show 2-a-1=1-a by ring,div_self (by linarith)]] at img
  have lower := img.le_dimH (observed_image_mass hf hE hp)
  exact ⟨h,img,by simpa using lower,lowerBox_of_dimH lower,
    lowerBox_of_dimH (graph_lower hb ha ha1 θ hg hE hp)⟩

/-- One sharp input on the unperturbed space graph yields all six
conclusions of Theorem A in the rough range, including the perturbations. -/
theorem rough_of_unperturbed_graph {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (space : SmallBalls (observed (track (curve b a θ)) E) (min (3-2*a) (1/a)))
    {g : ℝ → ℂ} (hg : LocallyLipschitz g) :
    Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
    Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a)) :=
  rough_of_graph hb ha ha1 θ hg hE hp
    (graph_smallBalls_add (continuous_curve hb ha θ) hg hE hp space)

end ComplexWeierstrass

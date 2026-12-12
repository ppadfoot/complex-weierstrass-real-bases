import ComplexWeierstrass.RectangleGain

/-! Selection of a single coarse cell whose normalized height law
retains a controlled fraction of length. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l r L M C D : ℝ} {V : PhaseTorus} {G : Set ℝ}

theorem cell_of_mass (hr : 0 < r) (hL : 0 < L)
    (sub : G ⊆ Icc (0:ℝ) 1) (big : 1/2 ≤ volume.real G)
    (low : ∀ x ∈ G, L ≤ valueMass b l V x r) :
    ∃ y : Plane, L/2 ≤ volume.real (G ∩ (planar b l V ⁻¹' closedBall y (2*r))) := by
  let F := planar b l V
  let ν := Fibres.length.map F
  have mf : Measurable F := measurable_planar b l V
  let _ := Measure.isProbabilityMeasure_map (μ:=Fibres.length) mf.aemeasurable
  obtain ⟨S,cover,count⟩ := large_ball_cover (ν:=ν) (S:=univ) (T:=F '' G) hr hL (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨low x hx,subset_univ _⟩)
  rw [probReal_univ] at count
  let A (y : Plane) := G ∩ (F ⁻¹' closedBall y (2*r))
  have hs : G ⊆ ⋃ y ∈ S, A y := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := cover _ (mem_image_of_mem F hx)
    exact mem_iUnion₂.mpr ⟨y,hy,hx,hxy⟩
  have hfin : volume (⋃ y ∈ S, A y) ≠ ⊤ :=
    ((measure_mono (iUnion₂_subset fun _ _ => inter_subset_left.trans sub)).trans_lt
      (isCompact_Icc.measure_lt_top (μ:=volume))).ne
  have h₁ := big.trans ((measureReal_mono hs hfin).trans (measureReal_biUnion_finset_le S A))
  have hn : S.Nonempty := by
    by_contra! h
    simp [h] at h₁
    norm_num at h₁
  by_contra! h
  have h₂ := Finset.sum_lt_sum_of_nonempty hn (fun i _ =>
    show volume.real (A i) < L/2 from h i)
  rw [Finset.sum_const,nsmul_eq_mul] at h₂
  linarith

theorem select_cell (hr : 0 < r) (hL : 0 < L) (hC : 0 < C) (hCL : 2 ≤ C*L)
    (mg : MeasurableSet G) (sub : G ⊆ Icc (0:ℝ) 1) (big : 1/2 ≤ volume.real G)
    (low : ∀ x ∈ G, L ≤ valueMass b l V x r)
    (up : ∀ x ∈ G, (imageLaw b l V (Icc (-1) 2)).real
      (closedBall (planar b l V x) (D+2*r)) ≤ M) :
    ∃ (y : Plane) (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal C • volume ∧
      (∀ᵐ x ∂μ, x ∈ G) ∧ (∀ᵐ x ∂μ, dist (planar b l V x) y ≤ 2*r) ∧
      (imageLaw b l V (Icc (-1) 2)).real (closedBall y D) ≤ M := by
  obtain ⟨y,hy⟩ := cell_of_mass hr hL sub big low
  let A := G ∩ (planar b l V ⁻¹' closedBall y (2*r))
  have ma : MeasurableSet A := mg.inter ((measurable_planar ..) measurableSet_closedBall)
  have bd : Bornology.IsBounded A :=
    (isBounded_Icc (0:ℝ) 1).subset (inter_subset_left.trans sub)
  have ha : 0 < volume.real A := (half_pos hL).trans_le hy
  have hp : volume A ≠ 0 := by
    intro h
    rw [Measure.real_def,h,ENNReal.toReal_zero] at ha
    exact lt_irrefl _ ha
  have hμ := length_probability bd hp
  have h : ∀ᵐ x ∂lengthLaw A, x ∈ A := by
    apply ae_iff.mpr
    rw [lengthLaw,Measure.smul_apply,ae_iff.mp (ae_restrict_mem (μ:=volume) ma),smul_zero]
  refine ⟨y,lengthLaw A,hμ,?_,h.mono fun _ hx => hx.1,h.mono fun _ hx => hx.2,?_⟩
  · have hc : (volume.real A)⁻¹ ≤ C := (inv_le_iff_one_le_mul₀ ha).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hy hC.le])
    have he : (volume A)⁻¹ ≤ ENNReal.ofReal C := by
      rwa [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp),ENNReal.toReal_inv,
        ENNReal.ofReal_le_ofReal_iff hC.le]
    intro T
    rw [lengthLaw,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul' he (Measure.restrict_le_self _)
  · obtain ⟨x,hx⟩ := h.exists
    have : IsFiniteMeasure (imageLaw b l V (Icc (-1) 2)) := by unfold imageLaw;infer_instance
    refine (measureReal_mono ?_).trans (up x hx.1)
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle_right z (planar b l V x) y).trans
      (add_le_add (mem_closedBall.mp hz) (show dist (planar b l V x) y ≤ 2*r from hx.2)))

end ComplexWeierstrass.Past

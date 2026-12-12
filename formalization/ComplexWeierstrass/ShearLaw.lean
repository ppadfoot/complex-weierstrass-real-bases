import ComplexWeierstrass.GainRates

/-! Disintegration of actual Gaussian collision integrals into the pairs
estimated by the moment argument. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Set Noise
open scoped ENNReal Topology ProbabilityTheory

abbrev Point := ℝ × Plane
abbrev Data := (ℝ × ℝ) × Plane × Plane

def shuffle (p : Data) : Point × Point := ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem measurable_shuffle : Measurable shuffle := by unfold shuffle;fun_prop

def twinKernel (κ : Kernel ℝ Plane) :=
  Kernel.prodMkRight ℝ κ ×ₖ Kernel.prodMkLeft ℝ κ

variable (σ : Measure ℝ) [IsFiniteMeasure σ] (κ : Kernel ℝ Plane) [IsFiniteKernel κ]

instance : IsFiniteKernel (twinKernel κ) := by unfold twinKernel;infer_instance

theorem twin_apply (t : ℝ × ℝ) : twinKernel κ t = (κ t.1).prod (κ t.2) := by
  rw [twinKernel,Kernel.prod_apply,Kernel.prodMkLeft_apply,Kernel.prodMkRight_apply]

theorem shuffle_law :
    ((σ.prod σ) ⊗ₘ twinKernel κ).map shuffle = (σ ⊗ₘ κ).prod (σ ⊗ₘ κ) := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply measurable_shuffle (hs.prod ht),
    Measure.compProd_apply (measurable_shuffle (hs.prod ht)),Measure.prod_prod,
    Measure.compProd_apply hs,Measure.compProd_apply ht,
    ← lintegral_prod_mul (Kernel.measurable_kernel_prodMk_left (κ:=κ) hs).aemeasurable
      (Kernel.measurable_kernel_prodMk_left (κ:=κ) ht).aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [twin_apply]
  have e : Prod.mk p ⁻¹' (shuffle ⁻¹' (s ×ˢ t)) =
      (Prod.mk p.1 ⁻¹' s) ×ˢ (Prod.mk p.2 ⁻¹' t) := rfl
  rw [e,Measure.prod_prod]

def project (u : Plane) (x : Point) := x.2+x.1 • u

def test (R : ℝ) (u : Plane) (p : Point × Point) :=
  probe R⁻¹ 0 (project u p.1 - project u p.2)

def collisions (ζ : Measure Point) (R : ℝ) (u : Plane) :=
  ∫ p, test R u p ∂ζ.prod ζ

theorem test_pos (R : ℝ) (u : Plane) (p : Point × Point) : 0 < test R u p :=
  Real.exp_pos _

theorem test_le (R : ℝ) (u : Plane) (p : Point × Point) : test R u p ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg' _)) (by norm_num))

theorem test_cont (R : ℝ) : Continuous (Function.uncurry (test R)) := by
  unfold Function.uncurry test probe Noise.sq project
  fun_prop

variable {X : Type*} [MeasurableSpace X] {ω : Measure X} [IsProbabilityMeasure ω]
    {Z : X → Plane}

theorem integrable_test {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → Plane} {g : Y → Point × Point} (R : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun y => test R (f y) (g y)) ν := by
  refine (integrable_const (1:ℝ)).mono'
    ((test_cont R).measurable.comp (hf.prodMk hg)).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_pos (test_pos _ _ _)]
    exact test_le _ _ _

theorem collisions_integrable (ζ : Measure Point) [IsFiniteMeasure ζ]
    (hZ : Measurable Z) (R : ℝ) : Integrable (fun w => collisions ζ R (Z w)) ω :=
  (integrable_test (ν:=ω.prod (ζ.prod ζ)) R (hZ.comp measurable_fst) measurable_snd).integral_prod_left

theorem collisions_nonneg (ζ : Measure Point) (R : ℝ) (u : Plane) : 0 ≤ collisions ζ R u :=
  integral_nonneg fun p => (test_pos R u p).le

theorem disintegrate_collision (hZ : Measurable Z) (R : ℝ) :
    (∫ w, collisions (σ ⊗ₘ κ) R (Z w) ∂ω) =
      ∫ p, pair ω Z (κ p.1) (κ p.2) (p.1-p.2) R ∂σ.prod σ := by
  let ζ := σ ⊗ₘ κ
  let F (p : Point × Point) := ∫ w, test R (Z w) p ∂ω
  have hi := integrable_test (ν:=ω.prod (ζ.prod ζ)) R (hZ.comp measurable_fst) measurable_snd
  have hF : Integrable F (ζ.prod ζ) := hi.integral_prod_right
  have mF : Measurable F :=
    ((test_cont R).measurable.comp
      ((hZ.comp measurable_snd).prodMk (measurable_fst (β:=X)))).stronglyMeasurable.integral_prod_right'.measurable
  have e : (∫ w, collisions ζ R (Z w) ∂ω) = ∫ p, F p ∂ζ.prod ζ := integral_integral_swap hi
  rw [e]
  have law : ζ.prod ζ = ((σ.prod σ) ⊗ₘ twinKernel κ).map shuffle := (shuffle_law σ κ).symm
  rw [law] at hF ⊢
  rw [integral_map measurable_shuffle.aemeasurable mF.aestronglyMeasurable,
    Measure.integral_compProd (f:=fun a => F (shuffle a)) (hF.comp_measurable measurable_shuffle)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [twin_apply]
  have hi' := integrable_test (ν:=ω.prod ((κ p.1).prod (κ p.2))) R
    (hZ.comp measurable_fst) (measurable_shuffle.comp ((measurable_const (a:=p)).prodMk measurable_snd))
  unfold F pair
  refine (integral_prod_symm _ hi').symm.trans ?_
  simp only [Function.comp_apply]
  apply integral_congr_ae
  filter_upwards with a
  unfold test shuffle project shifted
  simp only
  congr 1
  rw [sub_smul]
  abel

end ComplexWeierstrass.Shear

import ComplexWeierstrass.ShearLaw

/-! Strict power saving for the mean collision of a disintegrated measure. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Set Noise Metric
open scoped ENNReal Topology ProbabilityTheory

def TimeBound (σ : Measure ℝ) (A h : ℝ) : Prop :=
  σ univ ≤ 1 ∧ ∀ x r, 0 < r → r ≤ 1 → σ (ball x r) ≤ ENNReal.ofReal (A*r^h)

def close (r : ℝ) := {x : ℝ × ℝ | |x.1-x.2| < r}

theorem close_meas (r : ℝ) : MeasurableSet (close r) :=
  measurableSet_lt ((measurable_fst.sub measurable_snd).abs) measurable_const

variable {σ : Measure ℝ} [IsFiniteMeasure σ] {κ : Kernel ℝ Plane} [IsFiniteKernel κ]
    {A B C h t β R r : ℝ} {p : ℕ}

theorem close_bound (hA : 0 < A) (H : TimeBound σ A h) (hr : 0 < r) (hr' : r ≤ 1) :
    (σ.prod σ).real (close r) ≤ A*r^h := by
  have E (x : ℝ) : Prod.mk x ⁻¹' close r = ball x r := by
    ext y
    simp [close,Real.dist_eq,abs_sub_comm x y]
  have bd : (σ.prod σ) (close r) ≤ ENNReal.ofReal (A*r^h) := by
    rw [Measure.prod_apply (close_meas r)]
    refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (A*r^h))
      (fun x => by rw [E];exact H.2 x r hr hr')).trans ?_
    rw [lintegral_const]
    exact mul_le_of_le_one_right' H.1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bd).trans_eq (ENNReal.toReal_ofReal (by positivity))

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] {ω : Measure X} [IsProbabilityMeasure ω]
    {Z : X → Plane}

theorem single_scale (hZ : Continuous Z) (hR : 1 ≤ R)
    (rates : Rates p β t h) (hb : 0 < β) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (M : MomentAt ω Z β p C) (hmass : σ univ ≤ 1)
    (ha : (σ.prod σ).real (close (R^(-rates.δ))) ≤ A*(R^(-rates.δ))^h)
    (hf : ∀ x, bound (κ x) R (B*R^(-rates.τ))) :
    (∫ w, collisions (σ ⊗ₘ κ) R (Z w) ∂ω) ≤
      (cost B + C + A * cost B) * R^(-rates.s) := by
  let r := R^(-rates.δ)
  let L := cost B * R^(-rates.τ)
  let U := (cost B + C) * R^(-rates.s)
  have hR' := zero_lt_one.trans_le hR
  have hK : 0 < cost B := by unfold cost;positivity
  have hL : 0 < L := by unfold L;positivity
  have hU : 0 < U := by unfold U;positivity
  have hu : (σ.prod σ).real univ ≤ 1 := by
    have bd : σ.real univ ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top hmass).trans_eq ENNReal.toReal_one
    rw [← univ_prod_univ,measureReal_prod_prod]
    exact mul_le_one₀ bd measureReal_nonneg bd
  have hI : Integrable ((close r).indicator (fun _ => L)) (σ.prod σ) :=
    (integrable_const L).indicator (close_meas r)
  rw [disintegrate_collision σ κ hZ.measurable]
  have nn (x : ℝ × ℝ) : 0 ≤ pair ω Z (κ x.1) (κ x.2) (x.1-x.2) R :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have he (x : ℝ × ℝ) : pair ω Z (κ x.1) (κ x.2) (x.1-x.2) R ≤
      U + (close r).indicator (fun _ => L) x := by
    by_cases hx : x ∈ close r
    · rw [indicator_of_mem hx]
      exact (near_rate hZ hR rates (hf _) (hf _) _).trans (le_add_of_nonneg_left hU.le)
    · rw [indicator_of_notMem hx,add_zero]
      exact far_rate hZ hR rates hb hB hC M (hf _) (hf _) (not_lt.mp hx)
  refine (integral_mono_of_nonneg (ae_of_all _ nn) ((integrable_const U).add hI)
    (ae_of_all _ he)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hI,integral_const,
    integral_indicator_const L (close_meas r),smul_eq_mul,smul_eq_mul,add_mul]
  refine add_le_add (mul_le_of_le_one_left hU.le hu) ?_
  refine (mul_le_mul_of_nonneg_right ha hL.le).trans ?_
  have eq : A*r^h * L = A * cost B * R^(-(rates.τ+rates.δ*h)) := by
    unfold r L
    rw [← Real.rpow_mul hR'.le,neg_mul,neg_add,Real.rpow_add hR']
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR
    (neg_le_neg rates.near)) (by positivity)

theorem averaged_rate (hZ : Continuous Z) (hR : 1 ≤ R)
    (rates : Rates p β t h) (hb : 0 < β) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (M : MomentAt ω Z β p C) (htime : TimeBound σ A h)
    (hf : ∀ x, bound (κ x) R (B*R^(-rates.τ))) :
    (∫ w, collisions (σ ⊗ₘ κ) R (Z w) ∂ω) ≤
      (cost B + C + A * cost B) * R^(-rates.s) := by
  have hp := zero_lt_one.trans_le hR
  exact single_scale hZ hR rates hb hA hB hC M htime.1
    (close_bound hA htime (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr rates.δpos.le))) hf

end ComplexWeierstrass.Shear

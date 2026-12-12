import ComplexWeierstrass.Statements
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiation moves the exponent down by exactly one. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def factor : ℂ := ((2*Real.pi : ℝ) : ℂ)*Complex.I

theorem factor_ne_zero : factor ≠ 0 := by
  unfold factor
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

theorem deriv_summand {b a : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (summand b a θ n) (factor * summand b (a-1) θ n x) x := by
  have h := ((((hasDerivAt_id' x).const_mul (b^n)).add_const (θ n)).const_mul
    (2*Real.pi)).ofReal_comp
  have K := ((h.mul_const Complex.I).cexp).const_mul (((b ^ (-a)) ^ n : ℝ) : ℂ)
  have ex : b ^ (-(a-1)) = b ^ (-a) * b := by
    rw [show -(a-1) = -a+1 by ring,Real.rpow_add (zero_lt_one.trans hb),Real.rpow_one]
  unfold summand factor
  rw [ex,mul_pow, Complex.ofReal_mul]
  convert K using 1 <;> try rfl
  all_goals push_cast
  all_goals ring

theorem curve_hasDerivAt {b a : ℝ} (hb : 1 < b) (ha : 1 < a) (θ : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (curve b a θ) (factor * curve b (a-1) θ x) x := by
  have ha0 := zero_lt_one.trans ha
  have hd := sub_pos.mpr ha
  have h0 := Real.rpow_nonneg (zero_lt_one.trans hb).le (-(a-1))
  have h1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr hd)
  have sum := (summable_geometric_of_lt_one h0 h1).mul_left ‖factor‖
  have bd (n : ℕ) (y : ℝ) : ‖factor * summand b (a-1) θ n y‖ ≤ ‖factor‖ * (b^(-(a-1)))^n := by
    rw [summand,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h0 n)]
  have H := hasDerivAt_tsum (g := summand b a θ)
    (g' := fun n y => factor * summand b (a-1) θ n y) sum (deriv_summand hb θ)
    bd (hasSum_curve hb ha0 θ 0).summable x
  rw [tsum_mul_left,← curve_eq_tsum hb hd] at H
  simpa only [← curve_eq_tsum hb ha0] using H

theorem separated_of_deriv {f : ℝ → ℂ} {D : ℂ} {x : ℝ} (h : HasDerivAt f D x) (hD : D ≠ 0) :
    ∃ n : ℕ, ∀ z, |z-x| < 1/(n+1:ℝ) → |z-x| ≤ (n+1:ℝ) * dist (f z) (f x) := by
  have hd : 0 < ‖D‖/2 := half_pos (norm_pos_iff.mpr hD)
  have he := h.tendsto_slope.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hD)))
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hδ hd)
  refine ⟨n,?_⟩
  intro z hz
  by_cases e : z = x
  · simp [e]
  have low : 1/(n+1:ℝ) < ‖slope f x z‖ :=
    (hn.trans_le (min_le_right _ _)).trans (H
      (by rw [Real.dist_eq];exact hz.trans (hn.trans_le (min_le_left _ _))) e)
  rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_eq_div] at low
  have hzx : 0 < |z-x| := abs_pos.mpr (sub_ne_zero.mpr e)
  rw [div_lt_div_iff₀ (by positivity) hzx,one_mul,mul_comm] at low
  rw [dist_eq_norm]
  exact low.le



/-- Local separation on a countable cover is enough. Self intersections
are allowed. The sets of separation need not be measurable. -/
theorem derivative_smallBalls {f : ℝ → ℂ} (hf : Continuous f) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (reg : ∀ᵐ x ∂volume.restrict E, ∃ D, HasDerivAt f D x ∧ D ≠ 0) :
    SmallBalls (observed f E) 1 := by
  let μ := volume.restrict E
  let : IsFiniteMeasure μ := ⟨by
    unfold μ;rw [Measure.restrict_apply_univ];exact hE.measure_lt_top⟩
  let ν := μ.map f
  let G (i : ℕ × ℤ) := {x : ℝ | ⌊(i.1+1:ℝ)*x⌋ = i.2 ∧
    ∀ z, |z-x| < 1/(i.1+1:ℝ) → |z-x| ≤ (i.1+1:ℝ)*dist (f z) (f x)}
  have full : ∀ᵐ x ∂μ, x ∈ ⋃ i, G i := by
    filter_upwards [reg] with x hx
    obtain ⟨D,h,hD⟩ := hx
    obtain ⟨n,hn⟩ := separated_of_deriv h hD
    exact mem_iUnion.mpr ⟨(n,⌊(n+1:ℝ)*x⌋),rfl,hn⟩
  have dom : ν ≤ Measure.sum (fun i => (μ.restrict (G i)).map f) := by
    have le : μ ≤ Measure.sum (fun i => μ.restrict (G i)) :=
      (Measure.restrict_eq_self_of_ae_mem full).symm.le.trans Measure.restrict_iUnion_le
    simpa only [Measure.map_sum hf.measurable.aemeasurable] using Measure.map_mono le hf.measurable
  apply (raw_iff hf hE hp _).mpr
  intro t _ ht
  apply (ae_mono dom)
  apply Measure.ae_sum_iff.mpr
  intro i
  let τ := (μ.restrict (G i)).map f
  let A := (i.1:ℝ)+1
  have ha : 0 < A := by unfold A; positivity
  have bound (y : ℂ) (r : ℝ) (hr : 0 < r) : (τ (ball y r)).toReal ≤ 4*A*r := by
    unfold τ
    rw [Measure.map_apply hf.measurable measurableSet_ball,
      Measure.restrict_apply (hf.measurable measurableSet_ball)]
    by_cases h : (f ⁻¹' ball y r ∩ G i).Nonempty
    · obtain ⟨x,hx,he,H⟩ := h
      have sub : f ⁻¹' ball y r ∩ G i ⊆ ball x (A*(2*r)) := by
        rintro z ⟨hz,hz',_⟩
        have hx₀ := Int.floor_le (A*x)
        have hx₁ := Int.lt_floor_add_one (A*x)
        have hz₀ := Int.floor_le (A*z)
        have hz₁ := Int.lt_floor_add_one (A*z)
        change ⌊A*x⌋ = i.2 at he
        change ⌊A*z⌋ = i.2 at hz'
        rw [he] at hx₀ hx₁
        rw [hz'] at hz₀ hz₁
        have near : |z-x| < 1/A := by
          apply (lt_div_iff₀ ha).mpr
          rw [← abs_of_pos ha,← abs_mul]
          apply abs_lt.mpr
          constructor <;> linarith
        rw [mem_ball,Real.dist_eq]
        apply (H z near).trans_lt
        apply mul_lt_mul_of_pos_left _ ha
        change dist (f x) y < r at hx
        change dist (f z) y < r at hz
        linarith [dist_triangle_right (f z) (f x) y]
      have hμ : μ (f ⁻¹' ball y r ∩ G i) ≤ volume (ball x (A*(2*r))) :=
        (Measure.restrict_le_self _).trans (measure_mono sub)
      rw [Real.volume_ball] at hμ
      apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring
    · rw [not_nonempty_iff_eq_empty.mp h,measure_empty,ENNReal.toReal_zero]
      positivity
  filter_upwards [local_compare ν τ] with y hy
  obtain ⟨C,hC,H⟩ := hy
  filter_upwards [H,absorb ht (C*8*A),self_mem_nhdsWithin] with r hr h hpos
  apply hr.trans
  apply (mul_le_mul_of_nonneg_left (bound y (2*r) (mul_pos (by norm_num) hpos)) hC.le).trans
  apply le_trans _ h
  rw [Real.rpow_one]
  exact le_of_eq (by ring)

theorem no_zero_of_mass {f : ℝ → ℂ} (hf : Continuous f) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) (H : SmallBalls (observed f E) 1) :
    ∀ᵐ x ∂volume.restrict E, f x ≠ 0 := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ];exact hE.measure_lt_top⟩
  have raw := (raw_iff hf hE hp _).mp H
  have hz : (volume.restrict E).map f {0} = 0 := by
    by_contra bad
    have h := raw.le_dimH bad
    simp at h
  rw [Measure.map_apply hf.measurable (measurableSet_singleton _)] at hz
  rw [ae_iff]
  simp only [not_not]
  exact hz




/-- Only the absence of an atom at zero at exponent one is needed to
handle integral exponents. At nonintegral exponents there is no such input. -/
theorem descending_image {b a : ℝ} (hb : 1 < b) (ha : 1 < a) (θ : ℕ → ℝ)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (critical : ∀ n : ℕ, a = n → ∀ᵐ x ∂volume.restrict E, curve b 1 θ x ≠ 0) :
    SmallBalls (observed (curve b a θ) E) 1 := by
  have step (N : ℕ) (u : ℝ) (hu : 1 < u) (huN : u ≤ N)
      (crit : ∀ n : ℕ, u = n → ∀ᵐ x ∂volume.restrict E, curve b 1 θ x ≠ 0) :
      SmallBalls (observed (curve b u θ) E) 1 := by
    induction N generalizing u with
    | zero => norm_num at huN;linarith
    | succ N ih =>
      have hd := sub_pos.mpr hu
      have hf := continuous_curve hb hd θ
      have nonzero : ∀ᵐ x ∂volume.restrict E, curve b (u-1) θ x ≠ 0 := by
        rcases lt_trichotomy (u-1) 1 with h|h|h
        · have hz : LocallyLipschitz (0 : ℝ → ℂ) := LocallyLipschitz.const _
          have img := (projection_bounds hb hd h θ hz hE hp).2.1
          rw [add_zero] at img
          exact no_zero_of_mass hf hE hp img
        · rw [h]
          exact crit 2 (by push_cast;linarith)
        · apply no_zero_of_mass hf hE hp
          apply ih _ h (by push_cast at huN;linarith)
          intro n hn
          exact crit (n+1) (by push_cast;linarith)
      apply derivative_smallBalls (continuous_curve hb (zero_lt_one.trans hu) θ) hE hp
      filter_upwards [nonzero] with x hx
      exact ⟨_,curve_hasDerivAt hb hu θ x,mul_ne_zero factor_ne_zero hx⟩
  obtain ⟨N,hN⟩ := exists_nat_gt a
  exact step N a ha hN.le critical

theorem smooth_nonintegral {b a : ℝ} (hb : 1 < b) (ha : 1 < a)
    (hn : ∀ n : ℕ, a ≠ n) (θ : ℕ → ℝ) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1 := by
  have hz : LocallyLipschitz (0 : ℝ → ℂ) := LocallyLipschitz.const _
  have small := descending_image hb ha θ hE hp (fun n h => (hn n h).elim)
  have im := image_endpoint_of_mass hb ha.le θ hz hE hp (by simpa using small)
  simpa only [add_zero] using And.intro im (graph_endpoint_dimensions hb ha.le θ hz hE hp)

end ComplexWeierstrass

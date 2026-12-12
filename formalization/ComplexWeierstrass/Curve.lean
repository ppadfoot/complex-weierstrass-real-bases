import Weierstrass.Graph

/-! The complex series, coordinate identities, and uniform Hölder estimates. -/
noncomputable section
open Set Filter MeasureTheory Metric Weierstrass
open scoped Topology ENNReal NNReal
namespace ComplexWeierstrass

def quarter (θ : ℕ → ℝ) (n : ℕ) := θ n - 1/4

def curve (b a : ℝ) (θ : ℕ → ℝ) (x : ℝ) : ℂ :=
  ⟨series b (b ^ (-a)) θ x, series b (b ^ (-a)) (quarter θ) x⟩

def summand (b a : ℝ) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (((b ^ (-a)) ^ n : ℝ) : ℂ) * Complex.exp
    (((2 * Real.pi * (b ^ n * x + θ n) : ℝ) : ℂ) * Complex.I)

def spaceGraph (f : ℝ → ℂ) (E : Set ℝ) := (fun x => (x,f x)) '' E

theorem hasSum_curve {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (θ : ℕ → ℝ) (x : ℝ) :
    HasSum (fun n => summand b a θ n x) (curve b a θ x) := by
  have hl := Real.rpow_nonneg (zero_lt_one.trans hb).le (-a)
  have h1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr ha)
  apply (Complex.hasSum_iff _ _).mpr
  constructor
  · simpa only [curve,summand,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero, Complex.exp_ofReal_mul_I_re,
      series,term] using (summable_term hl h1 b θ x).hasSum
  · have eq (n : ℕ) : (summand b a θ n x).im = term b (b ^ (-a)) (quarter θ) n x := by
      simp only [summand,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,term,quarter]
      rw [show 2*Real.pi*(b^n*x+(θ n-1/4)) = 2*Real.pi*(b^n*x+θ n)-Real.pi/2 by ring,
        Real.cos_sub_pi_div_two]
    simp_rw [eq]
    exact (summable_term hl h1 b (quarter θ) x).hasSum

theorem curve_eq_tsum {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (θ : ℕ → ℝ) (x : ℝ) :
    curve b a θ x = ∑' n, summand b a θ n x := (hasSum_curve hb ha θ x).tsum_eq.symm

theorem continuous_curve {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (θ : ℕ → ℝ) :
    Continuous (curve b a θ) := by
  have hl := Real.rpow_nonneg (zero_lt_one.trans hb).le (-a)
  have h1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr ha)
  unfold curve
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp (continuous_series hl h1 b θ)).add
    ((Complex.continuous_ofReal.comp (continuous_series hl h1 b (quarter θ))).mul continuous_const)

theorem subcritical_params {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1) :
    b⁻¹ < b ^ (-a) ∧ b ^ (-a) < 1 ∧ alpha b (b ^ (-a)) = a := by
  refine ⟨?_, Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr ha), ?_⟩
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hb (neg_lt_neg ha1)
  · rw [alpha, Real.log_rpow (zero_lt_one.trans hb)]
    field_simp [(Real.log_pos hb).ne']
private theorem inv_rpow_alpha {b lam : ℝ} (hb : 1 < b) (hl : 0 < lam) :
    b⁻¹ ^ alpha b lam = lam := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [Real.rpow_def_of_pos (inv_pos.mpr hb0), Real.log_inv, alpha,
    show -Real.log b * (-Real.log lam / Real.log b) = Real.log lam by
      field_simp [(Real.log_pos hb).ne'], Real.exp_log hl]

/-- The Hölder estimate on displacements of size at most one. Its constant is
independent of the prescribed phases. -/
theorem dominated_holder_estimate {b lam t : ℝ} (ht : 0 ≤ t) (htl : t ≤ lam) (hb : 1 < b) (hl : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (phase : ℕ → ℝ) (x y : ℝ), |x - y| ≤ 1 →
      |series b t phase x - series b t phase y| ≤ C * |x - y| ^ alpha b lam := by
  have hb0 := zero_lt_one.trans hb
  have hl0 := (inv_pos.mpr hb0).trans hl
  have hq : 1 < b * lam := (inv_lt_iff_one_lt_mul₀' hb0).mp hl
  let K := 2 * Real.pi / (b * lam - 1) + 2 * (1 - lam)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K / lam, div_pos hK hl0, ?_⟩
  intro phase x y hu
  rcases eq_or_lt_of_le (abs_nonneg (x - y)) with he | hu0
  · have heq : x = y := sub_eq_zero.mp (abs_eq_zero.mp he.symm)
    subst y
    simp [(alpha_mem_Ioo hb hl h1).1.ne']
  obtain ⟨N, hnear, hcut⟩ := exists_nat_pow_near_of_lt_one hu0 hu (inv_pos.mpr hb0)
    ((inv_lt_one₀ hb0).mpr hb)
  have hfreq : |x - y| * (b * lam) ^ N ≤ lam ^ N := by
    refine (mul_le_mul_of_nonneg_right hcut (pow_nonneg (mul_nonneg hb0.le hl0.le) _)).trans_eq ?_
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hb0.ne', one_mul]
  have hsum : (∑ j ∈ Finset.range N, (b * lam) ^ j) ≤ (b * lam) ^ N / (b * lam - 1) := by
    rw [geom_sum_eq hq.ne' N]
    exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hq.le)
  have hlow : (2 * Real.pi * |x - y|) * (∑ j ∈ Finset.range N, (b * lam) ^ j) ≤
      (2 * Real.pi / (b * lam - 1)) * lam ^ N := by
    calc
      _ ≤ (2 * Real.pi * |x - y|) * ((b * lam) ^ N / (b * lam - 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * Real.pi / (b * lam - 1)) * (|x - y| * (b * lam) ^ N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfreq (by positivity)
  have hscale : lam ^ (N + 1) ≤ |x - y| ^ alpha b lam := by
    calc
      lam ^ (N + 1) = (b⁻¹ ^ (N + 1) : ℝ) ^ alpha b lam := by
        simpa only [inv_rpow_alpha hb hl0] using
          Real.rpow_pow_comm (inv_pos.mpr hb0).le (alpha b lam) (N + 1)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hnear.le (alpha_mem_Ioo hb hl h1).1.le
  have hscale' : lam ^ N ≤ |x - y| ^ alpha b lam / lam :=
    (le_div_iff₀ hl0).mpr (by simpa only [pow_succ] using hscale)
  calc
    _ ≤ _ := increment_bound_at_cutoff hb0.le ht (htl.trans_lt h1) phase x y N
    _ ≤ (2 * Real.pi * |x - y|) * (∑ j ∈ Finset.range N, (b * lam) ^ j) +
        2 * lam ^ N * (1 - lam)⁻¹ := by
      have hh := sub_pos.mpr h1
      have ht1 := sub_pos.mpr (htl.trans_lt h1)
      gcongr
    _ ≤ (2 * Real.pi / (b * lam - 1)) * lam ^ N + 2 * lam ^ N * (1 - lam)⁻¹ :=
      add_le_add hlow le_rfl
    _ = K * lam ^ N := by dsimp [K]; ring
    _ ≤ K * (|x - y| ^ alpha b lam / lam) := mul_le_mul_of_nonneg_left hscale' hK.le
    _ = _ := by ring


/-- For exponents below one take d = a. At or above one take any d < 1. -/
theorem curve_holder {b a d : ℝ} (hb : 1 < b) (hd : 0 < d) (hd1 : d < 1)
    (hda : d ≤ a) : ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℕ → ℝ) (x y : ℝ), |x-y| ≤ 1 →
      ‖curve b a θ x - curve b a θ y‖ ≤ C * |x-y| ^ d := by
  obtain ⟨hl, h1, he⟩ := subcritical_params hb hd hd1
  obtain ⟨C,hC,H⟩ := dominated_holder_estimate
    (Real.rpow_nonneg (zero_lt_one.trans hb).le (-a))
    (Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg hda)) hb hl h1
  rw [he] at H
  refine ⟨2*C,by positivity,?_⟩
  intro θ x y hxy
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im, curve]
  rw [mul_assoc, two_mul]
  exact add_le_add (H θ x y hxy) (H (quarter θ) x y hxy)

end ComplexWeierstrass

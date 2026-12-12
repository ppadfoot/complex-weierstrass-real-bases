import ComplexWeierstrass.Derivative

/-! A bounded second difference at the critical exponent. After demodulation,
the coefficient at frequency zero has modulus four, uniformly in the scale. -/
noncomputable section
namespace ComplexWeierstrass
open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

theorem firstWave_add (x y : ℝ) : firstWave (x+y) = firstWave x * firstWave y := by
  unfold firstWave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] theorem firstWave_norm (x : ℝ) : ‖firstWave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem firstWave_zero : firstWave 0 = 1 := by simp [firstWave]

theorem firstWave_half : firstWave (1/2) = -1 := by
  unfold firstWave
  rw [show 2*Real.pi*(1/2)=Real.pi by ring,Complex.exp_pi_mul_I]

def stepSize (b : ℝ) (n : ℕ) := (b^n)⁻¹/2

def diffCoeff (b : ℝ) (θ : ℕ → ℝ) (n j : ℕ) : ℂ :=
  ((b^n / b^j : ℝ) : ℂ) * firstWave (θ j) * (firstWave (b^j*stepSize b n)-1)^2

def testDiff (b : ℝ) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((b^n : ℝ) : ℂ) * firstWave (-(b^n*x)) *
    (curve b 1 θ (x+(stepSize b n+stepSize b n)) -
      2*curve b 1 θ (x+stepSize b n) + curve b 1 θ x)

theorem diff_expansion {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun j => diffCoeff b θ n j * firstWave ((b^j-b^n)*x)) (testDiff b θ n x) := by
  let h := stepSize b n
  have H := fun t => hasSum_curve hb zero_lt_one θ t
  have hs := (((H (x+(h+h))).sub ((H (x+h)).mul_left 2)).add (H x)).mul_left
    (((b^n : ℝ) : ℂ) * firstWave (-(b^n*x)))
  refine hs.congr_fun ?_
  intro j
  have w (z : ℝ) : summand b 1 θ j z = (((b^j)⁻¹ : ℝ) : ℂ)*firstWave (b^j*z+θ j) := by
    unfold summand firstWave
    rw [Real.rpow_neg_one, inv_pow]
  rw [sub_mul]
  simp only [w,diffCoeff, h,mul_add,sub_eq_add_neg,firstWave_add,
    Complex.ofReal_div,Complex.ofReal_inv]
  ring

theorem coeff_norm {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n j : ℕ) :
    ‖diffCoeff b θ n j‖ = b^n / b^j * ‖firstWave (b^j*stepSize b n)-1‖^2 := by
  have hb0 := zero_lt_one.trans hb
  rw [diffCoeff,norm_mul,norm_mul,norm_pow,firstWave_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem coeff_diagonal {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n : ℕ) :
    ‖diffCoeff b θ n n‖ = 4 := by
  have hb0 := zero_lt_one.trans hb
  rw [coeff_norm hb,stepSize,← mul_div_assoc,mul_inv_cancel₀ (by positivity),firstWave_half,
    div_self (by positivity),one_mul,show (-1:ℂ)-1= -(2:ℂ) by ring,norm_neg]
  norm_num

def diffBound (b : ℝ) := (4*Real.pi)^2/(b-1) + 4*(1-b⁻¹)⁻¹

theorem coeff_bound {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n : ℕ) :
    Summable (fun j => ‖diffCoeff b θ n j‖) ∧
      (∑' j, ‖diffCoeff b θ n j‖) ≤ diffBound b := by
  have hb0 := zero_lt_one.trans hb
  let K := (4*Real.pi)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have early (j : ℕ) : ‖diffCoeff b θ n j‖ ≤ K * b^j / b^n := by
    have H := firstWave_bound.dist_le_mul (b^j*stepSize b n) 0
    rw [dist_eq_norm,Real.dist_eq,sub_zero,firstWave_zero,stepSize,abs_of_pos (by positivity)] at H
    rw [coeff_norm hb]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H 2)
      (by positivity : 0 ≤ b^n/b^j)).trans
    change b^n/b^j * (4*Real.pi*(b^j*((b^n)⁻¹/2)))^2 ≤ (4*Real.pi)^2 * b^j / b^n
    field_simp
    nlinarith [Real.pi_pos]
  have late (j : ℕ) : ‖diffCoeff b θ n (j+n)‖ ≤ 4*(b⁻¹)^j := by
    rw [coeff_norm hb]
    have h : ‖firstWave (b^(j+n)*stepSize b n)-1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [firstWave_norm,norm_one];norm_num)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by positivity : 0 ≤ b^n/b^(j+n))).trans_eq
    rw [pow_add,inv_pow]
    field_simp
    ring
  have ht := (summable_geometric_of_lt_one (inv_pos.mpr hb0).le
    ((inv_lt_one₀ hb0).mpr hb)).mul_left 4
  have tail := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) late ht
  have sum : Summable (fun j => ‖diffCoeff b θ n j‖) :=
    (summable_nat_add_iff n).mp tail
  refine ⟨sum,?_⟩
  rw [← sum.sum_add_tsum_nat_add n]
  apply add_le_add
  · apply (Finset.sum_le_sum (fun j _ => early j)).trans
    rw [← Finset.sum_div,← Finset.mul_sum,geom_sum_eq hb.ne']
    change K * ((b^n-1)/(b-1)) / b^n ≤ K / (b-1)
    have := sub_pos.mpr hb
    field_simp
    nlinarith
  · apply (tail.tsum_le_tsum late ht).trans_eq
    rw [tsum_mul_left,tsum_geometric_of_lt_one (inv_pos.mpr hb0).le ((inv_lt_one₀ hb0).mpr hb)]

theorem bounded_diff {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ‖testDiff b θ n x‖ ≤ diffBound b := by
  obtain ⟨h,h'⟩ := coeff_bound hb θ n
  rw [← (diff_expansion hb θ n x).tsum_eq]
  apply (norm_tsum_le_tsum_norm (by simpa only [norm_mul,firstWave_norm,mul_one] using h)).trans
  simpa only [norm_mul,firstWave_norm,mul_one] using h'

end ComplexWeierstrass

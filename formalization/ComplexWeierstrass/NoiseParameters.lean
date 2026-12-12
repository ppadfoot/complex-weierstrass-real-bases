import ComplexWeierstrass.NoiseIteration

/-! The logarithmic loss from a two-scale comparison is absorbed by
any fixed positive exponent, with a fixed number of independent copies. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set Filter
open scoped ENNReal Topology

variable {q D c ρ r R : ℝ}

theorem parameters (hq : 0 < q) (hq' : q < 1) (D c : ℝ) (hρ : 0 < ρ) :
    ∃ L m n : ℕ, 0 < L ∧ 0 < n ∧ 2*D ≤ Real.pi * Real.sqrt n * (q^L)^2 ∧
      1 ≤ 2^m*q^L ∧ factor D c m * (q^L)^ρ ≤ 1 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/q) (by norm_num : (1:ℝ)<2)
  have he := (div_lt_iff₀ hq).mp hj
  let a := q^ρ
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hb : a < 1 := Real.rpow_lt_one hq.le hq' hρ
  let C := (6+6*(2*D^2))*(3+6*(2*D^2))
  let K := (j:ℝ)*(Real.exp 2 * constant c)
  have hlim : Tendsto (fun L : ℕ => factor D c (j*L) * (q^L)^ρ) atTop (𝓝 0) := by
    have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hb).add
      ((tendsto_self_mul_const_pow_of_lt_one ha.le hb).const_mul K)).const_mul C
    rw [mul_zero,add_zero,mul_zero] at H
    refine H.congr fun L => ?_
    unfold factor loss
    rw [← Real.rpow_natCast_mul hq.le,mul_comm (L:ℝ) ρ,Real.rpow_mul_natCast hq.le,Nat.cast_mul]
    unfold C K a
    ring
  obtain ⟨L,hL,hfac⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*D/(Real.pi*(q^L)^2))^2)
  have hn' : 0 < n := by exact_mod_cast (sq_nonneg _).trans_lt hn
  refine ⟨L,j*L,n,hL,hn',?_,?_,hfac.le⟩
  · have hh := Real.sqrt_le_sqrt hn.le
    rw [Real.sqrt_sq_eq_abs] at hh
    have hh' := (div_le_iff₀ (by positivity : 0 < Real.pi*(q^L)^2)).mp
      ((le_abs_self _).trans hh)
    linarith
  · simpa only [mul_pow,← pow_mul] using one_le_pow₀ (n:=L) he.le

theorem power_estimate {A : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hR : 0 < R) (hρ : 0 < ρ) (h : A*r^ρ ≤ 1) {k : ℕ}
    (hk : r^(k+1) < R⁻¹) (hk' : R⁻¹ ≤ r^k) :
    R^2 * (A*r^2)^k ≤ r⁻¹^2 * R^ρ := by
  have h₁ : R*r^k ≤ r⁻¹ := by
    rw [pow_succ,← one_div,lt_div_iff₀ hR] at hk
    rw [← one_div,le_div_iff₀ hr]
    linarith
  have h₂ : A^k ≤ R^ρ := by
    have hh := pow_le_one₀ (n:=k) (mul_nonneg hA (Real.rpow_nonneg hr.le ρ)) h
    rw [mul_pow,← Real.rpow_mul_natCast hr.le,mul_comm ρ,Real.rpow_natCast_mul hr.le] at hh
    have hl := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' hρ.le)
      (pow_nonneg hA k)).trans hh
    rw [Real.inv_rpow hR.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hl
    exact hl
  rw [mul_pow,pow_right_comm r,mul_comm (A^k),← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) h₂ (by positivity) (by positivity)

end ComplexWeierstrass.Noise

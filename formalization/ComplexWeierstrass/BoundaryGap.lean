import ComplexWeierstrass.BoundaryCondition

/-! Exponential gaps between the time, height and strip terms. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {K t ε A d L w : ℝ} {k : ℕ}

theorem parameters (hb : 1 < b) (pl : 0 < l) (hl : l < 1)
    (pt : 0 < t) (ht : t < 2) (ha : A < Real.log b) :
    ∃ (k : ℕ) (K ε w : ℝ), 0 < k ∧ K = -Real.log (l^k) ∧ 0 < ε ∧ ε < K-ε ∧
      0 < w ∧ K*t < (K*t+ε)*(1-2*(64*w)) ∧
      K*t+ε < (K-ε)*t-ε+(Real.log b-A) ∧
      K*t+ε < (K-ε)-Real.log b+(K-ε-ε) := by
  have pq := neg_pos.mpr (Real.log_neg pl hl)
  have pd := sub_pos.mpr ht
  have pb := Real.log_pos hb
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log b / ((-Real.log l)*(2-t)))
  have pk' := lt_trans (by positivity : 0 < Real.log b / ((-Real.log l)*(2-t))) hk
  have pk : 0 < k := by exact_mod_cast pk'
  let K := -Real.log (l^k)
  have he : K = k * (-Real.log l) := by unfold K;rw [Real.log_pow];ring
  have pK : 0 < K := he ▸ by positivity
  have gap : Real.log b < K*(2-t) := by
    rw [he,mul_assoc]
    exact (div_lt_iff₀ (by positivity)).mp hk
  have tol : 0 < min (K/3) (min ((Real.log b-A)/5) ((K*(2-t)-Real.log b)/5)) :=
    lt_min (by positivity) (lt_min (by linarith) (by linarith))
  obtain ⟨ε,pe,he'⟩ := exists_between tol
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  let w := ε/(256*(K*t+ε))
  refine ⟨k,K,ε,w,pk,rfl,pe,by linarith,by unfold w;positivity,?_,?_,?_⟩
  · have eq : w*(256*(K*t+ε)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  · nlinarith
  · linarith

theorem gap_at_infinity (hb : 1 < b) (pw : 0 < w) (pd : 0 < d) (L : ℝ)
    (gap : K*t+ε < (K-ε)*t-ε+(Real.log b-A))
    (gap' : K*t+ε < (K-ε)-Real.log b+(K-ε-ε)) :
    ∀ᶠ n in atTop,
      target ((K-ε)*t-ε) n * (cost L w * target (Real.log b-A) n) +
      (4*target (K-ε) n/(d*(b^n)⁻¹))*target (K-ε-ε) n < w^3*target (K*t+ε) n := by
  have low := ((Decay.goal (K*t+ε)).scale (pow_pos pw 3)).div_const (show (0:ℝ) < 2 by norm_num)
  have u := ((Decay.goal ((K-ε)*t-ε)).multiply
    ((Decay.goal (Real.log b-A)).scale (cost_pos L pw))).lt low gap
  have v := ((((Decay.goal (K-ε)).scale (by norm_num : (0:ℝ) < 4)).multiply
    (((Decay.geom (zero_lt_one.trans hb)).inv.scale pd).inv)).multiply (Decay.goal (K-ε-ε))).lt
    low (by linarith)
  filter_upwards [u,v] with n a b'
  rw [div_eq_mul_inv]
  linarith

theorem depth (pl : 0 < l) (hl : l < 1) (C : ℝ) :
    ∃ i : ℕ, C*l^i ≤ 1 ∧ 2 ≤ (l^i)⁻¹ := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one pl.le hl
  have h₁ := h.const_mul C
  rw [mul_zero] at h₁
  obtain ⟨i,hi,hi'⟩ := ((h₁.eventually (gt_mem_nhds zero_lt_one)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  exact ⟨i,le_of_lt hi,by rw [← one_div,le_div_iff₀ (pow_pos pl i)];linarith⟩

end ComplexWeierstrass.Boundary

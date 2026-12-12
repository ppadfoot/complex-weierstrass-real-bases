import ComplexWeierstrass.BoundaryScale

/-! Nonvanishing and bounded drift on a set of phases of arbitrarily high probability. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

variable {C p : ℝ} {n : ℕ} {u : ℂ} {V : PhaseTorus}

theorem size_box (pC : 1 ≤ C) (pn : 0 < n) (pc : 0 < ‖c‖) (hu : ‖u‖ ≤ 1)
    (en : (1/2:ℝ)*(past n).card ≤ ∑ j : past n, (weight c u j)^2)
    (good : V ∈ goodBox C (past n) (weight c u)) :
    Real.sqrt n / (2*C) ≤ ‖splitC (block (past n) (weight c u) V)‖ ∧
    ‖splitC (block (past n) (weight c u) V)‖ ≤ C*Real.sqrt n := by
  let z := block (past n) (weight c u) V
  let σ := sigma (past n) (weight c u)
  have hc := zero_lt_one.trans_le pC
  obtain ⟨le,ge⟩ := sigma_bounds pc hu en
  have ps : 0 < σ := (by positivity : 0 < Real.sqrt n).trans_le le
  change C⁻¹ < |2*z.re / σ| ∧ |2*z.re / σ| < C ∧ |2*z.im / σ| < C at good
  simp only [abs_div,abs_of_pos ps,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)] at good
  change Real.sqrt n / (2*C) ≤ max ‖z.re‖ ‖z.im‖ ∧ max ‖z.re‖ ‖z.im‖ ≤ C*Real.sqrt n
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · apply le_trans _ (le_max_left ..)
    apply (div_le_iff₀ (by positivity)).mpr
    have low := (lt_div_iff₀ ps).mp good.1
    rw [inv_mul_eq_div] at low
    have h := (div_lt_iff₀ hc).mp low
    linarith
  · have hh := mul_le_mul_of_nonneg_left ge hc.le
    have h₁ := (div_lt_iff₀ ps).mp good.2.1
    have h₂ := (div_lt_iff₀ ps).mp good.2.2
    exact max_le (by linarith) (by linarith)

def vector (V : PhaseTorus) (c u : ℂ) (n : ℕ) (p : ℝ) :=
  (‖c‖^n/(2*p)) • splitC (slope V c u n)

theorem vector_bounds (pC : 1 ≤ C) (pn : 0 < n) (pc : 0 < ‖c‖) (hu : ‖u‖ ≤ 1)
    (en : (1/2:ℝ)*(past n).card ≤ ∑ j : past n, (weight c u j)^2)
    (good : V ∈ goodBox C (past n) (weight c u)) (pp : 0 < p)
    (lo : ‖c‖*p ≤ ‖c‖^n*Real.sqrt n) (hi : ‖c‖^n*Real.sqrt n ≤ p) :
    τ^2*‖c‖/(4*C) ≤ ‖vector V c u n p‖ ∧ ‖vector V c u n p‖ ≤ τ^2*C/2 := by
  have pt := tau_pos
  have hc := zero_lt_one.trans_le pC
  have he (z : ℂ) : splitC (-((τ:ℂ)^2)*z) = (-(τ^2)) • splitC z := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_neg]
    apply Prod.ext
    · exact Complex.re_ofReal_mul _ _
    · exact Complex.im_ofReal_mul _ _
  obtain ⟨h₁,h₂⟩ := size_box pC pn pc hu en good
  rw [vector,slope_eq,he,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖c‖^n/(2*p)),
    norm_neg,Real.norm_of_nonneg (sq_nonneg _),← mul_assoc]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
    field_simp
    linarith
  · refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ‖c‖^n/(2*p)*τ^2)).trans ?_
    field_simp
    exact hi

end ComplexWeierstrass.Boundary

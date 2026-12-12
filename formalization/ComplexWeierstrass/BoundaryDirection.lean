import ComplexWeierstrass.BoundaryApprox
import ComplexWeierstrass.BoundarySize

/-! A single real direction with a nondegenerate planar drift at every sufficiently large block length. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

theorem past_size (n : ℕ) : (past n).card = n := by simp [past]

theorem weights (pc : 0 < ‖c‖) (j : ℤ) :
    (weight c 1 j)^2 + (weight c Complex.I j)^2 = 1 := by
  rw [weight,weight,Conjugate.shift,Conjugate.shift,mul_one,Complex.mul_I_re,div_pow,div_pow,
    neg_sq,← add_div,← norm_zpow,Complex.sq_norm,Complex.normSq_apply]
  rw [sq,sq]
  exact div_self (by rw [← Complex.normSq_apply,← Complex.sq_norm,norm_zpow];positivity)

theorem direction (pc : 0 < ‖c‖) (n : ℕ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧
    (1/2:ℝ)*(past n).card ≤ ∑ j : past n, (weight c u j)^2 := by
  have H := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun j (_ : j ∈ (Finset.univ : Finset (past n))) => weights pc j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    mul_one] at H
  rcases le_total ((1/2:ℝ)*(past n).card) (∑ j : past n, (weight c 1 j)^2) with h|h
  · exact ⟨1,by simp,h⟩
  · exact ⟨Complex.I,by simp,by linarith⟩

theorem slope_eq (V : PhaseTorus) (c u : ℂ) (n : ℕ) :
    slope V c u n = -((τ:ℂ)^2)*block (past n) (weight c u) V := by
  rw [slope,block,← Finset.sum_attach (past n)]
  simp only [drift,Finset.mul_sum,mul_assoc]
  rfl

theorem slope_smul (V : PhaseTorus) (c u : ℂ) (n : ℕ) (s : ℝ) :
    slope V c (s • u) n = (s:ℂ)*slope V c u n := by
  rw [slope,slope,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have eq : weight c (s • u) j = s*weight c u j := by
    rw [weight,weight,Conjugate.shift,Conjugate.shift,mul_smul_comm,Complex.smul_re,smul_eq_mul,
      mul_div_assoc]
  rw [drift,drift,eq,Complex.ofReal_mul s]
  ring

theorem sigma_bounds (pc : 0 < ‖c‖) {u : ℂ} (hu : ‖u‖ ≤ 1) {n : ℕ}
    (en : (1/2:ℝ)*(past n).card ≤ ∑ j : past n, (weight c u j)^2) :
    Real.sqrt n ≤ sigma (past n) (weight c u) ∧
    sigma (past n) (weight c u) ≤ 2*Real.sqrt n := by
  rw [past_size] at en
  have h : (∑ j : past n, (weight c u j)^2) ≤ (n:ℝ) := by
    refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) (fun j _ => ?_)) (by simp [past_size])
    have hh := abs_weight pc hu j
    nlinarith [sq_abs (weight c u j),abs_nonneg (weight c u j)]
  unfold sigma
  refine ⟨Real.sqrt_le_sqrt (by linarith),?_⟩
  apply (Real.sqrt_le_iff).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩

end ComplexWeierstrass.Boundary

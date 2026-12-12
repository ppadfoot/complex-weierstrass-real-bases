import ComplexWeierstrass.BoundaryDirection

/-! Choice of a critical block at a prescribed height scale. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

variable {r p : ℝ}

theorem close_scale (pr : 0 < r) (hr : r < 1) (N : ℕ) (pN : 0 < N)
    (pp : 0 < p) (h : p < r^N * Real.sqrt N) :
    ∃ n : ℕ, N ≤ n ∧ r*p ≤ r^n*Real.sqrt n ∧ r^n*Real.sqrt n ≤ p := by
  classical
  have H : ∃ n : ℕ, N ≤ n ∧ r^n * Real.sqrt n ≤ p := by
    obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and
      ((tendsto_self_mul_const_pow_of_lt_one pr.le hr).eventually (gt_mem_nhds pp))).exists
    have hh : 1 ≤ (n:ℝ) := by exact_mod_cast pN.trans_le hn
    have he : Real.sqrt n ≤ n := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    exact ⟨n,hn,(mul_le_mul_of_nonneg_left he (pow_pos pr n).le).trans (by rw [mul_comm];exact le_of_lt hs)⟩
  let n := Nat.find H
  have hn := Nat.find_spec H
  have pn : N < n := lt_of_le_of_ne hn.1 (by intro eq;exact h.not_ge (eq.symm ▸ hn.2))
  have ne := Nat.find_min H (show n-1 < n by omega)
  have hc : p < r^(n-1)*Real.sqrt ((n-1:ℕ):ℝ) :=
    lt_of_not_ge (fun e => ne ⟨by omega,e⟩)
  have le : Real.sqrt ((n-1:ℕ):ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  refine ⟨n,pn.le,?_,hn.2⟩
  refine (mul_le_mul_of_nonneg_left (hc.le.trans (mul_le_mul_of_nonneg_left le
    (by positivity))) pr.le).trans_eq ?_
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem scale_selection (pr : 0 < r) (hr : r < 1) (pl : 0 < l) (hl : l < 1)
    (N : ℕ) {C ε : ℝ} (_pC : 0 < C) (pe : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ r*l^m ≤ r^n*Real.sqrt n ∧
      r^n*Real.sqrt n ≤ l^m ∧ r^n*C ≤ l^m*ε := by
  have large := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨J,hJ,hJ',hJ''⟩ := ((eventually_ge_atTop N).and
    ((eventually_gt_atTop 0).and (large.eventually (eventually_ge_atTop (C/ε))))).exists
  have p : 0 < r^J*Real.sqrt J := by positivity
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one pl.le hl).eventually
    (gt_mem_nhds p)] with m h
  obtain ⟨n,hn,lo,up⟩ := close_scale pr hr J hJ' (pow_pos pl m) h
  have le : C ≤ Real.sqrt n * ε := (div_le_iff₀ pe).mp
    (hJ''.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn)))
  refine ⟨n,hJ.trans hn,hJ'.trans_le hn,lo,up,?_⟩
  exact (mul_le_mul_of_nonneg_left le (pow_pos pr n).le).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right up pe.le)

end ComplexWeierstrass.Boundary

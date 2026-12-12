import ComplexWeierstrass.BoundaryStep

/-! The inner ratio test is available arbitrarily far beyond each sufficiently large outer scale. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]
  {K t ε w C : ℝ} {k i : ℕ}

theorem inner_scales (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ v : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+v.val) P P)
    (ht : t = exponent P b l) (pt : 0 < t) (pe : 0 < ε) (pw : 0 < w)
    (pk : 0 < k) (pK : 0 < K) (eq : K = -Real.log (l^k)) (hc : C*l^i ≤ 1)
    (gap : K*t < (K*t+ε)*(1-2*(64*w))) :
    ∀ᶠ N in atTop, ∃ᶠ m : ℕ in atTop, 32*w ≤ (P.prod Fibres.length).real
      (Fine b l m (target (K-ε) N) (target (K*t+ε) N) C) := by
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have size := ((Decay.geom (pow_pos pl k)).change eq.symm).lt
    (((Decay.goal (K-ε)).div_const (show (0:ℝ) < 8 by norm_num)).scale (pow_pos pl i))
    (sub_lt_self K pe)
  filter_upwards [size,eventually_gt_atTop 0] with N hN hn
  have pn : (0:ℝ) < N := by exact_mod_cast hn
  rw [← pow_mul] at hN
  have g : t*(-Real.log (l^(k*N))) < N*(K*t+ε)*(1-2*(64*w)) := by
    rw [pow_mul,Real.log_pow,← mul_neg,← eq]
    linarith [mul_lt_mul_of_pos_left gap pn]
  have F := frequent_ratios hb hl hl' erg inv ht (by positivity : 0 < 64*w)
    (by positivity : 0 < N*(K*t+ε)) (Nat.mul_pos pk hn) hc hN.le g
  rw [show 64*w/2 = 32*w by ring,← mul_neg,Real.exp_nat_mul] at F
  exact F

omit [IsProbabilityMeasure P] in
theorem time_depth {N : ℕ} {A : ℝ} (pl : 0 < l) (i : ℕ)
    (q : ∀ᶠ j in atTop, 1-w ≤ (P.prod Fibres.length).real (controlled b l A N j)) :
    ∀ᶠ m in atTop, ∃ j, N ≤ j ∧ l^j = (l^i)⁻¹*l^m ∧
      1-w ≤ (P.prod Fibres.length).real (controlled b l A N j) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp q
  filter_upwards [eventually_ge_atTop (i+max j N)] with m hm
  refine ⟨m-i,by omega,?_,hj _ (by omega)⟩
  apply mul_left_cancel₀ (pow_pos pl i).ne'
  rw [mul_inv_cancel_left₀ (pow_pos pl i).ne',← pow_add,Nat.add_sub_of_le (by omega)]

end ComplexWeierstrass.Boundary

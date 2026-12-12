import ComplexWeierstrass.ResponseError

/-! A uniform power saving for the transverse Taylor remainder. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

theorem power_choice (hb : 1 < b) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ b⁻¹ < l*‖c‖*‖c‖^θ ∧ l*‖c‖*‖c‖^θ < 1 := by
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have pc := (right_ne_zero_of_mul hp.ne')
  have con := (continuous_const (y:=l*‖c‖)).mul (Real.continuous_const_rpow pc)
  have ht : Tendsto (fun θ : ℝ => l*‖c‖*‖c‖^θ) (𝓝[>] 0) (𝓝 (l*‖c‖)) := by
    simpa only [Pi.mul_def,Real.rpow_zero,mul_one] using con.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have HH : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < 1 ∧ b⁻¹ < l*‖c‖*‖c‖^θ ∧ l*‖c‖*‖c‖^θ < 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
      ht.eventually (Ioo_mem_nhds hs hs')] with θ p h q
    exact ⟨p,h,q⟩
  exact HH.exists

theorem major_mul (b x y : ℝ) (j : ℤ) :
    major b (x*y) j = major b x j * y^j := by
  unfold major
  split <;> simp only [mul_zpow] <;> ring

theorem min_power {x θ : ℝ} (px : 0 < x) (pt : 0 < θ) (ht : θ < 1) :
    min 1 x ≤ x^θ := by
  rcases le_total x 1 with h|h
  · exact (min_le_right _ _).trans ((Real.rpow_one x).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge px h ht.le))
  · exact (min_le_left _ _).trans (Real.one_le_rpow h pt.le)

theorem power_error (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ s : ℝ, 0 < s →
      ∀ (V : PhaseTorus) (x : ℝ), x ∈ Icc (0:ℝ) 1 →
      ∀ p : Slicing.Param, ‖p‖ ≤ 2 →
      dist (planar b l (V+complexPhaseOrbit c (s • join p)) x)
        (planar b l V x + s • move (columns b l V c x) p) ≤ s*(C*s^θ) := by
  obtain ⟨θ,pt,ht,pa,ha⟩ := power_choice hb hs hs'
  have pb := zero_lt_one.trans hb
  have pc : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg _)
    (right_ne_zero_of_mul ((inv_pos.mpr pb).trans hs).ne').symm
  have pm := (inv_pos.mpr pb).trans hs
  have pp := tau_pos
  let a := l*‖c‖*‖c‖^θ
  let K := 8*τ*(τ*4)^θ
  have pk : 0 < K := by unfold K;positivity
  have sm := major_sum hb pa ha
  have total : 0 < ∑' j, major b a j :=
    sm.tsum_pos (fun j => (major_pos pb ((inv_pos.mpr pb).trans pa) j).le) 0
      (major_pos pb ((inv_pos.mpr pb).trans pa) 0)
  refine ⟨θ,K*(∑' j, major b a j),pt,mul_pos pk total,fun s ps =>
    error_at hb hl hl' hs hs' ps ?_⟩
  have hp := Summable.of_norm_bounded ((major_sum hb hs hs').mul_left (8*τ))
    (penalty_bound hb hs ps)
  rw [← tsum_mul_left,← tsum_mul_right]
  refine hp.tsum_le_tsum (fun j => ?_) ((sm.mul_left K).mul_right _)
  have mj := major_pos pb pm j
  unfold penalty
  refine le_trans (mul_le_mul_of_nonneg_left (min_power (by positivity) pt ht)
    (by positivity : 0 ≤ 8*τ*major b (l*‖c‖) j)) ?_
  unfold K a
  rw [major_mul b (l*‖c‖),Real.rpow_zpow_comm pc.le,
    show τ*(s*(‖c‖^j*4)) = τ*4*s*‖c‖^j by ring,
    Real.mul_rpow (by positivity) (zpow_pos pc j).le,
    Real.mul_rpow (by positivity) ps.le]
  exact le_of_eq (by ring)

end ComplexWeierstrass.Response

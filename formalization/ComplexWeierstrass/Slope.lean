import ComplexWeierstrass.Visits
import ComplexWeierstrass.Curve

/-! A scalar mean-value estimate for the imaginary coordinate. -/
noncomputable section
namespace ComplexWeierstrass.Critical
open Weierstrass MeasureTheory Set Metric

private abbrev tau := 2*Real.pi
private theorem tau_pos : 0 < tau := by unfold tau; positivity

private theorem sine_error (z u : ℝ) :
    |Real.sin (z+u) - Real.sin z - u*Real.cos z| ≤ |u|^2 := by
  let f (s : ℝ) := Real.sin (z+u*s)
  let f' (s : ℝ) := Real.cos (z+u*s)*u
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    simpa [f,f'] using (((hasDerivAt_id s).const_mul u).const_add z).sin
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
  simp only [f,f', mul_one, mul_zero,add_zero,sub_zero,div_one] at eq
  have h := Real.abs_cos_sub_cos_le (z+u*s) z
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hs.1] at h
  rw [← eq, mul_comm _ u, ← mul_sub, abs_mul,sq]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_right (abs_nonneg _) hs.2.le))
    (abs_nonneg _)

private theorem term_error {b : ℝ} (hb : 0 < b) (θ : ℕ → ℝ) (x y : ℝ) (j : ℕ) :
    |(y-x)*(-tau^2 * Real.cos (tau*(b^j*x+θ j))) +
      tau*(term b b⁻¹ (quarter θ) j y - term b b⁻¹ (quarter θ) j x)| ≤
        tau^3*|y-x|^2 * b^j := by
  have eq (w : ℝ) : term b b⁻¹ (quarter θ) j w =
      b⁻¹^j*Real.sin (tau*(b^j*w+θ j)) := by
    unfold term quarter tau
    rw [show 2*Real.pi*(b^j*w+(θ j-1/4)) = 2*Real.pi*(b^j*w+θ j)-Real.pi/2 by ring,
      Real.cos_sub_pi_div_two]
  let z := tau*(b^j*x+θ j)
  let u := tau*b^j*(y-x)
  have he : tau*(b^j*y+θ j) = z+u := by unfold z u; ring
  have ht := tau_pos
  rw [eq,eq,he]
  calc
    _ = |tau*b⁻¹^j*(Real.sin (z+u)-Real.sin z-u*Real.cos z)| := by
      congr 1
      unfold u z
      rw [inv_pow]
      field_simp
      ring
    _ ≤ tau*b⁻¹^j*|u|^2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < tau*b⁻¹^j)]
      exact mul_le_mul_of_nonneg_left (sine_error z u) (by positivity)
    _ = _ := by
      unfold u
      rw [abs_mul,abs_of_pos (by positivity : 0 < tau*b^j),inv_pow]
      field_simp

private def errorConst (b : ℝ) := tau^3/(b-1) + tau*2*(1-b⁻¹)⁻¹

private theorem slope_error {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (x y : ℝ)
    (N : ℕ) (h : |y-x| ≤ b⁻¹^N) :
    |(y-x)*partialSlope b θ x N + tau*(curve b 1 θ y - curve b 1 θ x).im| ≤
      errorConst b * b⁻¹^N := by
  have hb0 := zero_lt_one.trans hb
  have hl := inv_pos.mpr hb0
  have hl1 := (inv_lt_one₀ hb0).mpr hb
  have ht := tau_pos
  let f (j : ℕ) := term b b⁻¹ (quarter θ) j y - term b b⁻¹ (quarter θ) j x
  have sx := summable_term hl.le hl1 b (quarter θ) x
  have sy := summable_term hl.le hl1 b (quarter θ) y
  have sf : Summable f := sy.sub sx
  have low : |(y-x)*partialSlope b θ x N + tau*(∑ j ∈ Finset.range N, f j)| ≤
      tau^3/(b-1) * b⁻¹^N := by
    unfold partialSlope
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => term_error hb0 θ x y j)).trans ?_)
    rw [← Finset.mul_sum,geom_sum_eq hb.ne']
    have h1 := sub_pos.mpr hb
    calc
      _ ≤ tau^3*(b⁻¹^N)^2 * (b^N/(b-1)) := by
        have hnn := sub_nonneg.mpr (one_le_pow₀ hb.le (n := N))
        gcongr
        linarith
      _ = _ := by rw [inv_pow]; field_simp
  have high : |∑' j : ℕ, f (j+N)| ≤ 2*b⁻¹^N*(1-b⁻¹)⁻¹ := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hl.le hl1).mul_left (2*b⁻¹^N))
    intro j
    refine (norm_sub_le _ _).trans ((add_le_add (norm_term_le hl.le b (quarter θ) _ y)
      (norm_term_le hl.le b (quarter θ) _ x)).trans_eq ?_)
    rw [pow_add]; ring
  have eq : (curve b 1 θ y - curve b 1 θ x).im = ∑' j, f j := by
    simp only [Complex.sub_im,curve,Real.rpow_neg_one,series]
    exact (sy.tsum_sub sx).symm
  rw [eq,← sf.sum_add_tsum_nat_add N, mul_add,← add_assoc]
  refine (abs_add_le _ _).trans ((add_le_add low ?_).trans_eq
    (show tau^3/(b-1)*b⁻¹^N + tau*(2*b⁻¹^N*(1-b⁻¹)⁻¹) = _ by unfold errorConst; ring))
  rw [abs_mul,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left high ht.le


/-- At a good slope, all nearby preimages of a small ball lie inside
an interval of half the next scale on either side of the reference point. -/
theorem contracts {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ)
    {g : ℝ → ℂ} (hg : LocallyLipschitz g) (v : ℝ) :
    ∃ D : ℝ, ∀ i : ℕ, ∀ x ∈ Ioc v (v+1), D < |partialSlope b θ x i| →
      ∀ y ∈ Ioc v (v+1), |x-y| ≤ b⁻¹^i →
        dist ((curve b 1 θ + g) y) ((curve b 1 θ + g) x) ≤ 2*b⁻¹^i →
        |x-y| ≤ b⁻¹^(i+1)/2 := by
  obtain ⟨K,hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact (Icc v (v+1)) from isCompact_Icc)
  let C := errorConst b + tau*(2+K)
  have ht := tau_pos
  have hb0 := zero_lt_one.trans hb
  have hc : 0 < C := by
    have := sub_pos.mpr hb
    have := sub_pos.mpr ((inv_lt_one₀ hb0).mpr hb)
    unfold C errorConst
    positivity
  refine ⟨2*b*C,?_⟩
  intro i x hx hs y hy hxy hd
  rw [abs_sub_comm] at hxy ⊢
  have dip := hK.dist_le_mul y (Ioc_subset_Icc_self hy) x (Ioc_subset_Icc_self hx)
  rw [Real.dist_eq] at dip
  have H := dist_triangle (curve b 1 θ y + g y) (curve b 1 θ x + g x) (curve b 1 θ x + g y)
  rw [dist_add_right,dist_add_left,dist_comm (g x)] at H
  have near : |(curve b 1 θ y - curve b 1 θ x).im| ≤ (2+K)*b⁻¹^i := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [← dist_eq_norm,add_mul]
    exact H.trans (add_le_add hd (dip.trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)))
  have he := slope_error hb θ x y i hxy
  have est : |y-x| * (2*b*C) ≤ C*b⁻¹^i := by
    refine (mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)).trans ?_
    rw [← abs_mul]
    have h' := abs_sub ((y-x)*partialSlope b θ x i +
      tau*(curve b 1 θ y - curve b 1 θ x).im) (tau*(curve b 1 θ y - curve b 1 θ x).im)
    rw [add_sub_cancel_right, abs_mul tau,abs_of_pos ht] at h'
    exact h'.trans ((add_le_add he (mul_le_mul_of_nonneg_left near ht.le)).trans_eq
      (by unfold C;ring))
  apply (mul_le_mul_iff_left₀ (show 0 < 2*b*C by positivity)).mp
  exact est.trans_eq (by rw [pow_succ];field_simp)

end ComplexWeierstrass.Critical

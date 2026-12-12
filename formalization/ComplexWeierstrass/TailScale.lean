import ComplexWeierstrass.TailLimit
import Takagi.DiagonalAverages

/-! The weighted return mass telescopes under the shift. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer Takagi
open scoped ENNReal Topology

variable {b l r : ℝ}

theorem zero_increment (b l : ℝ) (V : PhaseTorus) : circleIncrement b l V 0 = 0 := by
  simp [circleIncrement,bilateralIncrement,incrementTerm]

theorem uniform_hit (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V, ball (0:ℝ) δ ⊆ hit b l V r := by
  obtain ⟨C,hC,H⟩ := uniform_scale_bound hb hl hl'
  have hb' := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb').trans hl
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hl₀.le hl').const_mul C).eventually
    (gt_mem_nhds (by simpa using hr : C*0 < r))).exists
  refine ⟨(b^n)⁻¹,by positivity,fun V u hu => ?_⟩
  have h (U : PhaseTorus) : |circleIncrement b l U u| ≤ r := by
    have hh := H U n 0 u (by rw [mem_ball,Real.dist_eq] at hu;exact hu.le)
    rw [zero_increment,sub_zero] at hh
    exact hh.trans hn.le
  rw [hit,mem_preimage,mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,
    Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero]
  exact max_le (h V) (h (offset V))

theorem hit_pos (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hr : 0 < r) (V : PhaseTorus) :
    0 < volume (hit b l V r) := by
  obtain ⟨δ,hd,h⟩ := uniform_hit hb hl hl' hr
  exact lt_of_lt_of_le (measure_ball_pos _ _ hd) (measure_mono (h V))

theorem planar_zoom (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (u : ℝ) :
    planar b l V u = l • planar b l (phaseShift V) (b*u) := by
  have h (U : PhaseTorus) :
      circleIncrement b l U u = l * circleIncrement b l (phaseShift U) (b*u) := by
    have he := zoom_scale hb hl hl' U 1 0 u
    have eq : zoom b U 1 0 = phaseShift U := by
      funext i
      simp [zoom,phaseShift,add_comm]
    simpa only [zero_increment,sub_zero,eq,pow_one,neg_zero,zero_add] using he
  exact Prod.ext (h _) (h _)

def mass (b l : ℝ) (V : PhaseTorus) (r : ℝ) := (time 1 0).real (hit b l V r)

theorem mass_positive (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hr : 0 < r)
    (V : PhaseTorus) : 0 < mass b l V r :=
  mass_pos le_rfl _ (hit_pos hb hl hl' hr V)

theorem zoom_mass (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (r : ℝ) :
    mass b l (phaseShift V) r = b * (time b 0).real (hit b l V (l*r)) := by
  have hb' := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb').trans hl
  let f := (hit b l (phaseShift V) r).indicator (weight 1 0)
  have he (u : ℝ) : f (b • u) = (hit b l V (l*r)).indicator (weight b 0) u := by
    have eq : u ∈ hit b l V (l*r) ↔ b*u ∈ hit b l (phaseShift V) r := by
      simp only [hit,mem_preimage,mem_closedBall,dist_zero_right]
      rw [planar_zoom hb hl hl',norm_smul,Real.norm_of_nonneg hl₀.le,mul_le_mul_iff_right₀ hl₀]
    unfold f
    rw [smul_eq_mul]
    by_cases h : u ∈ hit b l V (l*r)
    · rw [indicator_of_mem (eq.mp h),indicator_of_mem h];simp [weight]
    rw [indicator_of_notMem (mt eq.mpr h),indicator_of_notMem h]
  have hi := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ) f b (hR:=hb'.le)
  simp_rw [he] at hi
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at hi
  rw [mass,time_apply _ _ (hit_meas ..),time_apply _ _ (hit_meas ..),hi,
    mul_inv_cancel_left₀ hb'.ne']

theorem bound_log_mass (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hr : 0 < r) :
    ∃ C : ℝ, ∀ V, |Real.log (mass b l V r)| ≤ C := by
  obtain ⟨δ,hδ,sub⟩ := uniform_hit hb hl hl' hr
  let _ := time_finite le_rfl 0
  let μ := time 1 0
  have hp : 0 < μ.real (ball 0 δ) :=
    mass_pos le_rfl _ (measure_ball_pos _ _ hδ)
  refine ⟨max (-Real.log (μ.real (ball 0 δ))) (Real.log (μ.real univ)),fun V => ?_⟩
  have lo : μ.real (ball 0 δ) ≤ mass b l V r := measureReal_mono (sub V)
  have hi : mass b l V r ≤ μ.real univ := measureReal_mono (subset_univ _)
  rw [abs_le]
  exact ⟨(neg_le.mpr ((neg_le_neg (Real.log_le_log hp lo)).trans (le_max_left _ _))),
    (Real.log_le_log (hp.trans_le lo) hi).trans (le_max_right _ _)⟩

theorem telescope (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) :
    (∑ j ∈ Finset.range n, step b l (fun k => l^k) (n-j) (phaseShift^[j] V)) =
      Real.log (mass b l (phaseShift^[n] V) 1) - Real.log (mass b l V (l^n)) := by
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  let f (j : ℕ) := Real.log (mass b l (phaseShift^[j] V) (l^(n-j)))
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      step b l (fun k => l^k) (n-j) (phaseShift^[j] V) = f (j+1) - f j := by
    have h := Finset.mem_range.mp hj
    have e : l^(n-j) = l*l^(n-(j+1)) := by
      conv_lhs => rw [show n-j=n-(j+1)+1 by omega,pow_succ']
    unfold f
    rw [Function.iterate_succ_apply',zoom_mass hb hl hl',← e,
      Real.log_mul (zero_lt_one.trans hb).ne'
        (mass_pos hb.le 0 (hit_pos hb hl hl' (pow_pos hl₀ _) _)).ne']
    rfl
  rw [Finset.sum_congr rfl he,Finset.sum_range_sub]
  simp [f]

end ComplexWeierstrass.Return

import ComplexWeierstrass.ResponseIdentity

/-! Uniform linearization for the rough transverse derivative. The error is little-oh of the parameter size. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

variable {s : ℝ} {w : ℂ}

def major (b a : ℝ) (j : ℤ) := if 0 ≤ j then 2*a^j else τ*(b*a)^j

theorem major_sum {a : ℝ} (hb : 1 < b) (ha : b⁻¹ < a) (ha' : a < 1) :
    Summable (major b a) := by
  have hp := zero_lt_one.trans hb
  have pa := (inv_pos.mpr hp).trans ha
  have h := (inv_lt_iff_one_lt_mul₀' hp).mp ha
  apply Summable.of_nat_of_neg_add_one
  · simpa [major] using (summable_geometric_of_lt_one pa.le ha').mul_left 2
  · have hh := (summable_geometric_of_lt_one (inv_pos.mpr (mul_pos hp pa)).le
        (inv_lt_one_of_one_lt₀ h)).mul_left (τ*(b*a)⁻¹)
    convert! hh using 1
    funext n
    dsimp only [major]
    rw [if_neg (by omega),show -(↑n+1 : ℤ) = -((n+1:ℕ):ℤ) by omega,
      zpow_neg,zpow_natCast,← inv_pow,pow_succ]
    ring

theorem major_pos (hb : 0 < b) (hl : 0 < l) (j : ℤ) : 0 < major b l j := by
  have h := tau_pos
  unfold major;split <;> positivity

theorem major_term (hb : 0 < b) (hl : 0 < l) (V : PhaseTorus) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (j : ℤ) : ‖term b l V x j‖ ≤ major b l j := by
  rw [term,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zpow_pos hl _).le,
    wave_unit,one_mul,major]
  split
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans_eq
      (by rw [wave_unit,norm_one];norm_num)) (zpow_pos hl _).le
  · refine (mul_le_mul_of_nonneg_left (wave_bound _) (zpow_pos hl j).le).trans ?_
    rw [abs_mul,abs_of_pos (zpow_pos hb j),abs_of_nonneg hx.1,mul_zpow]
    have h := mul_le_of_le_one_right (zpow_pos hb j).le hx.2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h tau_pos.le)
      (zpow_pos hl j).le).trans_eq (by ring)

theorem rest_abs (x : ℝ) :
    ‖rest x‖ ≤ 2*(τ*|x|)*min 1 (τ*|x|) := by
  let z := ((τ*x:ℝ):ℂ)*Complex.I
  have hz : ‖z‖ = τ*|x| := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos tau_pos]
  by_cases h : τ*|x| ≤ 1
  · rw [min_eq_right h,rest,wave_coe]
    have H := Complex.norm_exp_sub_one_sub_id_le (hz.trans_le h)
    rw [hz] at H
    exact H.trans (by nlinarith)
  · rw [min_eq_left (le_of_not_ge h),mul_one]
    exact ((norm_sub_le (wave ↑x-1) z).trans (add_le_add (wave_bound x) hz.le)).trans_eq (by ring)

def penalty (b l : ℝ) (c : ℂ) (s : ℝ) (j : ℤ) :=
  (8*τ * major b (l*‖c‖) j) * min 1 (τ*(s*(‖c‖^j*4)))

theorem penalty_bound (hb : 1 < b) (hs : b⁻¹ < l*‖c‖) (ps : 0 < s) (j : ℤ) :
    ‖penalty b l c s j‖ ≤ 8*τ * major b (l*‖c‖) j := by
  have pb := zero_lt_one.trans hb
  have pm := major_pos pb ((inv_pos.mpr pb).trans hs) j
  have h := tau_pos
  have hn := zpow_nonneg (norm_nonneg c) j
  unfold penalty
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem penalty_limit (hb : 1 < b) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    Tendsto (fun s => ∑' j, penalty b l c s j) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s => ∑' j, penalty b l c s j) (𝓝[>] 0)
      (𝓝 (∑' _ : ℤ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f:=penalty b l c)
      ((major_sum hb hs hs').mul_left (8*τ)) (fun j => ?_)
      (by filter_upwards [self_mem_nhdsWithin] with s ps;exact penalty_bound hb hs ps)
    have h : Continuous (fun s => penalty b l c s j) := by unfold penalty;fun_prop
    simpa [penalty] using h.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  simpa using h

theorem error_identity (b l : ℝ) (V : PhaseTorus) (x : ℝ) (c w : ℂ) (s : ℝ) (j : ℤ) :
    term b l (V+complexPhaseOrbit c (s • w)) x j - term b l V x j -
      (s:ℂ)*colTerm b l V x c w j =
      term b l V x j * rest (s*Conjugate.shift c w j) := by
  have eq : complexPhaseOrbit c (s • w) j = ↑(s*Conjugate.shift c w j) := by
    change (↑(c^j*(s • w)).re : Angle) = _
    rw [mul_smul_comm,Complex.smul_re,smul_eq_mul];rfl
  rw [term,term,colTerm,term,Pi.add_apply,eq,wave_add,rest]
  push_cast
  ring

theorem term_rescale (hl : 0 < l) (V : PhaseTorus) (x : ℝ) (c : ℂ) (j : ℤ) :
    ‖term b (l*‖c‖) V x j‖ = ‖c‖^j * ‖term b l V x j‖ := by
  rw [term,term,norm_mul,norm_mul (((l^j:ℝ):ℂ)),Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (zpow_nonneg (mul_nonneg hl.le (norm_nonneg c)) j),
    Real.norm_of_nonneg (zpow_pos hl j).le,mul_zpow]
  ring

theorem error_bound (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖)
    (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hw : ‖w‖ ≤ 4)
    (ps : 0 < s) (j : ℤ) :
    ‖term b l (V+complexPhaseOrbit c (s • w)) x j - term b l V x j -
      (s:ℂ)*colTerm b l V x c w j‖ ≤ s * penalty b l c s j := by
  have pb := zero_lt_one.trans hb
  have ht := tau_pos
  have hz := zpow_nonneg (norm_nonneg c) j
  have h : τ * |s * Conjugate.shift c w j| ≤ τ*(s*(‖c‖^j*4)) := by
    rw [abs_mul,abs_of_pos ps]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((shift_bound c w j).trans (mul_le_mul_of_nonneg_left hw hz)) ps.le) ht.le
  rw [error_identity,norm_mul]
  have h₁ := (rest_abs _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two)
    (min_le_min le_rfl h) (by positivity) (by positivity))
  have h₂ := major_term pb ((inv_pos.mpr pb).trans hs) V hx j
  rw [term_rescale hl] at h₂
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_
  unfold penalty
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8*τ)) (by positivity)) ps.le)
  exact le_of_eq (by ring)

theorem error_at (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) (ps : 0 < s) {ε : ℝ}
    (sm : (∑' j, penalty b l c s j) ≤ ε) :
    ∀ (V : PhaseTorus) (x : ℝ), x ∈ Icc (0:ℝ) 1 →
      ∀ p : Slicing.Param, ‖p‖ ≤ 2 →
      dist (planar b l (V+complexPhaseOrbit c (s • join p)) x)
        (planar b l V x + s • move (columns b l V c x) p) ≤ s*ε := by
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  intro V x hx p hp
  have hp' : ‖join p‖ ≤ 4 := (join_bound p).trans (by linarith)
  have ss := ((height_sum hb hl hl' (V+complexPhaseOrbit c (s • join p)) x).sub
    (height_sum hb hl hl' V x)).sub ((col_sum hb pl hs hs' V x (join p)).mul_left (s:ℂ))
  have hm := (Summable.of_norm_bounded ((major_sum hb hs hs').mul_left (8*τ))
    (penalty_bound hb hs ps)).mul_left s
  have bound := (norm_tsum_le_tsum_norm ss.summable.norm).trans
    (ss.summable.norm.tsum_le_tsum (error_bound hb pl hs V hx hp' ps) hm)
  rw [ss.tsum_eq,tsum_mul_left,move_eq hb pl hs hs'] at bound
  have H := (split_bound _).trans (bound.trans (mul_le_mul_of_nonneg_left
    sm ps.le))
  rw [dist_eq_norm,← sub_sub]
  have eq (z y u : Plane) : splitC (join z - join y - (s:ℂ)*join u) = z-y-s • u := by
    simp [splitC,join,Prod.ext_iff]
  rwa [eq] at H

theorem uniform_error (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (V : PhaseTorus) (x : ℝ), x ∈ Icc (0:ℝ) 1 →
      ∀ p : Slicing.Param, ‖p‖ ≤ 2 →
      dist (planar b l (V+complexPhaseOrbit c (s • join p)) x)
        (planar b l V x + s • move (columns b l V c x) p) ≤ s*ε := by
  filter_upwards [self_mem_nhdsWithin,(penalty_limit hb hs hs').eventually
    (gt_mem_nhds he)] with s (ps : 0 < s) sm
  exact error_at hb hl hl' hs hs' ps (le_of_lt sm)

end ComplexWeierstrass.Response

import ComplexWeierstrass.ConjugateBranch

/-! A transverse Taylor estimate with exponential error on the physical time scale. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

def rest (x : ℝ) : ℂ := wave ↑x - 1 - ((τ*x:ℝ):ℂ)*Complex.I

theorem rest_bound {x : ℝ} (hx : 0 ≤ x) :
    ‖rest x‖ ≤ 2*(τ*x)*min 1 (τ*x) := by
  let z := ((τ*x:ℝ):ℂ)*Complex.I
  have hp := mul_nonneg tau_pos.le hx
  have hz : ‖z‖ = τ*x := by rw [show z = _ from rfl,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_of_nonneg hp]
  by_cases h : τ*x ≤ 1
  · rw [min_eq_right h,rest,wave_coe]
    have H := Complex.norm_exp_sub_one_sub_id_le (hz.trans_le h)
    rw [hz] at H
    exact H.trans (by nlinarith)
  · rw [min_eq_left (le_of_not_ge h),mul_one]
    have H := (norm_sub_le (wave ↑x-1) z).trans (add_le_add (wave_bound x) hz.le)
    rw [abs_of_nonneg hx] at H
    exact H.trans_eq (by ring)

def factor := 2*τ*(τ+1)

theorem factor_pos : 0 < factor := by unfold factor τ;positivity

theorem remainder (hb : 1 < b) (hr : b⁻¹ < r) (hr' : r < 1)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (j : ℤ) :
    ‖rest (b^j*(b⁻¹^n*x))‖ ≤ factor*(b^j*b⁻¹^n)*(r^n/r^j) := by
  have pb := zero_lt_one.trans hb
  have pr := (inv_pos.mpr pb).trans hr
  have pp := tau_pos
  have bj := zpow_pos pb j
  have bp := pow_pos (inv_pos.mpr pb) n
  let u := b^j*(b⁻¹^n*x)
  have pu : 0 ≤ u := mul_nonneg bj.le (mul_nonneg bp.le hx.1)
  have bu : u ≤ b^j*b⁻¹^n := by
    unfold u;rw [← mul_assoc];exact mul_le_of_le_one_right (by positivity) hx.2
  have H : min 1 (τ*u) ≤ (τ+1)*(r^n/r^j) := by
    rw [← zpow_natCast,← zpow_sub₀ pr.ne']
    rcases le_total j (n:ℤ) with hj|hj
    · have h : b^j*b⁻¹^n ≤ r^((n:ℤ)-j) := by
        rw [show b^j*b⁻¹^n = (b⁻¹)^((n:ℤ)-j) by
          rw [zpow_sub₀ (inv_pos.mpr pb).ne',zpow_natCast,inv_zpow,div_inv_eq_mul,mul_comm]]
        lift (n:ℤ)-j to ℕ using sub_nonneg.mpr hj with m hm
        rw [zpow_natCast,zpow_natCast]
        exact pow_le_pow_left₀ (inv_pos.mpr pb).le hr.le _
      exact (min_le_right _ _).trans (mul_le_mul (by linarith) (bu.trans h) pu (by positivity))
    · exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_zpow_of_nonpos₀ pr hr'.le (sub_nonpos.mpr hj)))
  refine (rest_bound pu).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bu pp.le) zero_le_two) H
    (le_min zero_le_one (by positivity)) (by positivity)).trans_eq ?_)
  unfold factor;ring

theorem quarter_wave : wave quarterTurn = Complex.I := by
  rw [quarterTurn,wave_coe,show 2*Real.pi*(1/4) = Real.pi/2 by ring,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

theorem physical_wave (V : PhaseTorus) (b l t : ℝ) (j : ℤ) :
    incrementTerm b l (Past.representative V) t j =
    l^j * (wave (V j)*(wave ↑(b^j*t) - 1)).re := by
  have he : (↑(Past.representative V j) : Angle) = V j := AddCircle.coe_equivIco
  rw [mul_sub (wave _),mul_one,← wave_add,Complex.sub_re,wave_re,wave_re,← he,
    ← AddCircle.coe_add,harmonicCos_coe,harmonicCos_coe]
  rfl

theorem mode_error (V : PhaseTorus) (b l t : ℝ) (c u : ℂ) (j : ℤ) :
    incrementTerm b l (Past.representative (V+complexPhaseOrbit c u)) t j -
    incrementTerm b l (Past.representative V) t j -
    t * (τ * mode c (b*l) (rotate V quarterTurn) u j) =
    l^j * (wave (V j)*(wave (complexPhaseOrbit c u j)-1)*rest (b^j*t)).re := by
  rw [physical_wave,physical_wave,mode_wave,rotate,Pi.add_apply,Pi.add_apply,wave_add,
    wave_add,quarter_wave,mul_zpow,rest]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem mode_error_bound (hb : 1 < b) (hl : 0 < l) (hr : b⁻¹ < r) (hr' : r < 1)
    (V : PhaseTorus) {u : ℂ} (hu : ‖u‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (j : ℤ) :
    let t := b⁻¹^n*x
    ‖incrementTerm b l (Past.representative (V+complexPhaseOrbit c u)) t j -
      incrementTerm b l (Past.representative V) t j -
      t * (τ * mode c (b*l) (rotate V quarterTurn) u j)‖ ≤
      (b⁻¹^n*(factor*r^n))*envelope c (b*l/r) M j := by
  intro t
  have pb := zero_lt_one.trans hb
  have pr := (inv_pos.mpr pb).trans hr
  have hf := factor_pos
  rw [mode_error,Real.norm_eq_abs,abs_mul,abs_of_pos (zpow_pos hl _)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (zpow_pos hl _).le).trans ?_
  rw [norm_mul,norm_mul,wave_unit,one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (remainder hb hr hr' n hx j) (norm_nonneg _)) (zpow_pos hl j).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wave_env (by positivity : 0 < b*l/r) hu j)
    (by positivity : 0 ≤ b⁻¹^n*(factor*r^n)))
  rw [div_zpow,mul_zpow]
  exact le_of_eq (by ring)

def taylorConstant (c : ℂ) (d r M : ℝ) :=
  factor*(∑' j, envelope c (d/r) M j)

theorem scalar_error (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b*l*‖c‖ < 1) (hr : b⁻¹ < r) (hr' : r < 1) (hs' : b*l*‖c‖ < r)
    (V : PhaseTorus) {u : ℂ} (hu : ‖u‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let t := b⁻¹^n*x
    ‖circleIncrement b l (V+complexPhaseOrbit c u) t - circleIncrement b l V t -
      t * (τ * scalar c (b*l) (rotate V quarterTurn) u)‖ ≤
      b⁻¹^n*(taylorConstant c (b*l) r M * r^n) := by
  intro t
  have pb := zero_lt_one.trans hb
  have pr := (inv_pos.mpr pb).trans hr
  have pl := (inv_pos.mpr pb).trans hl
  have hd := (inv_lt_iff_one_lt_mul₀' pb).mp hl
  have he := summable_env (show 1 < b*l/r from (one_lt_div pr).mpr (hr'.trans hd))
    (show b*l/r*‖c‖ < 1 by rw [div_mul_eq_mul_div,div_lt_one pr];exact hs') M
  let f := incrementTerm b l (Past.representative (V+complexPhaseOrbit c u)) t
  let g := incrementTerm b l (Past.representative V) t
  let h := mode c (b*l) (rotate V quarterTurn) u
  have hf : Summable f := summable_incrementTerm hb hl hl' _ _
  have hg : Summable g := summable_incrementTerm hb hl hl' _ _
  have hh : Summable h := summable_mode hd hs _ _
  change ‖(∑' j, f j) - (∑' j, g j) - t * (τ * ∑' j, h j)‖ ≤ _
  rw [← tsum_mul_left,← tsum_mul_left,← hf.tsum_sub hg,
    ← (hf.sub hg).tsum_sub ((hh.mul_left τ).mul_left t)]
  have sum := ((hf.sub hg).sub ((hh.mul_left τ).mul_left t)).norm
  refine (norm_tsum_le_tsum_norm sum).trans
    ((sum.tsum_le_tsum (fun j => mode_error_bound hb pl hr hr' V hu n hx j)
      (he.mul_left (b⁻¹^n*(factor*r^n)))).trans_eq ?_)
  rw [tsum_mul_left,taylorConstant]
  ring

variable {J : Finset ℂ}

theorem planar_error (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b*l*‖c‖ < 1) (hr : b⁻¹ < r) (hr' : r < 1) (hs' : b*l*‖c‖ < r)
    (V : PhaseTorus) (z : Stream J) (hu : ‖code c z‖ ≤ M)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let t := b⁻¹^n*x
    ‖planar b l (V+complexPhaseOrbit c (code c z)) t - planar b l V t -
      t • vector c (b*l) V z‖ ≤ b⁻¹^n*(taylorConstant c (b*l) r M * r^n) := by
  intro t
  have h₁ := scalar_error hb hl hl' hs hr hr' hs' V hu n hx
  have h₂ := scalar_error hb hl hl' hs hr hr' hs' (offset V) hu n hx
  have o : offset (V+complexPhaseOrbit c (code c z)) =
      offset V + complexPhaseOrbit c (code c z) := by
    funext j
    simp only [offset,Pi.add_apply];abel
  have e : rotate (offset V) quarterTurn = V := by
    funext j
    simp only [offset,rotate,quarterTurn,Pi.add_apply,sub_add_cancel]
  rw [e] at h₂
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    planar,o,vector,slope,smul_eq_mul]
  exact max_le h₁ h₂

theorem delayed_error (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b*l*‖c‖ < 1) (hr : b⁻¹ < r) (hr' : r < 1) (hs' : b*l*‖c‖ < r)
    (V : PhaseTorus) (z : Stream J) (hu : ‖code c z‖ ≤ M)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let q := (b*l)⁻¹
    let C := taylorConstant c (b*l) r M
    ‖planar b l (phaseShift^[n] (V+complexPhaseOrbit c (code c z))) x -
      planar b l (phaseShift^[n] V) x - q^n • (x • vector c (b*l) V z)‖ ≤
      q^n * ((|C|+1)*r^n) := by
  intro q C
  have pb := zero_lt_one.trans hb
  have pr := (inv_pos.mpr pb).trans hr
  have pl := (inv_pos.mpr pb).trans hl
  have eq : q^n = l⁻¹^n * b⁻¹^n := by unfold q;rw [mul_inv_rev,mul_pow]
  rw [Past.pullback hb hl hl',Past.pullback hb hl hl',eq,mul_smul,← smul_sub,
    ← smul_sub,smul_smul (b⁻¹^n) x,norm_smul,Real.norm_of_nonneg (pow_pos (inv_pos.mpr pl) n).le,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ((planar_error hb hl hl' hs hr hr' hs' V z hu n hx).trans ?_)
    (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (pow_pos pr n).le) (by positivity)

end ComplexWeierstrass.Conjugate

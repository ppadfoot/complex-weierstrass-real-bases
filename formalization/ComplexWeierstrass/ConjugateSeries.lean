import ComplexWeierstrass.Perturbation

/-! The slope series for a contracting transverse multiplier. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

abbrev τ := 2*Real.pi
theorem tau_pos : 0 < τ := by unfold τ;positivity

def shift (c u : ℂ) (j : ℤ) := (c^j*u).re

theorem shift_bound (c u : ℂ) (j : ℤ) : |shift c u j| ≤ ‖c‖^j * ‖u‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_zpow])

def mode (c : ℂ) (d : ℝ) (V : PhaseTorus) (u : ℂ) (j : ℤ) :=
  d^j * (harmonicCos ((V+complexPhaseOrbit c u) j) - harmonicCos (V j))

def scalar (c : ℂ) (d : ℝ) (V : PhaseTorus) (u : ℂ) := ∑' j, mode c d V u j

def envelope (c : ℂ) (d M : ℝ) (j : ℤ) :=
  if 0 ≤ j then τ*M*(d*‖c‖)^j else 2*d^j

theorem summable_env (hd : 1 < d) (hs : d*‖c‖ < 1) (M : ℝ) :
    Summable (envelope c d M) := by
  have hp := zero_lt_one.trans hd
  apply Summable.of_nat_of_neg_add_one
  · simpa [envelope] using
      (summable_geometric_of_lt_one (mul_nonneg hp.le (norm_nonneg c)) hs).mul_left (τ*M)
  · have hh := (summable_geometric_of_lt_one (inv_pos.mpr hp).le
        (inv_lt_one_of_one_lt₀ hd)).mul_left (2*d⁻¹)
    convert! hh using 1
    funext n
    dsimp only [envelope]
    rw [if_neg (by omega),show -(↑n+1 : ℤ) = -((n+1:ℕ):ℤ) by omega,
      zpow_neg,zpow_natCast,← inv_pow,pow_succ]
    ring

theorem wave_bound (x : ℝ) : ‖wave ↑x - 1‖ ≤ τ*|x| := by
  rw [wave_coe,mul_comm _ Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=τ*x)).trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos tau_pos]

theorem wave_env (hd : 0 < d) {u : ℂ} (hu : ‖u‖ ≤ M) (j : ℤ) :
    d^j * ‖wave (complexPhaseOrbit c u j) - 1‖ ≤ envelope c d M j := by
  have h := zpow_pos hd j
  unfold envelope
  split
  · change d^j * ‖wave ↑(shift c u j) - 1‖ ≤ _
    have hh := (shift_bound c u j).trans (mul_le_mul_of_nonneg_left hu
      (zpow_nonneg (norm_nonneg _) _))
    exact (mul_le_mul_of_nonneg_left ((wave_bound _).trans
      (mul_le_mul_of_nonneg_left hh tau_pos.le)) h.le).trans_eq (by rw [mul_zpow];ring)
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans_eq
      (by rw [wave_unit,norm_one];norm_num)) h.le

theorem mode_wave (c : ℂ) (d : ℝ) (V : PhaseTorus) (u : ℂ) (j : ℤ) :
    mode c d V u j = d^j * (wave (V j) * (wave (complexPhaseOrbit c u j) - 1)).re := by
  rw [mode,Pi.add_apply,← wave_re,← wave_re,wave_add,mul_sub (wave _),mul_one,Complex.sub_re]

theorem mode_bound (hd : 0 < d) {u : ℂ} (hu : ‖u‖ ≤ M) (j : ℤ) (V : PhaseTorus) :
    ‖mode c d V u j‖ ≤ envelope c d M j := by
  rw [mode_wave,Real.norm_eq_abs,abs_mul,abs_of_pos (zpow_pos hd _)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (zpow_pos hd _).le).trans ?_
  rw [norm_mul,wave_unit,one_mul]
  exact wave_env hd hu j

theorem summable_mode (hd : 1 < d) (hs : d*‖c‖ < 1) (V : PhaseTorus) (u : ℂ) :
    Summable (mode c d V u) :=
  .of_norm_bounded (summable_env hd hs ‖u‖) (fun j => mode_bound (zero_lt_one.trans hd) le_rfl j V)

theorem cont_orbit (c : ℂ) : Continuous (complexPhaseOrbit c) := by
  apply continuous_pi
  intro j
  exact continuous_quotient_mk'.comp (Complex.continuous_re.comp (continuous_const.mul continuous_id))

theorem cont_mode (c : ℂ) (d : ℝ) (j : ℤ) :
    Continuous (fun p : PhaseTorus × ℂ => mode c d p.1 p.2 j) := by
  have h := (continuous_apply j (A:=fun _ : ℤ => Angle))
  exact continuous_const.mul ((Past.cos_cont.comp (h.comp
    (continuous_fst.add ((cont_orbit c).comp continuous_snd)))).sub
      (Past.cos_cont.comp (h.comp continuous_fst)))

theorem cont_scalar {X : Type*} [TopologicalSpace X] {V : X → PhaseTorus} {u : X → ℂ}
    (hd : 1 < d) (hs : d*‖c‖ < 1) (hV : Continuous V) (hu : Continuous u)
    (bound : ∀ x, ‖u x‖ ≤ M) : Continuous (fun x => scalar c d (V x) (u x)) := by
  refine continuous_tsum (f:=fun j x => mode c d (V x) (u x) j) ?_ (summable_env hd hs M) ?_
  · intro j
    have H := (cont_mode c d j).comp (hV.prodMk hu)
    simpa only [Function.comp_def] using H
  · exact fun j x => mode_bound (zero_lt_one.trans hd) (bound x) j (V x)

theorem scalar_add (hd : 1 < d) (hs : d*‖c‖ < 1) (V : PhaseTorus) (u v : ℂ) :
    scalar c d V (u+v) = scalar c d V u + scalar c d (V+complexPhaseOrbit c u) v := by
  unfold scalar
  rw [← (summable_mode hd hs V u).tsum_add (summable_mode hd hs _ v)]
  apply tsum_congr
  intro j
  rw [mode,mode,mode,map_add,← add_assoc]
  ring

@[simp] theorem scalar_zero (c : ℂ) (d : ℝ) (V : PhaseTorus) : scalar c d V 0 = 0 := by
  simp [scalar,mode]

theorem scalar_scale (hd : 1 < d) (hc : c ≠ 0) (V : PhaseTorus) (u : ℂ) (k : ℕ) :
    scalar c d V (c^k*u) = d⁻¹^k * scalar c d (fun j => V (j-k)) u := by
  have hp := zero_lt_one.trans hd
  unfold scalar
  rw [← tsum_mul_left,← (Equiv.addRight (k:ℤ)).tsum_eq
    (fun i => d⁻¹^k * mode c d (fun j => V (j-k)) u i)]
  apply tsum_congr
  intro j
  have eq : complexPhaseOrbit c (c^k*u) j = complexPhaseOrbit c u (j+k) := by
    simp only [complexPhaseOrbit,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [zpow_add₀ hc,zpow_natCast,mul_assoc]
  simp only [mode,Equiv.coe_addRight,Pi.add_apply,eq,add_sub_cancel_right]
  rw [zpow_add₀ hp.ne',zpow_natCast,inv_pow]
  field_simp

end ComplexWeierstrass.Conjugate

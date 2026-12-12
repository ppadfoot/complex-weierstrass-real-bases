import ComplexWeierstrass.ConjugateSpread

/-! The tail of the digit stream yields a scaled copy of a transverse slope on every fibre. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

open Noise
variable {J : Finset ℂ} {v D : ℝ}

def quarterTurn : Angle := ↑(1/4:ℝ)
def vector (c : ℂ) (d : ℝ) (V : PhaseTorus) (z : Stream J) : Plane :=
  (slope c d (rotate V quarterTurn) z,slope c d V z)

theorem direction {a e : ℝ} (h : a^2+e^2=1) :
    ∃ t : Angle, ∀ x : Angle,
      -e*harmonicCos (x+quarterTurn) + a*harmonicCos x = harmonicCos (x+t) := by
  let z : ℂ := ⟨a,-e⟩
  have hn : ‖z‖ = 1 := by
    have hh : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change a*a + -e*(-e) = 1
      nlinarith
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  refine ⟨↑(z.arg/(2*Real.pi)),fun x => ?_⟩
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [quarterTurn,← AddCircle.coe_add,← AddCircle.coe_add,harmonicCos_coe,harmonicCos_coe,
    harmonicCos_coe,show 2*Real.pi*(y+1/4)=2*Real.pi*y+Real.pi/2 by ring,Real.cos_add_pi_div_two,
    mul_add,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),Real.cos_add,Complex.cos_arg hz,
    Complex.sin_arg,hn,div_one,div_one]
  simp only [z];ring

theorem projection (hd : 1 < d) (hs : d*‖c‖ < 1) (V : PhaseTorus)
    {a e : ℝ} (h : a^2+e^2=1) :
    ∃ U, ∀ z : Stream J, (frame a e (vector c d V z)).2 = slope c d U z := by
  obtain ⟨t,ht⟩ := direction h
  refine ⟨rotate V t,fun z => ?_⟩
  change -e*slope c d (rotate V quarterTurn) z + a*slope c d V z = _
  unfold slope scalar
  rw [mul_left_comm (-e),mul_left_comm a,← mul_add,← tsum_mul_left,← tsum_mul_left,
    ← ((summable_mode hd hs _ _).mul_left (-e)).tsum_add ((summable_mode hd hs _ _).mul_left a)]
  congr 1
  apply tsum_congr
  intro j
  simp only [mode,rotate,Pi.add_apply,add_right_comm (V j) quarterTurn,
    add_right_comm (V j) t,← ht (V j),← ht (V j + complexPhaseOrbit c (code c z) j)]
  ring

theorem affine_scale {F : Stream J → ℝ} (h : scale D v (law J) F)
    (w : Stream J) (a : ℝ) (hr : 0 < r) :
    scale (r*D) (r^2*v) (law J) (fun z => a+r*F (w+z)) := by
  refine ⟨continuous_const.add (continuous_const.mul
    (h.1.comp (continuous_const.add continuous_id))),fun y => ?_,fun z z' => ?_⟩
  · have eq (z : Stream J) : (a+r*F (w+z)-y)^2 = r^2*(F (w+z)-(y-a)/r)^2 := by
      rw [← mul_pow];congr 1;field_simp;ring
    simp_rw [eq,integral_const_mul]
    rw [integral_add_left_eq_self (μ:=law J) (fun x => (F x-(y-a)/r)^2)]
    exact mul_le_mul_of_nonneg_left (h.2.1 _) (sq_nonneg r)
  · rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (h.2.2 _ _) hr.le

theorem fibre_scale (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) (hd : 1 < d) (hs : d*‖c‖ < 1)
    (H : ∀ V, scale D v (law J) (slope c d V)) (U : PhaseTorus) (k : ℕ) (y : Stream J) :
    scale (d⁻¹^k*D) ((d⁻¹^k)^2*v) (law J) (fun z => slope c d U (y+insertTail k z)) := by
  let u := initialSum c k y
  let V := U+complexPhaseOrbit c u
  let V' : PhaseTorus := fun j => V (j-k)
  have he (z : Stream J) : slope c d U (y+insertTail k z) =
      τ * scalar c d U u + d⁻¹^k * slope c d V' (tail k y+z) := by
    rw [slope,slope,code_split hc',scalar_add hd hs,scalar_scale hd (norm_pos_iff.mp hc)]
    dsimp only [V',V,u];ring
  simp_rw [he]
  exact affine_scale (H V') _ _ (pow_pos (inv_pos.mpr (zero_lt_one.trans hd)) k)

theorem branches (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) (hd : 1 < d) (hs : d*‖c‖ < 1)
    (H : ∀ V, scale D v (law J) (slope c d V)) (V : PhaseTorus) :
    branching (law J) d⁻¹ D v (vector c d V) := by
  refine ⟨((H (rotate V quarterTurn)).1.prodMk (H V).1),fun k => ⟨insertTail k,insert_cont k,?_⟩⟩
  intro y a e ha
  obtain ⟨U,hu⟩ := projection (J:=J) hd hs V ha
  simp_rw [hu]
  exact fibre_scale hc hc' hd hs H U k y

theorem moments (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) (hd : 1 < d) (hs : d*‖c‖ < 1)
    (hD : 0 ≤ D) (hv : 0 < v) (H : ∀ V, scale D v (law J) (slope c d V)) :
    ∀ β : ℝ, β < 2 → ∃ p : ℕ, 2 ≤ p ∧ ∃ K : ℝ, 0 < K ∧
      ∀ V, Shear.MomentAt (law J) (vector c d V) β p K := by
  intro β hβ
  obtain ⟨p,hp,K,hK,M⟩ := uniform_gaussian (law J) (inv_pos.mpr (zero_lt_one.trans hd))
    (inv_lt_one_of_one_lt₀ hd) hD hv hβ
  exact ⟨p,hp,K,hK,fun U => M _ (branches hc hc' hd hs H U)⟩

end ComplexWeierstrass.Conjugate

import ComplexWeierstrass.ResponseTail

/-! A lower dimension estimate for derivative columns with no averaging over the original phases. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def decode (D : Columns) := (join D.1 - Complex.I*join D.2) / ((τ:ℂ)*Complex.I)

theorem decode_lip : LipschitzWith ⟨4/τ,by have := tau_pos;positivity⟩ decode := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,decode,decode,← sub_div,norm_div,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_of_nonneg tau_pos.le]
  have sub (p q : Plane) : join (p-q) = join p-join q := rfl
  change _ ≤ 4/τ * ‖x-y‖
  rw [div_mul_eq_mul_div,show join x.1-Complex.I*join x.2-(join y.1-Complex.I*join y.2) =
    join (x-y).1 - Complex.I*join (x-y).2 by simp only [Prod.fst_sub,Prod.snd_sub,sub,mul_sub];abel]
  apply div_le_div_of_nonneg_right _ tau_pos.le
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  have h₁ := (join_bound (x-y).1).trans
    (mul_le_mul_of_nonneg_left (le_max_left ‖(x-y).1‖ ‖(x-y).2‖) zero_le_two)
  have h₂ := (join_bound (x-y).2).trans
    (mul_le_mul_of_nonneg_left (le_max_right ‖(x-y).1‖ ‖(x-y).2‖) zero_le_two)
  exact (add_le_add h₁ h₂).trans_eq (by simp only [Prod.norm_def];ring)

theorem col_meas (b l : ℝ) (V : PhaseTorus) (c w : ℂ) :
    Measurable (fun x => col b l V x c w) := by
  refine Measurable.tsum (f:=fun j x => colTerm b l V x c w j) (fun j => ?_)
  apply Continuous.measurable
  simp only [colTerm,term,wave_coe]
  fun_prop

theorem columns_meas (b l : ℝ) (V : PhaseTorus) (c : ℂ) :
    Measurable (columns b l V c) := by
  have H : Measurable splitC := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable
  exact (H.comp (col_meas b l V c 1)).prodMk (H.comp (col_meas b l V c Complex.I))

theorem columns_lower {β : ℝ} (hb : 1 < b) (hl : 0 < l) (hβ : 0 < β) (hβ' : β < 1)
    (amp : l*‖c‖ = b^(-β))
    (H : ∀ θ, IntervalInput (track (curve b β θ)) (min (3-2*β) (1/β))) (V : PhaseTorus) :
    SmallBalls (Fibres.length.map (columns b l V c)) (min 2 (1/β)) := by
  obtain ⟨hs,hs',_⟩ := subcritical_params hb hβ hβ'
  rw [← amp] at hs hs'
  have hn : (τ:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr tau_pos.ne') Complex.I_ne_zero
  have eq : decode ∘ columns b l V c = fun x => join (planar b (b^(-β)) (twist c V) x) := by
    funext x
    rw [Function.comp_apply,decode,recover hb hl hs hs',amp,mul_div_cancel_left₀ _ hn]
  apply SmallBalls.pullback decode_lip.locallyLipschitz
  rw [Measure.map_map decode_lip.continuous.measurable (columns_meas ..),eq]
  exact height_lower hb hβ hβ' H (twist c V)

theorem columns_covered {β : ℝ} (hb : 1 < b) (hl : 0 < l) (hβ : 0 < β) (hβ' : β < 1)
    (amp : l*‖c‖ = b^(-β)) (H : Covered b β) (V : PhaseTorus) :
    SmallBalls (Fibres.length.map (columns b l V c)) (min 2 (1/β)) :=
  columns_lower hb hl hβ hβ' amp (H.graph hb hβ hβ') V

theorem exponent_gap {a β t : ℝ} (ha : 0 < a) (h : a < β) (ht : t < min 2 (1/a)) :
    a*t < β * min 2 (1/β) := by
  have hp := ha.trans h
  rw [mul_min_of_nonneg _ _ hp.le,mul_one_div_cancel hp.ne']
  rcases lt_min_iff.mp ht with ⟨p,q⟩
  exact lt_min ((mul_lt_mul_of_pos_left p ha).trans
    (mul_lt_mul_of_pos_right h zero_lt_two)) (by rw [mul_comm];exact (lt_div_iff₀ ha).mp q)

end ComplexWeierstrass.Response

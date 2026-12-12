import ComplexWeierstrass.ResponseModes

/-! The two real derivatives in the transverse parameter recover one complete complex series. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def columns (b l : ℝ) (V : PhaseTorus) (c : ℂ) (x : ℝ) : Columns :=
  (splitC (col b l V x c 1),splitC (col b l V x c Complex.I))

theorem recover_term (b l : ℝ) (V : PhaseTorus) (x : ℝ) (c : ℂ) (j : ℤ) :
    colTerm b l V x c 1 j - Complex.I*colTerm b l V x c Complex.I j =
      ((τ:ℂ)*Complex.I)*term b (l*‖c‖) (twist c V) x j := by
  have he : (((shift c 1 j):ℝ):ℂ) - Complex.I * ((shift c Complex.I j:ℝ):ℂ) = c^j := by
    rw [Conjugate.shift,Conjugate.shift,mul_one,Complex.mul_I_re,Complex.ofReal_neg,mul_neg,sub_neg_eq_add,
      mul_comm Complex.I,Complex.re_add_im]
  rw [colTerm,colTerm,twist_term]
  conv_rhs => rw [← he]
  ring

theorem recover (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1)
    (V : PhaseTorus) (x : ℝ) :
    let D := columns b l V c x
    join D.1 - Complex.I * join D.2 =
      ((τ:ℂ)*Complex.I)*join (planar b (l*‖c‖) (twist c V) x) := by
  have H := (col_sum hb hl hs hs' V x 1).sub
    ((col_sum hb hl hs hs' V x Complex.I).mul_left Complex.I)
  have he := (height_sum hb hs hs' (twist c V) x).mul_left ((τ:ℂ)*Complex.I)
  exact H.unique (he.congr_fun (fun j => recover_term b l V x c j))

theorem recover_distance (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1)
    (V : PhaseTorus) (x y : ℝ) :
    τ * dist (planar b (l*‖c‖) (twist c V) x) (planar b (l*‖c‖) (twist c V) y) ≤
      4 * dist (columns b l V c x) (columns b l V c y) := by
  let F := planar b (l*‖c‖) (twist c V)
  let D := columns b l V c
  have he : ((τ:ℂ)*Complex.I)*join (F x-F y) =
      join (D x-D y).1 - Complex.I*join (D x-D y).2 := by
    have H := recover hb hl hs hs' V
    have sub (p q : Plane) : join (p-q) = join p-join q := rfl
    simp only [F,D,Prod.fst_sub,Prod.snd_sub,sub,mul_sub,← H]
    abel
  rw [dist_eq_norm,dist_eq_norm]
  have h := mul_le_mul_of_nonneg_left (split_bound (join (F x-F y))) tau_pos.le
  rw [split_join,← Real.norm_of_nonneg tau_pos.le,← Complex.norm_real,
    ← mul_one ‖(τ:ℂ)‖,← Complex.norm_I,← norm_mul,← norm_mul,he] at h
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg tau_pos.le] at h
  refine h.trans ((norm_sub_le ..).trans ?_)
  rw [norm_mul,Complex.norm_I,one_mul]
  have h₁ := (join_bound (D x-D y).1).trans
    (mul_le_mul_of_nonneg_left (le_max_left ‖(D x-D y).1‖ ‖(D x-D y).2‖) zero_le_two)
  have h₂ := (join_bound (D x-D y).2).trans
    (mul_le_mul_of_nonneg_left (le_max_right ‖(D x-D y).1‖ ‖(D x-D y).2‖) zero_le_two)
  exact (add_le_add h₁ h₂).trans_eq (by unfold D;simp only [Prod.norm_def];ring)

theorem move_eq (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1)
    (V : PhaseTorus) (x : ℝ) (p : Slicing.Param) :
    col b l V x c (join p) = join (move (columns b l V c x) p) := by
  have H := ((col_sum hb hl hs hs' V x 1).mul_left (p.1:ℂ)).add
    ((col_sum hb hl hs hs' V x Complex.I).mul_left (p.2:ℂ))
  have he (j : ℤ) : (p.1:ℂ)*colTerm b l V x c 1 j +
      (p.2:ℂ)*colTerm b l V x c Complex.I j = colTerm b l V x c (join p) j := by
    simp only [colTerm,Conjugate.shift,mul_one,Complex.I_re,Complex.I_im,Complex.ofReal_zero,join,
      Complex.mul_re,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  have hh := (col_sum hb hl hs hs' V x (join p)).unique (H.congr_fun (fun j => (he j).symm))
  rw [hh]
  apply Complex.ext <;> simp [join,move,columns,splitC]

end ComplexWeierstrass.Response

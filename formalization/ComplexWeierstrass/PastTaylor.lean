import ComplexWeierstrass.PastMoment
import ComplexWeierstrass.Rectangles

/-! Uniform first-order control for a change supported on past coordinates. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer
open scoped ENNReal Topology

variable {b l q : ℝ}

theorem angle_diff (hb : 1 < b) (V : PhaseTorus) (z : group b) (x y : ℝ) (i : ℕ) :
    |form (angles b V x) i z - form (angles b V y) i z| ≤ 2*Real.pi*|x-y| := by
  let j := Int.negSucc i
  let t := representative (V+z.val) j
  have he (u : ℝ) : form (angles b V u) i z =
      Real.cos (2*Real.pi*(t+b^j*u+1/4)) := by
    have e : angles b V u i + χ b i z = (↑(t+b^j*u+1/4 : ℝ) : Angle) := by
      have et : (↑t : Angle) = V j + z.val j := AddCircle.coe_equivIco
      change V j + (↑(b^j*u+1/4 : ℝ) : Angle) + z.val j = _
      simp only [AddCircle.coe_add,et]
      abel
    rw [form,e,harmonicCos_coe]
  rw [he,he]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have h := zpow_pos (zero_lt_one.trans hb) j
  have h' : b^j ≤ 1 := by
    unfold j
    rw [zpow_negSucc]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
  rw [← mul_sub,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← mul_sub,
    abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h') (by positivity)

theorem slope_diff (hb : 1 < b) (hq : 0 < q) (hq' : q < 1)
    (V : PhaseTorus) (z : group b) (x y : ℝ) :
    |slope q (angles b V x) z - slope q (angles b V y) z| ≤
      q/(1-q)*(2*Real.pi*|x-y|) := by
  have hx := slope_sum hq hq' (angles b V x) z
  have hy := slope_sum hq hq' (angles b V y) z
  rw [slope,slope,← hx.tsum_sub hy,← Real.norm_eq_abs]
  refine ((norm_tsum_le_tsum_norm (hx.sub hy).norm).trans
    ((hx.sub hy).norm.tsum_le_tsum ?_ ((weights hq hq').mul_right (2*Real.pi*|x-y|)))).trans_eq ?_
  · intro i
    simp only [← mul_sub,norm_mul,Real.norm_of_nonneg (pow_pos hq (i+1)).le]
    exact mul_le_mul_of_nonneg_left (angle_diff hb V z x y i) (pow_pos hq _).le
  · simp only [tsum_mul_right,pow_succ,tsum_geometric_of_lt_one hq.le hq']
    ring

def speed (q : ℝ) := 4*Real.pi*(q/(1-q))
def curvature (q : ℝ) := speed q * (2*Real.pi)

theorem directional_derivative (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (z : group b) {a c : ℝ} (h : a^2+c^2=1) :
    ∃ U : PhaseTorus, ∀ x, HasDerivAt (changeInHeight b l V a c z)
      (2*Real.pi * (slope (b*l)⁻¹ (angles b U x) z -
        slope (b*l)⁻¹ (angles b U x) (0 : group b))) x := by
  obtain ⟨t,ht⟩ := planar_rotation hb hl hl' h
  refine ⟨rotate V t,fun x => ?_⟩
  have eq : changeInHeight b l V a c z =
      fun y => negative b l (rotate V t + z.val) y - negative b l (rotate V t) y := by
    funext y
    rw [changeInHeight,ht,ht,show rotate (V+z.val) t = rotate V t + z.val by
      unfold rotate;abel,cancel_future hb hl hl']
  rw [eq,mul_sub]
  have H := negative_deriv hb hl (l:=l) (rotate V t) (0 : group b) x
  rw [show (0 : group b).val = (0 : PhaseTorus) from rfl,add_zero] at H
  exact (negative_deriv hb hl (rotate V t) z x).sub H

theorem directional_bounds (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (z : group b) {a c : ℝ} (h : a^2+c^2=1) (x y : ℝ) :
    let D := deriv (changeInHeight b l V a c z)
    |D x| ≤ speed (b*l)⁻¹ ∧ |D x-D y| ≤ curvature (b*l)⁻¹*|x-y| := by
  intro D
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' := inv_lt_one_of_one_lt₀ h₀
  obtain ⟨U,hu⟩ := directional_derivative hb hl hl' V z h
  let A (x : ℝ) := angles b U x
  let q := (b*l)⁻¹
  have hp := Real.pi_pos
  have eq (x : ℝ) : D x = 2*Real.pi*(slope q (A x) z - slope q (A x) (0 : group b)) :=
    (hu x).deriv
  rw [eq,eq,← mul_sub]
  simp only [abs_mul (2*Real.pi) _,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  constructor
  · refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (slope_bound hq hq' (A x) z) (slope_bound hq hq' (A x) (0 : group b))))
        (by positivity : 0 ≤ 2*Real.pi)).trans_eq ?_
    unfold speed;ring
  · rw [sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (slope_diff hb hq hq' U z x y) (slope_diff hb hq hq' U (0 : group b) x y)))
        (by positivity : 0 ≤ 2*Real.pi)).trans_eq ?_
    unfold curvature speed;ring


theorem vector_bounds (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (z : group b) (x y : ℝ) :
    ‖vector b l V x z‖ ≤ speed (b*l)⁻¹ ∧
    ‖vector b l V x z - vector b l V y z‖ ≤ curvature (b*l)⁻¹ * |x-y| := by
  have H := directional_bounds hb hl hl' V z (a:=0) (c:=-1) (by norm_num) x y
  have G := directional_bounds hb hl hl' V z (a:=1) (c:=0) (by norm_num) x y
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,vector,Real.norm_eq_abs]
  exact ⟨max_le H.1 G.1,max_le H.2 G.2⟩

theorem vector_deriv (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (z : group b) (x : ℝ) :
    HasDerivAt (fun u => planar b l (V+z.val) u - planar b l V u) (vector b l V x z) x := by
  obtain ⟨_,h₁⟩ := projected_deriv hb hl hl' V x (a:=0) (c:=-1) (by norm_num)
  obtain ⟨_,h₂⟩ := projected_deriv hb hl hl' V x (a:=1) (c:=0) (by norm_num)
  have he : (fun u => planar b l (V+z.val) u - planar b l V u) =
      fun u => (changeInHeight b l V 0 (-1) z u,changeInHeight b l V 1 0 z u) := by
    funext u;ext <;> simp [changeInHeight,frame]
  rw [he]
  exact (h₁ z).differentiableAt.hasDerivAt.prodMk (h₂ z).differentiableAt.hasDerivAt

theorem taylor (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (z : group b) {x : ℝ} (hx : 0 ≤ x) :
    ‖planar b l (V+z.val) x - planar b l V x - x • vector b l V 0 z‖ ≤
      curvature (b*l)⁻¹ * x^2 := by
  let f (u : ℝ) := planar b l (V+z.val) u - planar b l V u - u • vector b l V 0 z
  let g (u : ℝ) := vector b l V u z - vector b l V 0 z
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have he := (vector_deriv hb hl hl' V z u).sub
      ((hasDerivAt_id' u).smul_const (vector b l V 0 z))
    rw [one_smul] at he
    exact he
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₀)
  have hp : 0 ≤ curvature (b*l)⁻¹ := by unfold curvature speed;positivity
  have bound (u : ℝ) (hu : u ∈ Icc 0 x) : ‖g u‖ ≤ curvature (b*l)⁻¹*x := by
    refine (vector_bounds hb hl hl' V z u 0).2.trans (mul_le_mul_of_nonneg_left ?_ hp)
    simpa [abs_of_nonneg hu.1] using hu.2
  have H := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) bound (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  have hzero : f 0 = 0 := by simp [f,planar,Return.zero_increment]
  rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx,mul_assoc,← sq] at H
  exact H

end ComplexWeierstrass.Past

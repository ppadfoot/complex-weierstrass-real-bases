import ComplexWeierstrass.UniformWindows

/-! Exact recentering of the bilateral series, and a count for a
single strip along a window starting at an arbitrary scale. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Weierstrass.GraphWindow MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

abbrev Turn := AddCircle (1:ℝ)
def rotate (V : PhaseTorus) (τ : Turn) : PhaseTorus := V + fun _ => τ

theorem zoom_scale {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) (x y : ℝ) :
    circleIncrement b l V y - circleIncrement b l V x =
      l^n * circleIncrement b l (zoom b V n x) (b^n*(-x+y)) := by
  let φ : ℤ → ℝ := fun i => AddCircle.equivIco 1 0 (V i)
  have he (i : ℤ) : (↑(φ i) : Turn) = V i := AddCircle.coe_equivIco
  have hb₀ := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb₀).trans hl
  have hbg := (inv_lt_iff_one_lt_mul₀' hb₀).mp hl
  have h := rayIncrement_recenter_scale hb₀ hl₀ hl' hbg
    (c := fun _ => 1) (d := fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    φ n x (b^n*(-x+y))
  have hs : x + (b^n)⁻¹ * (b^n*(-x+y)) = y := by field_simp;ring
  simp only [zpow_neg,zpow_natCast,hs,rayIncrement_ones,mul_one] at h
  have hz : zoom b V n x =
      fun i : ℤ => (↑(φ (i+n)+b^(i+(n:ℤ))*x) : Turn) := by
    funext i
    unfold zoom
    rw [AddCircle.coe_add,he,add_comm i,add_comm (V _)]
  rw [hz,circleIncrement_of_real]
  exact h

theorem uniform_scale_bound {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : PhaseTorus) (n : ℕ) (x y : ℝ), |y-x| ≤ (b^n)⁻¹ →
      |circleIncrement b l V y - circleIncrement b l V x| ≤ C*l^n := by
  have H := continuous_cropped_increment hb hl hl'
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).exists_bound_of_continuousOn
    H.continuousOn
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun V n x y hy => ?_⟩
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hl
  have hp := pow_pos bp n
  let u := b^n*(-x+y)
  have hu : u ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    unfold u
    rw [abs_mul,abs_of_pos hp,neg_add_eq_sub]
    exact (mul_le_mul_of_nonneg_left hy hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  have h := hC (zoom b V n x,u) ⟨mem_univ _,hu⟩
  simp only [cropTime,min_eq_left hu.2,max_eq_right hu.1,Real.norm_eq_abs] at h
  rw [zoom_scale hb hl hl',abs_mul,abs_of_pos (pow_pos lp n),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (pow_pos lp n).le

theorem strip_step {b l C : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (bound : ∀ (V : PhaseTorus) (n : ℕ) (x y : ℝ), |y-x| ≤ (b^n)⁻¹ →
      |circleIncrement b l V y - circleIncrement b l V x| ≤ C*l^n)
    (V : PhaseTorus) (n q : ℕ) (A : Set ℝ) (t : ℝ) (ht : A ⊆ ball t (radius b n))
    (near : ∀ x ∈ A, ∀ z ∈ A,
      |circleIncrement b l V z - circleIncrement b l V x| ≤ 2*l^(n+q))
    (x : ℝ) (hx : x ∈ A) :
    volume (wide A (radius b (n+q))) ≤ ENNReal.ofReal ((b^n)⁻¹) *
      volume (stripTimes b l (zoom b V n x) ((C+2)*l^q)) := by
  have hb₀ := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb₀).trans hl
  let E := stripTimes b l (zoom b V n x) ((C+2)*l^q)
  have hp := pow_pos hb₀ n
  have cmp : (b^(n+q))⁻¹ ≤ (b^n)⁻¹ := by gcongr; exact hb.le;omega
  have sub : wide A (radius b (n+q)) ⊆
      (fun y : ℝ => (-x)+y) ⁻¹' ((fun u : ℝ => b^n*u) ⁻¹' E) := by
    rintro y ⟨z,hz,hy⟩
    have d := mem_ball.mp (ht hx)
    have d' := mem_ball.mp (ht hz)
    unfold radius at hy d d'
    have hxy : |y-x| ≤ (b^n)⁻¹ := by
      rw [← Real.dist_eq]
      linarith [inv_pos.mpr hp,dist_triangle_right z x t,dist_triangle y z x]
    have hyz : |y-z| ≤ (b^(n+q))⁻¹ := by rw [← Real.dist_eq];linarith [dist_nonneg (x := y) (y := z)]
    refine ⟨abs_le.mp ?_,?_⟩
    · change |b^n*(-x+y)| ≤ 1
      rw [abs_mul,abs_of_pos hp,neg_add_eq_sub]
      exact (mul_le_mul_of_nonneg_left hxy hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
    · have h := (abs_sub_le (circleIncrement b l V y) (circleIncrement b l V z)
        (circleIncrement b l V x)).trans (add_le_add (bound V _ z y hyz) (near _ hx _ hz))
      rw [zoom_scale hb hl hl' V n x y,abs_mul,abs_of_pos (pow_pos hl₀ n),← add_mul,pow_add,
        mul_left_comm] at h
      exact (mul_le_mul_iff_right₀ (pow_pos hl₀ n)).mp h
  exact (measure_mono sub).trans_eq (by
    rw [measure_preimage_add,Real.volume_preimage_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp)])

private theorem global_mass {S : Set ℝ} (hs : S ⊆ Icc (0:ℝ) 1) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (T : ℝ)
    (bound : ∀ x ∈ S, volume (ball x r ∩ S) ≤ ENNReal.ofReal (2*r*Real.exp (-T))) :
    volume S ≤ ENNReal.ofReal (6*Real.exp (-T)) := by
  have H := average_children ((isBounded_Icc _ _).subset hs) hr
    (by positivity : 0 ≤ 2*r*Real.exp (-T)) (by
      intro x hx
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound x hx)).trans_eq
        (ENNReal.toReal_ofReal (by positivity)))
  have sub : wide S r ⊆ Icc (-1:ℝ) 2 := by
    rintro y ⟨x,hx,h⟩
    rw [Real.dist_eq,abs_lt] at h
    obtain ⟨a,b⟩ := hs hx
    constructor <;> linarith
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top).mp
  refine H.trans ((mul_le_mul_right (measure_mono sub) _).trans_eq ?_)
  rw [Real.volume_Icc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hr.le]
  congr 1
  ring

theorem strip_count {b l C t d : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (bound : ∀ (V : PhaseTorus) (n : ℕ) (x y : ℝ), |y-x| ≤ (b^n)⁻¹ →
      |circleIncrement b l V y - circleIncrement b l V x| ≤ C*l^n)
    {q : ℕ} (hq : 0 < q) (f : C(PhaseTorus,ℝ))
    (hf : ∀ V, volume (stripTimes b l V ((C+2)*l^q)) ≤ ENNReal.ofReal (Real.exp (-f V)/4))
    {K : ℕ} (hk : left q d K < right q (-Real.log l) K)
    (V : PhaseTorus) (τ : Turn) (z : ℝ) (S : Set ℝ) (hs : S ⊆ Icc (0:ℝ) 1)
    (good : ∀ x ∈ S, (V,x) ∈ windowSet b (-Real.log l) d t q f K)
    (hstrip : ∀ x ∈ S, |circleIncrement b l (rotate V τ) x-z| ≤ scale K) :
    volume S ≤ ENNReal.ofReal (6*scale K^t) := by
  have hb₀ := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb₀).trans hl
  have ha := neg_pos.mpr (Real.log_neg hl₀ hl')
  let L := left q d K
  let M := right q (-Real.log l) K
  let R (i : ℕ) := radius b (q*i)
  let W := rotate V τ
  let cost (i : ℕ) (x : ℝ) := f (zoom b W (q*i) x)
  have path (x : ℝ) (hx : x ∈ S) : K*t ≤ ∑ j ∈ Finset.Ico L M, cost j x := by
    have e (j : ℕ) : zoom b W (q*j) x = zoom b V (q*j) x + fun _ => τ := by
      funext i
      simp only [zoom,W,rotate,Pi.add_apply,add_assoc]
    simp only [cost,e]
    exact good x hx (fun _ => τ)
  have vert (i : ℕ) (hi : i ≤ M) : scale K ≤ l^(q*i) := by
    have h : (i:ℝ) ≤ (K:ℝ)/(q*(-Real.log l)) :=
      (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
    have h' := (le_div_iff₀ (by positivity : 0 < q*(-Real.log l))).mp h
    rw [scale_exp,← Real.exp_log (pow_pos hl₀ (q*i)),Real.log_pow,Nat.cast_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hR (i : ℕ) : 0 < R i := by unfold R radius;positivity
  have hR1 : R L ≤ 1 := by
    unfold R radius
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n:=q*L) hb.le)]
  have he : scale K^t = Real.exp (-(K*t)) := by
    rw [scale_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,neg_mul]
  rw [he]
  refine global_mass hs (hR L) hR1 _ ?_
  intro y _
  have cnt := count R hR cost (ball y (R L) ∩ S) L (M-L) (K*t) y inter_subset_left
  rw [show L+(M-L) = M from Nat.add_sub_of_le hk.le] at cnt
  refine cnt ?_ (fun _ hx => path _ hx.2)
  intro i hi A hA a hw x hx
  have hh := vert (i+1) (Finset.mem_Ico.mp hi).2
  rw [Nat.mul_succ] at hh
  have near (x : ℝ) (hx : x ∈ A) (y : ℝ) (hy : y ∈ A) :
      |circleIncrement b l W y - circleIncrement b l W x| ≤ 2*l^(q*i+q) := by
    have h₁ := hstrip _ (hA hx).2
    have h₂ := hstrip _ (hA hy).2
    unfold W
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have H := strip_step hb hl hl' bound W (q*i) q A a hw near x hx
  unfold R radius
  rw [Nat.mul_succ]
  refine H.trans ((mul_le_mul_right (hf _) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold cost
  congr 1
  ring

end ComplexWeierstrass.Transfer

import ComplexWeierstrass.Paths

/-! Local mass on one choice of block length and residue class.
The initial ball has a common radius for all choices. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Metric Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem charged {b l C : ℝ} (hb : 1 < b) (hl : b⁻¹ < l)
    (hl' : l < 1) (hC : 0 < C) (t : ℝ) (θ : ℕ → ℝ) {m : ℕ}
    (hm : 0 < m) (n : ℕ) (x : ℝ) :
    volume (returns b l (state b θ n x) (C*l^m)) ≤
      ENNReal.ofReal (Real.exp (-charge b l C t θ m n x)/4) := by
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  unfold charge blockValue
  split
  next h =>
    rw [← mul_assoc]
    exact (sandwich hb hl hl' (mul_pos hC (pow_pos hl₀ _)) _).1.trans
      (ENNReal.ofReal_le_ofReal (le_of_lt h))
  next =>
    refine (measure_mono (show returns b l (state b θ n x) (C*l^m) ⊆ Icc (-1:ℝ) 1
      from fun _ hu => hu.1)).trans ?_
    rw [Real.volume_Icc,neg_mul,neg_neg]
    apply ENNReal.ofReal_le_ofReal
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith [Real.add_one_le_exp ((m:ℝ)*8)]

private theorem common_radius {b l : ℝ} (hb : 1 < b) (hl : 0 < l) (hl' : l < 1)
    (K M e : ℕ) (he : e ≤ M) :
    radius b (1+M)*scale K ≤ radius b (firstDepth b K+e) ∧
    2*radius b (firstDepth b K+e) ≤ scale K ∧
    ∀ i ≤ lastDepth l K, scale K ≤ l^i := by
  have hp := zero_lt_one.trans hb
  obtain ⟨lo,hi,vert⟩ := scale_geometry hb hl hl' (q:=1) (by decide) K
  simp only [one_mul] at lo hi vert
  refine ⟨?_,?_,vert⟩
  · have eq (i : ℕ) : radius b (i+M) = radius b i * (b^M)⁻¹ := by
      unfold radius
      rw [pow_add,mul_inv]
      ring
    refine le_trans ?_ (radius_anti hb (Nat.add_le_add_left he (firstDepth b K)))
    rw [eq,eq,mul_right_comm]
    exact mul_le_mul_of_nonneg_right lo (by positivity)
  · exact (mul_le_mul_of_nonneg_left (radius_anti hb (Nat.le_add_right _ _)) (by norm_num)).trans hi

theorem chosen_count {b α C : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (hC : 0 < C) (holder : ∀ (θ : ℕ → ℝ) (x y : ℝ), |x-y| ≤ 1 →
      ‖curve b α θ x - curve b α θ y‖ ≤ C*|x-y|^α)
    (θ : ℕ → ℝ) (t w : ℝ) {m : ℕ} (hm : 0 < m)
    (M e : ℕ) (he : e ≤ M) :
    let l := b^(-α)
    ∀ᶠ K : ℕ in atTop, ∀ z, volume {x | track (curve b α θ) x ∈
      ball z (radius b (1+M)*scale K) ∧ pathOK b l (C+3) t w θ K m e x} ≤
      ENNReal.ofReal ((scale K)^(1+w)) := by
  let l := b^(-α)
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  have hb₀ := zero_lt_one.trans hb
  have hl₀ : 0 < l := (inv_pos.mpr hb₀).trans hl
  obtain ⟨hB,hBA⟩ := log_order hb hl hl'
  obtain ⟨grow,_⟩ := GraphWindow.endpoint_limits (q:=1) (by decide) hB hBA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (step_bound hb ha ha1 hC holder m)
  filter_upwards [grow.eventually (eventually_ge_atTop N)] with K hk
  intro z
  let r := radius b (1+M)*scale K
  let F := track (curve b α θ)
  let S := {x | F x ∈ ball z r ∧ pathOK b l (C+3) t w θ K m e x}
  let n := depth b K e m
  let J := countSteps b l K e m
  let R (j : ℕ) := radius b (n j)
  let cost (j : ℕ) := charge b l (C+3) t θ m (n j)
  obtain ⟨rad,small,vert⟩ := common_radius hb hl₀ hl' K M e he
  have e0 : n 0 = firstDepth b K+e := by simp [n,depth,points]
  rw [← e0] at rad small
  have hR (j : ℕ) : 0 < R j := by unfold R radius;positivity
  have win : S ⊆ ball z.1 (R 0) := by
    intro x hx
    have H := mem_ball.mp hx.1
    rw [Prod.dist_eq] at H
    exact mem_ball.mpr ((max_lt_iff.mp H).1.trans_le rad)
  have cnt := count R hR cost S 0 J (K*w) z.1 win
  rw [zero_add,Nat.Ico_zero_eq_range] at cnt
  have steps : ∀ j ∈ Finset.range J, ∀ A ⊆ S, ∀ a, A ⊆ ball a (R j) →
      ∀ x ∈ A, volume (wide A (R (j+1))) ≤ ENNReal.ofReal (R j * Real.exp (-cost j x)) := by
    intro j hj A hA a hw x hx
    have hj' := Finset.mem_range.mp hj
    have H := (hA hx).2.1
    have hn : N ≤ n j := (show N ≤ firstDepth b K from hk).trans
      (Finset.mem_Ico.mp (H j hj'.le)).1
    have hh := vert (n (j+1)) (Finset.mem_Ico.mp (H _ hj')).2.le
    have suc : n (j+1) = n j + m := depth_succ _ _ _ _ _
    rw [suc] at hh
    have close (x : ℝ) (h : x ∈ A) : dist (curve b α θ x) z.2 < r := by
      have hh := mem_ball.mp (hA h).1
      rw [Prod.dist_eq] at hh
      exact (max_lt_iff.mp hh).2
    have near : ∀ x ∈ A, ∀ y ∈ A, dist (curve b α θ y) (curve b α θ x) ≤ 2*l^(n j+m) := by
      intro x hx y hy
      have hrad : r ≤ R 0 := rad
      have hs : 2*R 0 ≤ scale K := small
      linarith [close x hx,close y hy,dist_triangle_right (curve b α θ y)
        (curve b α θ x) z.2,scale_pos K]
    have h := hN _ hn θ A a hw near x hx
    unfold R radius
    rw [suc]
    refine h.trans ((mul_le_mul_right (charged hb hl hl' (by positivity : 0 < C+3) t θ hm _ _) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold cost l
    congr 1
    ring
  refine (cnt steps (fun _ hx => hx.2.2)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le).trans_eq ?_
  rw [scale_exp,← Real.exp_add,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring

end ComplexWeierstrass.Transfer

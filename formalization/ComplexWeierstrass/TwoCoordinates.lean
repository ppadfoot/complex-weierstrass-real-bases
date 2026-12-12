import ComplexWeierstrass.BranchCount
import Weierstrass.DyadicRates

/-! Local comparison of the two physical coordinates with one simultaneous
return event in the bilateral phase space. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def extend (θ : ℕ → ℝ) (i : ℤ) := θ i.toNat
def offset (V : PhaseTorus) : PhaseTorus := fun j => V j - ↑(1/4:ℝ)
def state (b : ℝ) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) : PhaseTorus :=
  fun i => ↑(environment b (extend θ) n x i)

theorem offset_state (b : ℝ) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    offset (state b θ n x) = state b (quarter θ) n x := by
  funext i
  simp only [offset,state,environment,extend,quarter,← AddCircle.coe_sub,add_sub_assoc]

def returns (b l : ℝ) (V : PhaseTorus) (r : ℝ) : Set ℝ :=
  {u | u ∈ Icc (-1) 1 ∧ |circleIncrement b l V u| ≤ r ∧ |circleIncrement b l (offset V) u| ≤ r}

def radius (b : ℝ) (n : ℕ) := (b^n)⁻¹/4

theorem increment {b α : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (q : ℕ) :
    let l := b^(-α)
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℕ → ℝ, ∀ x y : ℝ, |y-x| ≤ (b^n)⁻¹ →
      ∀ D : ℝ, ‖curve b α θ y - curve b α θ x‖ ≤ D*l^(n+q) →
        b^n*(-x+y) ∈ returns b l (state b θ n x) ((D+1)*l^q) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  let l := b^(-α)
  let g := (b*l)⁻¹
  have hb₀ := zero_lt_one.trans hb
  have hl₀ : 0 < l := (inv_pos.mpr hb₀).trans hl
  have hg : 0 < g := inv_pos.mpr (mul_pos hb₀ hl₀)
  have hg₁ : g < 1 := inv_lt_one_of_one_lt₀ ((inv_lt_iff_one_lt_mul₀' hb₀).mp hl)
  have small : Tendsto (fun n : ℕ => 2*Real.pi*g^(n+1)*(1-g)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hg.le hg₁
    simpa only [pow_succ,mul_zero,zero_mul] using
      ((h.mul_const g).const_mul (2*Real.pi)).mul_const (1-g)⁻¹
  filter_upwards [small.eventually (eventually_lt_nhds (pow_pos hl₀ q))] with n hn
  intro θ x y hxy D H
  let u := b^n*(-x+y)
  have hp := pow_pos hb₀ n
  have hu : |u| ≤ 1 := by
    unfold u
    rw [abs_mul,abs_of_pos hp,neg_add_eq_sub]
    exact (mul_le_mul_of_nonneg_left hxy hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  have hy : x+(b^n)⁻¹*u = y := by unfold u;field_simp;ring
  have one (ψ : ℕ → ℝ)
      (h : |series b l ψ y-series b l ψ x| ≤ D*l^(n+q)) :
      |circleIncrement b l (state b ψ n x) u| ≤ (D+1)*l^q := by
    have c := circle_increment_comparison hb hl hl' (extend ψ) n x u hu
    rw [hy,show (fun j : ℕ => extend ψ j) = ψ by funext j;simp [extend]] at c
    let d := (l^n)⁻¹*(series b l ψ y-series b l ψ x)
    have hd : |d| ≤ D*l^q := by
      unfold d
      rw [abs_mul,abs_of_pos (by positivity : 0 < (l^n)⁻¹)]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by rw [pow_add];field_simp)
    have e := abs_sub_le (circleIncrement b l (state b ψ n x) u) d 0
    simp only [sub_zero] at e
    change |circleIncrement b l (state b ψ n x) u-d| ≤ 2*Real.pi*g^(n+1)*(1-g)⁻¹ at c
    linarith
  refine ⟨abs_le.mp hu,one θ ((Complex.abs_re_le_norm _).trans H),?_⟩
  rw [offset_state]
  exact one _ ((Complex.abs_im_le_norm _).trans H)

theorem scale_bound {b α : ℝ} (hb : 1 < b) (_ha : 0 < α) (m : ℕ) :
    ((b^m)⁻¹)^α = (b^(-α))^m := by
  have hb₀ := zero_lt_one.trans hb
  rw [Real.rpow_def_of_pos (inv_pos.mpr (pow_pos hb₀ m)),Real.log_inv,Real.log_pow,
    Real.rpow_def_of_pos hb₀,← Real.exp_nat_mul]
  congr 1
  ring

theorem step_bound {b α C : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (hC : 0 < C) (holder : ∀ (θ : ℕ → ℝ) (x y : ℝ), |x-y| ≤ 1 →
      ‖curve b α θ x - curve b α θ y‖ ≤ C*|x-y|^α) (q : ℕ) :
    let l := b^(-α)
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℕ → ℝ, ∀ A : Set ℝ, ∀ t, A ⊆ ball t (radius b n) →
      (∀ x ∈ A, ∀ z ∈ A, dist (curve b α θ z) (curve b α θ x) ≤ 2*l^(n+q)) →
      ∀ x ∈ A, volume (wide A (radius b (n+q))) ≤ ENNReal.ofReal ((b^n)⁻¹) *
        volume (returns b l (state b θ n x) ((C+3)*l^q)) := by
  let l := b^(-α)
  have hb₀ := zero_lt_one.trans hb
  filter_upwards [increment hb ha ha1 q] with n hn
  intro θ A t ht near x hx
  let E := returns b l (state b θ n x) ((C+3)*l^q)
  have hp := pow_pos hb₀ n
  have cmp : (b^(n+q))⁻¹ ≤ (b^n)⁻¹ := by gcongr; exact hb.le;omega
  have cmp' : (b^(n+q))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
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
    have H := (holder θ y z (hyz.trans cmp')).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hyz ha.le) hC.le)
    rw [scale_bound hb ha] at H
    change b^n*(-x+y) ∈ returns b l _ _
    rw [show C+3=C+2+1 by ring]
    apply hn θ x y hxy (C+2)
    rw [← dist_eq_norm,add_mul]
    exact (dist_triangle _ (curve b α θ z) _).trans
      (add_le_add (by rw [dist_eq_norm]; exact H) (near x hx z hz))
  exact (measure_mono sub).trans_eq (by
    rw [measure_preimage_add,Real.volume_preimage_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp)])

end ComplexWeierstrass.Transfer

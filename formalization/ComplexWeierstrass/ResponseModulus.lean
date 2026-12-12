import ComplexWeierstrass.ResponseTube

/-! The two opposite rotations jointly control both transverse columns at every time scale. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open scoped ComplexConjugate

theorem col_conj (b l : ℝ) (V : PhaseTorus) (c : ℂ) (x : ℝ) :
    col b l V x (conj c) 1 = col b l V x c 1 ∧
    col b l V x (conj c) Complex.I = -col b l V x c Complex.I := by
  constructor
  · apply tsum_congr;intro j
    simp [colTerm,Conjugate.shift,← map_zpow₀]
  · unfold col
    rw [← tsum_neg]
    apply tsum_congr;intro j
    simp [colTerm,Conjugate.shift,← map_zpow₀]

def twisted (b l : ℝ) (V : PhaseTorus) (c : ℂ) (x : ℝ) :=
  ((τ:ℂ)*Complex.I)*join (planar b (l*‖c‖) (twist c V) x)

theorem both_twists (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1)
    (V : PhaseTorus) (x : ℝ) :
    twisted b l V c x = col b l V x c 1 - Complex.I*col b l V x c Complex.I ∧
    twisted b l V (conj c) x = col b l V x c 1 + Complex.I*col b l V x c Complex.I := by
  refine ⟨(recover hb hl hs hs' V x).symm,?_⟩
  have h := recover hb hl (c:=conj c) (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj]) V x
  simp only [columns,join_split,(col_conj b l V c x).1,(col_conj b l V c x).2,
    mul_neg,sub_neg_eq_add] at h
  exact h.symm

theorem two_norms (z w : ℂ) {R : ℝ} (h : ‖z-Complex.I*w‖ ≤ R)
    (h' : ‖z+Complex.I*w‖ ≤ R) : max ‖z‖ ‖w‖ ≤ R := by
  have ha := (norm_add_le ..).trans (add_le_add h' h)
  have hd := (norm_sub_le ..).trans (add_le_add h' h)
  rw [show z+Complex.I*w+(z-Complex.I*w) = 2*z by ring,norm_mul,Complex.norm_ofNat] at ha
  rw [show z+Complex.I*w-(z-Complex.I*w) = 2*(Complex.I*w) by ring,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_ofNat] at hd
  exact max_le (by linarith) (by linarith)

theorem columns_scale (hb : 1 < b) (hl : 0 < l) (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : PhaseTorus) (n : ℕ) (x y : ℝ), dist x y ≤ (b^n)⁻¹ →
      dist (columns b l V c x) (columns b l V c y) ≤ C*(l*‖c‖)^n := by
  obtain ⟨K,hK,H⟩ := uniform_scale_bound hb hs hs'
  have ht := tau_pos
  refine ⟨τ*(2*K),by positivity,?_⟩
  intro V n x y hxy
  rw [Real.dist_eq] at hxy
  have bound (z : ℂ) (hz : ‖z‖ = ‖c‖) :
      ‖twisted b l V z x - twisted b l V z y‖ ≤ τ*(2*K)*(l*‖c‖)^n := by
    let W := twist z V
    let f := planar b (l*‖c‖) W
    have hh : ‖f x - f y‖ ≤ K*(l*‖c‖)^n := max_le (H W n y x hxy) (H (offset W) n y x hxy)
    rw [twisted,twisted,hz,← mul_sub,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_of_nonneg ht.le,mul_assoc τ (2*K),mul_assoc (2:ℝ) K]
    exact mul_le_mul_of_nonneg_left ((join_bound (f x-f y)).trans
      (mul_le_mul_of_nonneg_left hh zero_le_two)) ht.le
  have h₁ := bound c rfl
  have h₂ := bound (conj c) (Complex.norm_conj c)
  rw [(both_twists hb hl hs hs' V x).1,(both_twists hb hl hs hs' V y).1,sub_sub_sub_comm,
    ← mul_sub] at h₁
  rw [(both_twists hb hl hs hs' V x).2,(both_twists hb hl hs hs' V y).2,add_sub_add_comm,
    ← mul_sub] at h₂
  rw [dist_eq_norm,Prod.norm_def]
  exact (max_le_max (split_bound (col b l V x c 1 - col b l V y c 1))
    (split_bound (col b l V x c Complex.I - col b l V y c Complex.I))).trans (two_norms _ _ h₁ h₂)

end ComplexWeierstrass.Response

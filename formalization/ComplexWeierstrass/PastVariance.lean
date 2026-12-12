import ComplexWeierstrass.PastHarmonics

/-! Uniform variance of every real projection of the past slope series.
Phases may be chosen separately for every summand. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass MeasureTheory Set Pair
open scoped ENNReal Topology

variable {b q : ℝ}

def slope (q : ℝ) (τ : ℕ → Angle) (z : group b) :=
  ∑' i : ℕ, q^(i+1) * form τ i z

theorem weights (hq : 0 < q) (hq' : q < 1) :
    Summable (fun i : ℕ => q^(i+1)) := by
  simpa only [pow_succ] using (summable_geometric_of_lt_one hq.le hq').mul_right q

theorem form_bound (τ : ℕ → Angle) (i : ℕ) (z : group b) : ‖form τ i z‖ ≤ 1 :=
  cos_bound _

theorem term_bound (hq : 0 < q) (τ : ℕ → Angle) (i : ℕ) (z : group b) :
    ‖q^(i+1)*form τ i z‖ ≤ q^(i+1) := by
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ q^(i+1))]
  exact mul_le_of_le_one_right (by positivity) (form_bound τ i z)

theorem slope_sum (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) (z : group b) :
    Summable (fun i : ℕ => q^(i+1) * form τ i z) :=
  (weights hq hq').of_norm_bounded (fun i => term_bound hq τ i z)

theorem slope_cont (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) :
    Continuous (slope (b:=b) q τ) :=
  continuous_tsum (fun i => continuous_const.mul (form_cont τ i))
    (weights hq hq') (term_bound hq τ)

theorem slope_bound (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) (z : group b) :
    |slope q τ z| ≤ q/(1-q) := by
  rw [← Real.norm_eq_abs]
  unfold slope
  refine ((norm_tsum_le_tsum_norm (slope_sum hq hq' τ z).norm).trans
    ((slope_sum hq hq' τ z).norm.tsum_le_tsum ?_ (weights hq hq'))).trans_eq ?_
  · exact fun i => term_bound hq τ i z
  · simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one hq.le hq']
    ring

theorem coefficient (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) {k : ℕ}
    {w : group b} (hw : coord w k + coord w k ≠ 0) :
    ∫ z, slope q τ z * form τ k z ∂law b = q^(k+1)/2 := by
  let f (i : ℕ) (z : group b) := q^(i+1)*form τ i z * form τ k z
  have hc (i : ℕ) : Continuous (f i) :=
    (continuous_const.mul (form_cont τ i)).mul (form_cont τ k)
  have he (z : group b) : slope q τ z * form τ k z = ∑' i, f i z := by
    unfold f slope
    rw [tsum_mul_right]
  have hi : Summable (fun i => ∫ z, ‖f i z‖ ∂law b) := by
    apply (weights hq hq').of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro i
    have hu (z : group b) : ‖f i z‖ ≤ q^(i+1) := by
      unfold f
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (form_bound τ k z)).trans (term_bound hq τ i z)
    exact (integral_mono (int (hc i).norm) (integrable_const _) hu).trans_eq (by simp)
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm (fun i => int (hc i)) hi,tsum_eq_single k]
  · simp only [f,mul_assoc,integral_const_mul,half τ hw]
    ring
  · intro j hj
    simp only [f,mul_assoc,integral_const_mul,orthogonal hb E hp τ hj,mul_zero]

theorem variance_at (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) {k : ℕ}
    {w : group b} (hw : coord w k + coord w k ≠ 0) (y : ℝ) :
    (q^(k+1))^2/2 ≤ ∫ z, (slope q τ z - y)^2 ∂law b := by
  let g (z : group b) := slope q τ z - y
  have hg : Continuous g := (slope_cont hq hq' τ).sub continuous_const
  have hf : Continuous (form (b:=b) τ k) := form_cont τ k
  have cross : ∫ z, g z * form τ k z ∂law b = q^(k+1)/2 := by
    simp only [g,sub_mul]
    rw [integral_sub,
      coefficient hb E hp hq hq' τ hw,integral_const_mul,zero_mean hb E hp,mul_zero,sub_zero]
    · exact int ((slope_cont hq hq' τ).mul hf)
    · exact int (continuous_const.mul hf)
  let r := q^(k+1)
  have comp : (∫ z, 2*r*(g z * form τ k z) - r^2*(form τ k z * form τ k z) ∂law b)
      ≤ ∫ z, (g z)^2 ∂law b := by
    apply integral_mono (int ((continuous_const.mul (hg.mul hf)).sub
      (continuous_const.mul (hf.mul hf)))) (int (hg.pow 2))
    intro z
    dsimp
    nlinarith [sq_nonneg (g z - r * form τ k z)]
  rw [integral_sub,integral_const_mul,integral_const_mul,
    cross,half τ hw] at comp
  · exact le_trans (by unfold r;exact le_of_eq (by ring)) comp
  · exact int (continuous_const.mul (hg.mul hf))
  · exact int (continuous_const.mul (hf.mul hf))

theorem variance (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) (y : ℝ) :
    (q^(E.P.natDegree+1))^2/2 ≤ ∫ z, (slope q τ z - y)^2 ∂law b := by
  obtain ⟨k,hk,w,hw⟩ := square_witness hb E hp
  refine le_trans ?_ (variance_at hb E hp hq hq' τ hw y)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  exact pow_le_pow_of_le_one hq.le hq'.le (Nat.add_le_add_right hk 1)

end ComplexWeierstrass.Past

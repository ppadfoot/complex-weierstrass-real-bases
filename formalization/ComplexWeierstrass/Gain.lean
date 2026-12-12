import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Strict entropy gain on the whole probability from collisions on
a submeasure. No conditional dimension of the residual is assumed.
The conclusion holds simultaneously for any finite partition satisfying
the same collision bound, in particular all translates of a grid. -/
noncomputable section
namespace ComplexWeierstrass
open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem cell_cost {p q : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p) (hp : p ≤ 1) (L : ℝ) :
    q * L - Real.exp L * q^2 - p ≤ -p * Real.log p := by
  have hn := hq.trans hpq
  have sign : Real.log p ≤ 0 := Real.log_nonpos hn hp
  rcases hq.eq_or_lt with h|h
  · rw [← h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn sign]
  have pos := h.trans_le hpq
  have H := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos L) h)
  rw [Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp] at H
  have K := Real.log_le_sub_one_of_pos (div_pos pos h)
  rw [Real.log_div pos.ne' h.ne'] at K
  have k := mul_le_mul_of_nonneg_right K h.le
  rw [sub_mul,sub_mul, div_mul_cancel₀ _ h.ne'] at k
  nlinarith only [k,mul_le_mul_of_nonneg_right H h.le,h,
    mul_le_mul_of_nonpos_right hpq sign]

def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) := ∑ i, -p i * Real.log (p i)

theorem entropy_submass {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, q i ≤ p i) (hp : ∑ i, p i = 1) (L : ℝ) :
    (∑ i, q i) * L - Real.exp L * (∑ i, q i ^ 2) - 1 ≤ entropy p := by
  have h (i : ι) : p i ≤ 1 := by
    rw [← hp]
    exact Finset.single_le_sum (f := p) (fun j _ => (hq j).trans (hpq j)) (Finset.mem_univ i)
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell_cost (hq i) (hpq i) (h i) L
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,hp] at e
  exact e

variable {W : Type*} [MeasurableSpace W]

/-- A collision bound in the mean gives an eventual pointwise bound
with any strictly smaller exponent. -/
theorem ae_collision (ω : Measure W) [IsFiniteMeasure ω] (C : ℕ → W → ℝ)
    (nn : ∀ n w, 0 ≤ C n w) (integ : ∀ n, Integrable (C n) ω)
    {A s u : ℝ} (hu : u < s)
    (est : ∀ n : ℕ, ∫ w, C n w ∂ω ≤ A * Real.exp (-(n:ℝ) * s)) :
    ∀ᵐ w ∂ω, ∀ᶠ n : ℕ in atTop, C n w ≤ Real.exp (-(n:ℝ) * u) := by
  let r := Real.exp (u - s)
  let bad (n : ℕ) := {w | Real.exp (-(n:ℝ)*u) ≤ C n w}
  have bd (n : ℕ) : ω (bad n) ≤ ENNReal.ofReal (A * r^n) := by
    have H := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (nn n))
      (integ n) (Real.exp (-(n:ℝ)*u))).trans (est n)
    have scale : Real.exp (-(n:ℝ)*u) * (A * r^n) = A * Real.exp (-(n:ℝ)*s) := by
      rw [mul_left_comm, show r^n = Real.exp (n*(u-s)) from (Real.exp_nat_mul _ _).symm,
        ← Real.exp_add]
      congr 2
      ring
    rw [← scale] at H
    have hm : ω.real (bad n) ≤ A*r^n := (mul_le_mul_iff_right₀ (Real.exp_pos _)).1 H
    exact (ENNReal.ofReal_toReal (measure_ne_top ω (bad n))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hm)
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hu)
  have ok : (∑' n, ω (bad n)) ≠ ⊤ := ne_top_of_le_ne_top
    (((summable_geometric_of_lt_one (Real.exp_pos _).le lt).mul_left A).tsum_ofReal_ne_top)
    (ENNReal.tsum_le_tsum bd)
  filter_upwards [ae_eventually_notMem ok] with w h
  filter_upwards [h] with n hn
  exact le_of_not_ge hn

/-- The submeasure need only retain mass m with t < m*s. This can
be achieved by an exhaustion. No density of the complement is needed. -/
theorem strict_gain (ω : Measure W) [IsFiniteMeasure ω] (C : ℕ → W → ℝ)
    (nn : ∀ n w, 0 ≤ C n w) (integ : ∀ n, Integrable (C n) ω)
    {A s m t : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (gap : t < m*s)
    (est : ∀ n : ℕ, ∫ w, C n w ∂ω ≤ A * Real.exp (-(n:ℝ) * s)) :
    ∃ d : ℝ, t < d ∧ ∀ᵐ w ∂ω, ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type} [Fintype ι] (p q : ι → ℝ), (∀ i, 0 ≤ q i) → (∀ i, q i ≤ p i) →
        (∑ i, p i) = 1 → m ≤ (∑ i, q i) → (∑ i, q i ^ 2) ≤ C n w →
        (n:ℝ)*d ≤ entropy p := by
  obtain ⟨u,hu,hs⟩ := exists_between ((div_lt_iff₀' hm).2 gap)
  have hmu := (div_lt_iff₀' hm).1 hu
  obtain ⟨d,hd,hd'⟩ := exists_between hmu
  have hu0 := (div_nonneg ht hm.le).trans hu.le
  refine ⟨d,hd,?_⟩
  filter_upwards [ae_collision ω C nn integ hs est] with w hw
  filter_upwards [hw, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 / (m*u-d)))] with n hn hn'
  intro ι _ p q hq hpq hp mass pair
  have pos := (div_le_iff₀ (sub_pos.mpr hd')).1 hn'
  have cost := (mul_le_mul_of_nonneg_left (pair.trans hn) (Real.exp_pos ((n:ℝ)*u)).le)
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at cost
  refine le_trans ?_ (entropy_submass hq hpq hp ((n:ℝ)*u))
  linarith only [pos,cost,mul_le_mul_of_nonneg_right mass (mul_nonneg (Nat.cast_nonneg n) hu0)]

end ComplexWeierstrass

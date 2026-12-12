import ComplexWeierstrass.ResponseGain
import ComplexWeierstrass.Decay

/-! Strict improvement of the collision exponent from any positive response exponent. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {a e r g B S : ℝ} {μ : Measure Plane} [IsFiniteMeasure μ]

open ProbabilityTheory Return
open scoped ProbabilityTheory

theorem gain_rates {t h : ℝ} (ht : t < 2) (hh : 0 < h) :
    ∃ δ e s : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ t < s ∧
      ∀ᶠ n : ℕ in atTop, ∀ (σ : Measure Columns) [IsFiniteMeasure σ]
        (κ : Kernel Columns Plane) [IsFiniteKernel κ] (ν : Measure Point) [IsProbabilityMeasure ν],
        σ univ ≤ 1 →
        (∀ D, σ (ball D (target δ n)) ≤ ENNReal.ofReal (target (δ*h) n)) →
        (∀ D, BallCap (κ D) (target 1 n) (target (t-e) n)) →
        (∀ D, StripCap (κ D) (2*target 1 n) (target (1-e) n)) →
        (ν.prod ((σ ⊗ₘ κ).prod directions)) (pairs (target 1 n)) ≤ ENNReal.ofReal (target s n) := by
  obtain ⟨δ,pδ,hδ⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr ht))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  obtain ⟨e,pe,he⟩ := exists_between (lt_min (mul_pos pδ hh) (by linarith : 0 < 2-δ-t))
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp he
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (by linarith : t < t-e+δ*h) (by linarith : t < 2-δ-e))
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp hs'
  refine ⟨δ,e,s,pδ,h₁,pe,hs,?_⟩
  have H := (Decay.goal s).div_const (by norm_num : (0:ℝ) < 2)
  have f := ((Decay.goal (t-e)).multiply (Decay.goal (δ*h))).lt H s₁
  have g := ((((Decay.goal 1).scale (by norm_num : (0:ℝ) < 4)).multiply
    (Decay.goal δ).inv).multiply (Decay.goal (1-e))).lt H (by linarith)
  filter_upwards [f,g] with n hn hm
  intro σ _ κ _ ν _ hσ hc hb hst
  have p (a : ℝ) : 0 < target a n := pow_pos (Real.exp_pos _) _
  refine (pair_bound (p 1) (p δ) (p _).le (p _).le hb hst hσ hc (p _).le ν).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv]
  linarith

end ComplexWeierstrass.Response

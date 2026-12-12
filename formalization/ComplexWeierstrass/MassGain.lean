import ComplexWeierstrass.LocalPairs

/-! A strict power gain for the ratio of fine to coarse ball masses of
the original series, assuming two single-scale bounds for rounded time. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h A B : ℝ}

theorem mass_gain (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (ht : 0 < t) (ht' : t < 2) (hh : 0 < h) (hA : 0 < A) (hB : 0 < B) :
    ∃ δ τ s : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ τ ∧ τ < t ∧ t < s ∧
    ∀ᶠ R : ℝ in atTop, ∀ (U : PhaseTorus) (n : ℕ),
      curvature (b*l)⁻¹ * b⁻¹^n ≤ R⁻¹/8 →
    ∀ a : ℝ → ℝ, Measurable a →
      (∀ x ∈ Icc (0:ℝ) 1, |x-a x| * speed (b*l)⁻¹ ≤ R⁻¹/8) →
    ∀ (μ σ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
      (κ : Kernel ℝ Plane) [IsFiniteKernel κ],
      μ.map (lifted b l U n a) = σ ⊗ₘ κ →
      σ univ ≤ 1 → (σ.prod σ).real (close (R^(-δ))) ≤ A*(R^(-δ))^h →
      (∀ x, bound (κ x) R (B*R^(-τ))) →
    ∀ (y : Plane) (d m M : ℝ), 0 < m →
      let q := (b*l)⁻¹
      let r := q^n * (R⁻¹/8)
      (Fibres.length.map (planar b l (phaseShift^[n] U))).real
        (closedBall y (d+2*(q^n * (speed q+1))+r)) ≤ M →
      1/2 ≤ (law b).real (favoured b l U n μ y d r m (1/2)) →
      m ≤ M * R^(-s) := by
  obtain ⟨δ,τ,v,K,hδ,hδ',hτ,hτ',hv,hK,H⟩ :=
    finite_gain hb hl hl' E hp ht.le ht' hh hA hB
  obtain ⟨s,hs,hs'⟩ := exists_between hv
  refine ⟨δ,τ,s,hδ,hδ',hτ,hτ'.resolve_right (fun k => ht.ne' k.2),hs,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hs')).eventually (eventually_ge_atTop (8*K))] with R hR hK'
  intro U n err a ma round μ σ _ _ κ _ law_eq mass time boxes y d m M hm q r coarse many
  have hp₀ := zero_lt_one.trans_le hR
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hr : 0 < r := by unfold r;positivity
  have hM := measureReal_nonneg.trans coarse
  have he := err.trans (by linarith [inv_le_one_of_one_le₀ hR] : R⁻¹/8 ≤ 1)
  have h₁ := coarse_fine hb hl hl' U n y he hr hm (by norm_num : (0:ℝ) < 1/2) coarse (μ:=μ)
  have h₂ := (mul_le_mul_of_nonneg_left many
    (by positivity : 0 ≤ (1/2:ℝ)^2*m)).trans h₁
  rw [show 4*r = (b*l)⁻¹^n * (R⁻¹/2) by unfold r q;ring] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (H U n R hR err a ma round μ σ κ law_eq mass time boxes) hM)
  have h₄ : 8*K*R^(-v) ≤ R^(-s) := by
    refine (mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hp₀.le (-v))).trans_eq ?_
    rw [← Real.rpow_add hp₀]
    congr 1
    ring
  exact le_trans (by linarith : m ≤ M*(8*K*R^(-v))) (mul_le_mul_of_nonneg_left h₄ hM)

end ComplexWeierstrass.Past

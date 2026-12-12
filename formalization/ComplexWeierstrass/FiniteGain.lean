import ComplexWeierstrass.ActualPairs

/-! A one-scale criterion for strict improvement of the close-pair exponent.
The constants and moment order are chosen before the phase and the scale. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Set Transfer Shear Noise
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h A B : ℝ}

theorem nearPairs_measurable (b l : ℝ) (W : Perturbation b l) (U : PhaseTorus) (n : ℕ) (r : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun z : W.Ω => (μ.prod μ).real
      (nearPairs (planar b l (phaseShift^[n] (U+W.act z))) r)) := by
  let V (z : W.Ω) := phaseShift^[n] (U+W.act z)
  have mv : Measurable V := (phaseShift.continuous.iterate n).measurable.comp
    (continuous_const.add W.cont).measurable
  have mf := Fibres.measurable_family b l mv
  have E : MeasurableSet {p : W.Ω × ℝ × ℝ | p.2 ∈ nearPairs (planar b l (V p.1)) r} :=
    ((measurable_fst.comp measurable_snd) measurableSet_Icc).inter
      (((measurable_snd.comp measurable_snd) measurableSet_Icc).inter
      (measurableSet_le ((mf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).dist
        (mf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) measurable_const))
  exact (measurable_measure_prodMk_left (ν:=μ.prod μ) E).ennreal_toReal

theorem finite_gain (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (W : Perturbation b l)
    (ht : 0 ≤ t) (ht' : t < 2) (hh : 0 < h) (hA : 0 < A) (hB : 0 < B) :
    ∃ δ τ s K : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ τ ∧ (τ < t ∨ (τ = 0 ∧ t = 0)) ∧
      t < s ∧ 0 < K ∧
    ∀ (U : PhaseTorus) (n : ℕ) (R : ℝ), 1 ≤ R →
      W.C * W.r^n ≤ R⁻¹/8 →
    ∀ a : ℝ → ℝ, Measurable a →
      (∀ x ∈ Icc (0:ℝ) 1, |x-a x| * W.D ≤ R⁻¹/8) →
    ∀ (μ σ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
      (κ : Kernel ℝ Plane) [IsFiniteKernel κ],
      μ.map (lifted b l U n a) = σ ⊗ₘ κ →
      σ univ ≤ 1 → (σ.prod σ).real (close (R^(-δ))) ≤ A*(R^(-δ))^h →
      (∀ x, bound (κ x) R (B*R^(-τ))) →
      (∫ z : W.Ω, (μ.prod μ).real (nearPairs (planar b l (phaseShift^[n] (U+W.act z)))
        ((b*l)⁻¹^n * (R⁻¹/2))) ∂W.ω) ≤ K * R^(-s) := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between ht'
  obtain ⟨p,_,C,hC,M⟩ := W.moment β hβ'
  obtain ⟨r⟩ := rates ht hβ hh p
  let K := Real.exp 1 * (cost B + C + A * cost B)
  have hK : 0 < K := by unfold K cost;positivity
  refine ⟨r.δ,r.τ,r.s,K,r.δpos,r.δsmall,r.τpos,r.τsmall,r.strict,hK,?_⟩
  intro U n R hR err a ma round μ σ _ _ κ _ he mass ha hf
  let Z := W.Z U
  have H := W.contZ U
  have hi := (collisions_integrable (ω:=W.ω) (σ ⊗ₘ κ) H.measurable R).const_mul (Real.exp 1)
  have H' := single_scale H hR r (ht.trans_lt hβ) hA hB hC (M U) mass ha hf
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    hi (ae_of_all _ fun z => ?_)).trans ?_
  · simpa only [he] using match_bound W hb hl hl' (zero_lt_one.trans_le hR) U n z ma err round μ
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left H' (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm

end ComplexWeierstrass.Past

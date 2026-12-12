import ComplexWeierstrass.ActualPairs

/-! A one-scale criterion for strict improvement of the close-pair exponent.
The constants and moment order are chosen before the phase and the scale. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Set Transfer Shear Noise
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h A B : ℝ}

theorem nearPairs_measurable (b l : ℝ) (U : PhaseTorus) (n : ℕ) (r : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun z : group b => (μ.prod μ).real
      (nearPairs (planar b l (phaseShift^[n] (U+z.val))) r)) := by
  let V (z : group b) := phaseShift^[n] (U+z.val)
  have mv : Measurable V := (phaseShift.continuous.iterate n).measurable.comp
    (continuous_const.add (continuous_subtype_val : Continuous (fun z : group b => z.val))).measurable
  have mf := Fibres.measurable_family b l mv
  have E : MeasurableSet {p : group b × ℝ × ℝ | p.2 ∈ nearPairs (planar b l (V p.1)) r} :=
    ((measurable_fst.comp measurable_snd) measurableSet_Icc).inter
      (((measurable_snd.comp measurable_snd) measurableSet_Icc).inter
      (measurableSet_le ((mf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).dist
        (mf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) measurable_const))
  exact (measurable_measure_prodMk_left (ν:=μ.prod μ) E).ennreal_toReal

theorem finite_gain (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (ht : 0 ≤ t) (ht' : t < 2) (hh : 0 < h) (hA : 0 < A) (hB : 0 < B) :
    ∃ δ τ s K : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ τ ∧ (τ < t ∨ (τ = 0 ∧ t = 0)) ∧
      t < s ∧ 0 < K ∧
    ∀ (U : PhaseTorus) (n : ℕ) (R : ℝ), 1 ≤ R →
      curvature (b*l)⁻¹ * b⁻¹^n ≤ R⁻¹/8 →
    ∀ a : ℝ → ℝ, Measurable a →
      (∀ x ∈ Icc (0:ℝ) 1, |x-a x| * speed (b*l)⁻¹ ≤ R⁻¹/8) →
    ∀ (μ σ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
      (κ : Kernel ℝ Plane) [IsFiniteKernel κ],
      μ.map (lifted b l U n a) = σ ⊗ₘ κ →
      σ univ ≤ 1 → (σ.prod σ).real (close (R^(-δ))) ≤ A*(R^(-δ))^h →
      (∀ x, bound (κ x) R (B*R^(-τ))) →
      (∫ z : group b, (μ.prod μ).real (nearPairs (planar b l (phaseShift^[n] (U+z.val)))
        ((b*l)⁻¹^n * (R⁻¹/2))) ∂law b) ≤ K * R^(-s) := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between ht'
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  let q := (b*l)⁻¹
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ h₀
  have hD := sub_pos.mpr hq'
  let D := 4*Real.pi*q/(1-q)
  let c := (2*Real.pi)^2 * (q^(E.P.natDegree+1))^2/2
  obtain ⟨p,_,C,hC,M⟩ := uniform_gaussian (law b) hq hq'
    (by unfold D;positivity : 0 ≤ D) (by unfold c;positivity : 0 < c) hβ'
  obtain ⟨r⟩ := rates ht hβ hh p
  let K := Real.exp 1 * (cost B + C + A * cost B)
  have hK : 0 < K := by unfold K cost;positivity
  refine ⟨r.δ,r.τ,r.s,K,r.δpos,r.δsmall,r.τpos,r.τsmall,r.strict,hK,?_⟩
  intro U n R hR err a ma round μ σ _ _ κ _ he mass ha hf
  let Z := vector b l U 0
  have H := past_branching hb hl hl' E hp U 0
  have hi := (collisions_integrable (ω:=law b) (σ ⊗ₘ κ) H.1.measurable R).const_mul (Real.exp 1)
  have H' := single_scale H.1 hR r (ht.trans_lt hβ) hA hB hC (M Z H) mass ha hf
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    hi (ae_of_all _ fun z => ?_)).trans ?_
  · simpa only [he] using match_bound hb hl hl' (zero_lt_one.trans_le hR) U n z ma err round μ
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left H' (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm

end ComplexWeierstrass.Past

import ComplexWeierstrass.Rescale

/-! The simultaneous ball and strip assertion for mixtures in §5.
Absolute continuity suffices. No uniform bound on the component
densities is required. The mixing representation is an input. -/
noncomputable section
namespace ComplexWeierstrass.Fibres
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer
open scoped ENNReal ProbabilityTheory Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Plane) [IsFiniteKernel κ] (γ : Kernel Y X) [IsMarkovKernel γ]

private theorem averaged_bound {ν : Kernel X Plane} {A : Set Plane} (mA : MeasurableSet A)
    {R : ℝ} (j : ℕ) (hR : 0 ≤ R) (H : ∀ x, ν x A ≤ (j:ℝ≥0∞)*ENNReal.ofReal R) (y : Y) :
    (ν ∘ₖ γ) y A ≤ ENNReal.ofReal (((j:ℝ)+1)*R) := by
  rw [Kernel.comp_apply' _ _ _ mA]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const,measure_univ,mul_one]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hR)

omit [IsFiniteKernel κ] [IsMarkovKernel γ] in
private theorem average_limits (ν : ℕ → Kernel X Plane)
    (mono : ∀ x, Monotone fun j => ν j x) (y : Y)
    (h : ∀ᵐ x ∂γ y, ∀ A, MeasurableSet A → (⨆ j, ν j x A) = κ x A)
    (A : Set Plane) (mA : MeasurableSet A) :
    (⨆ j, (ν j ∘ₖ γ) y A) = (κ ∘ₖ γ) y A := by
  simp only [Kernel.comp_apply' _ _ _ mA]
  rw [← lintegral_iSup (fun j => (ν j).measurable_coe mA) (fun _ _ hij x => mono x hij A)]
  exact lintegral_congr_ae (h.mono fun _ hx => hx A mA)

/-- The mixture is indexed by y. A configuration x determines the phase,
translation, and dilation. The same kernels approximate every conditional
law at once. The limit identity is asserted at the good parameters y. -/
theorem frostman_mixtures {b l s t : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : 0 ≤ s) (ht : 0 < t) (ht1 : t < 1)
    {V : X → PhaseTorus} {p : X → Plane} {r : X → ℝ}
    (mV : Measurable V) (mp : Measurable p) (mr : Measurable r) (hr : ∀ x, 1 ≤ r x) :
    ∃ (ν : ℕ → Kernel Y Plane) (B : ℕ → ℝ),
      (∀ j, 0 < B j) ∧ (∀ j y, ν j y ≤ (κ ∘ₖ γ) y) ∧
      (∀ y, Monotone fun j => ν j y) ∧
      (∀ j y, BallBound (ν j y) (B j) s ∧ StripBound (ν j y) (B j) t) ∧
      ∀ y d, (∀ᵐ x ∂γ y, κ x ≪ length.map (observedHeight b l V p r x) ∧
        (s=0 ∨ (s < d ∧ SmallBalls (imageLaw b l (V x) (Icc 0 1)) d))) →
        ∀ A, MeasurableSet A → (⨆ j, ν j y A) = (κ ∘ₖ γ) y A := by
  obtain ⟨D,B,mD,inc,pos,full,balls,strips⟩ := common_input hb hl hl' hs ht ht1 mV p hr
  obtain ⟨ν,le,mono,cap,lim⟩ :=
    lift_density length κ (measurable_height b l mV mp mr) D mD inc
  refine ⟨fun j => ν j ∘ₖ γ,fun j => ((j:ℝ)+1)*B j,?_,?_,?_,?_,?_⟩
  · intro j
    have := pos j
    positivity
  · intro j y
    apply Measure.le_intro
    intro A mA _
    rw [Kernel.comp_apply' _ _ _ mA,Kernel.comp_apply' _ _ _ mA]
    exact lintegral_mono fun x => le j x A
  · intro y i j hij
    apply Measure.le_intro
    intro A mA _
    rw [Kernel.comp_apply' _ _ _ mA,Kernel.comp_apply' _ _ _ mA]
    exact lintegral_mono fun x => mono x hij A
  · intro j y
    have := pos j
    constructor
    · intro z δ hδ hδ'
      rw [mul_assoc]
      exact averaged_bound γ measurableSet_ball j (by positivity) (fun x =>
        (cap j x _ measurableSet_ball).trans
          (mul_le_mul_right (balls j x z δ hδ hδ') _)) y
    · intro a c hunit z δ hδ hδ'
      rw [mul_assoc]
      have m := measurable_strip a c z δ
      exact averaged_bound γ m j (by positivity) (fun x =>
        (cap j x _ m).trans
          (mul_le_mul_right (strips j x a c hunit z δ hδ hδ') _)) y
  · intro y d h
    apply average_limits κ γ ν mono y
    exact h.mono fun x hx => lim x hx.1 (full x d hx.2)

end ComplexWeierstrass.Fibres

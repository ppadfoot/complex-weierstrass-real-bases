import ComplexWeierstrass.Retained
import ComplexWeierstrass.Gain

/-! Conversion from Gaussian pair mass to the collision sum of any
finite partition whose projected pieces have small diameter. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Noise
open scoped ENNReal Topology ProbabilityTheory

theorem test_lower {R : ℝ} (hR : 0 < R) (u : Plane) (x y : Point)
    (h : dist (project u x) (project u y) ≤ R⁻¹) :
    Real.exp (-1) ≤ test R u (x,y) := by
  let a := project u x
  let b := project u y
  have he : Noise.sq (a-b) ≤ R⁻¹^2+R⁻¹^2 := by
    change dist a b ≤ _ at h
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) h.1 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h.2 2
    rw [sq_abs] at h₁ h₂
    exact add_le_add h₁ h₂
  rw [test,probe,sub_zero,inv_inv,sq_smul,Real.exp_le_exp]
  change -1 ≤ -(R^2 * Noise.sq (a-b))/2
  have H := mul_le_mul_of_nonneg_left he (sq_nonneg R)
  rw [mul_add,inv_pow,mul_inv_cancel₀ (by positivity : R^2 ≠ 0)] at H
  linarith

variable {ι : Type} [Fintype ι] {ζ η : Measure Point} [IsFiniteMeasure ζ]
    [IsProbabilityMeasure η] {A : ι → Set Point}

theorem cell_bound (u : Plane) {R : ℝ} (hR : 0 < R) (ζ : Measure Point) [IsFiniteMeasure ζ]
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (h : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist (project u x) (project u y) ≤ R⁻¹) :
    ∑ i, ζ.real (A i)^2 ≤ Real.exp 1 * collisions ζ R u := by
  let E (i : ι) := A i ×ˢ A i
  have d : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    exact disjoint_left.mpr (fun _ hx hy => disjoint_left.mp (hd hij) hx.1 hy.1)
  have he : ∑ i, ζ.real (A i)^2 = (ζ.prod ζ).real (⋃ i, E i) := by
    rw [measureReal_iUnion_fintype (f:=E) d (fun i => (hm i).prod (hm i))]
    simp only [E,measureReal_prod_prod,pow_two]
  have sub : (⋃ i, E i) ⊆ {p | Real.exp (-1) ≤ test R u p} := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact test_lower hR u _ _ (h i _ hi.1 _ hi.2)
  have hi : Integrable (test R u) (ζ.prod ζ) :=
    integrable_test R measurable_const measurable_id
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p =>
    (test_pos R u p).le) hi (Real.exp (-1))
  rw [he]
  refine (measureReal_mono sub).trans ?_
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  simpa only [Real.exp_neg,collisions] using hh

theorem total_mass (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (full : ∀ᵐ z ∂ζ, z ∈ ⋃ i, A i) :
    ∑ i, ζ.real (A i) = ζ.real univ := by
  rw [← measureReal_iUnion_fintype (f:=A) hd hm,Measure.real_def,← Measure.restrict_apply_univ,
    Measure.restrict_eq_self_of_ae_mem full]
  rfl

def EntropyGain {X : Type*} [MeasurableSpace X] (ω : Measure X) (Z : X → Plane) (η : Measure Point) (t : ℝ) :=
  ∃ d : ℝ, t < d ∧ ∀ᵐ w ∂ω, ∀ᶠ n : ℕ in atTop,
    ∀ {ι : Type} [Fintype ι] (A : ι → Set Point),
      (∀ i, MeasurableSet (A i)) → (Pairwise fun i j => Disjoint (A i) (A j)) →
      (∀ᵐ z ∂η, z ∈ ⋃ i, A i) →
      (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist (project (Z w) x) (project (Z w) y) ≤ ((2:ℝ)^n)⁻¹) →
      n*(d * Real.log 2) ≤ entropy (fun i => η.real (A i))

end ComplexWeierstrass.Shear

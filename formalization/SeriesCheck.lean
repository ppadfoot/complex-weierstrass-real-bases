import ComplexWeierstrass
/-! A direct comparison with the two results as printed. The series, graphs,
normalized length and exact-dimensionality test are written out here.
Only the box dimension predicate is shared with the project statements. -/
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
noncomputable section
namespace SeriesCheck

def W (b a : ℝ) (θ : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, (((b^(-a))^n : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (b^n*x + θ n) : ℝ) : ℂ) * Complex.I)

def W₁ (b a : ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, (((b^(-a))^(n+1) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (b^(n+1)*x) : ℝ) : ℂ) * Complex.I)

def statement {X : Type*} [MetricSpace X] [MeasurableSpace X] (f : ℝ → X) (E : Set ℝ) (d : ℝ) :=
  dimH (f '' E) = ENNReal.ofReal d ∧ ComplexWeierstrass.BoxDimension (f '' E) d ∧
  let μ := ((volume E)⁻¹ • volume.restrict E).map f
  ∀ᵐ z ∂μ, Tendsto (fun r : ℝ => Real.log (μ (ball z r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 d)

theorem checkA (b a : ℝ) (hb : 1 < b) (ha : 0 < a) (θ : ℕ → ℝ) (E : Set ℝ)
    (hE : Bornology.IsBounded E) (me : NullMeasurableSet E volume) (p : volume E ≠ 0) :
    (a ≤ 1 → ∀ g : ℝ → ℂ, LocallyLipschitz g →
      statement (fun x => W b a θ x + g x) E (min 2 (1/a)) ∧
      statement (fun x => (x,W b a θ x + g x)) E (min (3-2*a) (1/a))) ∧
    (1 < a → statement (W b a θ) E 1 ∧ statement (fun x => (x,W b a θ x)) E 1) := by
  have eq : W b a θ = ComplexWeierstrass.curve b a θ :=
    funext fun x => (ComplexWeierstrass.curve_eq_tsum hb ha θ x).symm
  rw [eq]
  exact ComplexWeierstrass.theoremA b a hb ha θ E hE me p

theorem checkB (b a : ℝ) (hb : 1 < b) (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ ComplexWeierstrass.BoxDimension E (1-a) ∧
      dimH (W₁ b a '' E) = ENNReal.ofReal (2-2*a) ∧
      ComplexWeierstrass.BoxDimension (W₁ b a '' E) (2-2*a) ∧
      dimH ((fun x => (x,W₁ b a x)) '' E) = ENNReal.ofReal (2-2*a) ∧
      ComplexWeierstrass.BoxDimension ((fun x => (x,W₁ b a x)) '' E) (2-2*a) := by
  have eq : W₁ b a = ComplexWeierstrass.plusCurve b a := by
    funext x
    rw [ComplexWeierstrass.plusCurve_eq_tsum hb ha x]
    simp only [W₁,ComplexWeierstrass.summand, Pi.zero_apply, add_zero]
  rw [eq]
  exact ComplexWeierstrass.theoremB b a hb ha ha'

#print axioms checkA
#print axioms checkB

end SeriesCheck

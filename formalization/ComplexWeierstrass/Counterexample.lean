import ComplexWeierstrass.Main

/-! One compact set at the quarter exponent violates the two proposed dimension
formulas and has an image of empty interior. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric
open scoped ENNReal

theorem quarter_counterexample {b : ℝ} (hb : 1 < b) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (3/4) ∧ BoxDimension E (3/4) ∧
      dimH (plusCurve b (1/4) '' E) = ENNReal.ofReal (3/2) ∧
      BoxDimension (plusCurve b (1/4) '' E) (3/2) ∧
      dimH (spaceGraph (plusCurve b (1/4)) E) = ENNReal.ofReal (3/2) ∧
      BoxDimension (spaceGraph (plusCurve b (1/4)) E) (3/2) ∧
      interior (plusCurve b (1/4) '' E) = ∅ ∧
      2*(1/4:ℝ) < (dimH E).toReal ∧
      (dimH (plusCurve b (1/4) '' E)).toReal < min 2 ((dimH E).toReal / (1/4)) ∧
      (dimH (spaceGraph (plusCurve b (1/4)) E)).toReal <
        min ((dimH E).toReal / (1/4)) ((dimH E).toReal+2-2*(1/4)) := by
  obtain ⟨E,k,sub,hE,hE',hF,hF',hG,hG'⟩ :=
    theoremB b (1/4) hb (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num] at hE hE'
  rw [show (2:ℝ)-2*(1/4) = 3/2 by norm_num] at hF hF' hG hG'
  refine ⟨E,k,sub,hE,hE',hF,hF',hG,hG',?_,?_⟩
  · by_contra h
    have H := Real.dimH_of_nonempty_interior (nonempty_iff_ne_empty.mpr h)
    rw [Complex.finrank_real_complex,hF] at H
    have eq := congrArg ENNReal.toReal H
    rw [ENNReal.toReal_ofReal (by norm_num)] at eq
    norm_num at eq
  · rw [hE,hF,hG,ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
    norm_num [lt_min_iff]

end ComplexWeierstrass

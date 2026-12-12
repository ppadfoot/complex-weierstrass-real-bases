import ComplexWeierstrass.NonunitDimension
import Mathlib.Algebra.Polynomial.Reverse

/-! All rational bases, all transcendental bases and more generally all
bases whose reciprocal is not an algebraic integer. -/
noncomputable section
namespace ComplexWeierstrass
open Weierstrass MeasureTheory Set Metric Filter Transfer
open scoped ENNReal NNReal Topology

theorem integral_inverse_of_p_one {b : ℝ} (hb : 1 < b) (E : PrimitiveEquation b)
    (hp : E.p = 1) : IsIntegral ℤ b⁻¹ := by
  let _ := invertibleOfNonzero (zero_lt_one.trans hb).ne'
  have hc : E.P.coeff 0 = 1 := by rw [← E.constant,hp];norm_num
  refine ⟨E.P.reverse,?_,?_⟩
  · rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr E.constant_pos.ne'),hc]
  · rw [← invOf_eq_inv,Polynomial.eval₂_reverse_eq_zero_iff]
    exact E.root

theorem rational_inverse_not_integral {b : ℚ} (hb : 1 < b) :
    ¬ IsIntegral ℤ ((b:ℝ)⁻¹) := by
  intro hi
  have hr : IsIntegral ℤ (b⁻¹) := IsIntegral.tower_bot
    (B:=ℝ) (show Function.Injective (algebraMap ℚ ℝ) from Rat.cast_injective)
    (by simpa using hi)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  have h : (z:ℚ) = b⁻¹ := hz
  have h₁ : 0 < (z:ℚ) := h.symm ▸ inv_pos.mpr (zero_lt_one.trans hb)
  have h₂ : (z:ℚ) < 1 := h.symm ▸ inv_lt_one_of_one_lt₀ hb
  have : 0 < z := by exact_mod_cast h₁
  have : z < 1 := by exact_mod_cast h₂
  omega

theorem graph_nonunit {b α : ℝ} (hb : 1 < b) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (ha : 0 < α) (ha1 : α < 1) (θ : ℕ → ℝ) :
    IntervalInput (track (curve b α θ)) (min (3-2*α) (1/α)) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  have he : 1+(1-α)*min 2 (1/α) = min (3-2*α) (1/α) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr ha1.le),add_min]
    congr 1
    · ring
    · field_simp
      ring
  rw [← he]
  apply stationary_transfer hb ha ha1 (by positivity) _ θ
  apply of_ergodic hb
  intro P _ erg inv
  exact (Return.height_test hb hl hl' erg inv).mpr
    (Past.nonunit_exponent hb ha ha1 E hp erg inv).ge

theorem graph_of_inverse {b α : ℝ} (hb : 1 < b) (hi : ¬ IsIntegral ℤ b⁻¹)
    (ha : 0 < α) (ha1 : α < 1) (θ : ℕ → ℝ) :
    IntervalInput (track (curve b α θ)) (min (3-2*α) (1/α)) := by
  by_cases alg : IsAlgebraic ℤ b
  · obtain ⟨E⟩ := primitiveEquation_nonempty (zero_lt_one.trans hb).ne' alg
    have H : 0 < (E.p : ℤ) := E.constant.symm ▸ E.constant_pos
    have h : E.p ≠ 1 := fun e => hi (integral_inverse_of_p_one hb E e)
    exact graph_nonunit hb E (by omega) ha ha1 θ
  · exact graph_transcendental hb alg ha ha1 θ

def ReciprocalGraphInput : Prop :=
  ∀ b α : ℝ, 1 < b → IsIntegral ℤ b⁻¹ → 0 < α → α < 1 → ∀ θ : ℕ → ℝ,
    IntervalInput (track (curve b α θ)) (min (3-2*α) (1/α))

theorem both_iff_reciprocal : TheoremA ∧ TheoremB ↔ ReciprocalGraphInput := by
  rw [both_iff_rough_graph]
  refine ⟨fun h b a hb _ => h b a hb,?_⟩
  intro h b a hb ha ha1 θ
  by_cases hi : IsIntegral ℤ b⁻¹
  · exact h b a hb hi ha ha1 θ
  · exact graph_of_inverse hb hi ha ha1 θ


theorem theoremA_of_inverse {b a : ℝ} (hb : 1 < b) (ht : ¬ IsIntegral ℤ b⁻¹)
    (ha : 0 < a) (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1) := by
  refine ⟨?_,fun h => smooth_dimensions hb h θ hE hp⟩
  intro ha1 g hg
  rcases ha1.eq_or_lt with rfl|h
  · have H := critical_dimensions hb θ hg hE hp
    norm_num at H ⊢
    exact H
  · exact rough_of_unperturbed_graph hb ha h θ hE hp
      ((graph_of_inverse hb ht ha h θ).restrict
        (continuous_id.prodMk (continuous_curve hb ha θ)) hE hp) hg

theorem theoremB_of_inverse {b a : ℝ} (hb : 1 < b) (ht : ¬ IsIntegral ℤ b⁻¹)
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a) := by
  have h1 : a < 1 := by linarith
  obtain ⟨C,hC,hh⟩ := plus_holder hb ha h1
  have hp : volume (Icc (0:ℝ) 1) ≠ 0 := by simp
  have h := (theoremA_of_inverse hb ht ha 0 (isBounded_Icc _ _) hp).1 h1.le _
    firstWave_lipschitz.neg
  have he : min (3-2*a) (1/a) = 3-2*a :=
    min_eq_left ((le_div_iff₀ ha).mpr (by
      nlinarith [mul_pos (show 0 < 1-2*a by linarith) (show 0 < 1-a by linarith)]))
  rw [he] at h
  exact compact_section ha h1 hC
    ((continuous_curve hb ha 0).sub firstWave_lipschitz.continuous) hh h.2.2.2.smallBalls

theorem theoremA_rational {b : ℚ} {a : ℝ} (hb : 1 < b)
    (ha : 0 < a) (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1) :=
  theoremA_of_inverse (by exact_mod_cast hb) (rational_inverse_not_integral hb) ha θ hE hp

theorem theoremB_rational {b : ℚ} {a : ℝ} (hb : 1 < b)
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a) :=
  theoremB_of_inverse (by exact_mod_cast hb) (rational_inverse_not_integral hb) ha ha'

end ComplexWeierstrass

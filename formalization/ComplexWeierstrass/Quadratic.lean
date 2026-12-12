import ComplexWeierstrass.DegreeBound
import Mathlib.NumberTheory.Real.GoldenRatio

/-! A sharper domain of validity of both statements, and the precise residual graph input. -/
noncomputable section
namespace ComplexWeierstrass
open Weierstrass MeasureTheory Set Metric Filter Transfer Conjugate
open scoped ENNReal NNReal Topology

def Covered (b a : ℝ) : Prop :=
  ¬ IsIntegral ℤ b⁻¹ ∨ Fast b (b^(-a)) ∨ LowDegree b a ∨ Quadratic b

theorem Covered.graph {b a : ℝ} (H : Covered b a) (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (θ : ℕ → ℝ) : IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a)) := by
  by_cases hi : IsIntegral ℤ b⁻¹
  · apply graph_fast hb ha ha' _ θ
    rcases H with h|h|h|h
    · exact (h hi).elim
    · exact h
    · exact fast_of_low hb hi ha' h
    · exact fast_of_low hb hi ha' (h.low ha ha')
  · exact graph_of_inverse hb hi ha ha' θ

def SlowGraphInput : Prop :=
  ∀ b a : ℝ, 1 < b → IsIntegral ℤ b⁻¹ → 0 < a → a < 1 →
    (∀ c : ℂ, 0 < ‖c‖ → ‖c‖ < 1 → complexPhaseGroup c = phaseGroup b →
      1 ≤ b*b^(-a)*‖c‖) → ∀ θ : ℕ → ℝ,
      IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a))

theorem both_iff_slow : TheoremA ∧ TheoremB ↔ SlowGraphInput := by
  rw [both_iff_reciprocal]
  refine ⟨fun h b a hb hi ha ha' _ => h b a hb hi ha ha',?_⟩
  intro h b a hb hi ha ha' θ
  by_cases hf : Fast b (b^(-a))
  · exact graph_fast hb ha ha' hf θ
  exact h b a hb hi ha ha' (fun c hc _ eq => le_of_not_gt fun hs => hf ⟨c,hc,hs,eq⟩) θ

theorem theoremA_covered {b a : ℝ} (hb : 1 < b) (ht : Covered b a)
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
      ((ht.graph hb ha h θ).restrict
        (continuous_id.prodMk (continuous_curve hb ha θ)) hE hp) hg

theorem theoremB_covered {b a : ℝ} (hb : 1 < b) (ht : Covered b a)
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
  have h := (theoremA_covered hb ht ha 0 (isBounded_Icc _ _) hp).1 h1.le _
    firstWave_lipschitz.neg
  have he : min (3-2*a) (1/a) = 3-2*a :=
    min_eq_left ((le_div_iff₀ ha).mpr (by
      nlinarith [mul_pos (show 0 < 1-2*a by linarith) (show 0 < 1-a by linarith)]))
  rw [he] at h
  exact compact_section ha h1 hC
    ((continuous_curve hb ha 0).sub firstWave_lipschitz.continuous) hh h.2.2.2.smallBalls

theorem golden_quadratic : Quadratic Real.goldenRatio := by
  open Polynomial in
    refine ⟨X^2-X-1,?_,?_,?_⟩
  · intro h
    have H := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp [Polynomial.coeff_X_pow] at H
  · simp [Real.goldenRatio_sq]
  · refine (Polynomial.natDegree_sub_le ..).trans (max_le
      ((Polynomial.natDegree_sub_le ..).trans ?_) ?_) <;> simp

theorem theoremA_quadratic {b a : ℝ} (hb : 1 < b) (ht : Quadratic b)
    (ha : 0 < a) (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1) :=
  theoremA_covered hb (.inr (.inr (.inr ht))) ha θ hE hp

theorem theoremA_golden {a : ℝ}
    (ha : 0 < a) (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve Real.goldenRatio a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve Real.goldenRatio a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve Real.goldenRatio a θ) E 1 ∧ Dimensions (track (curve Real.goldenRatio a θ)) E 1) :=
  theoremA_quadratic Real.one_lt_goldenRatio golden_quadratic ha θ hE hp

theorem theoremB_quadratic {b a : ℝ} (hb : 1 < b) (ht : Quadratic b)
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a) :=
  theoremB_covered hb (.inr (.inr (.inr ht))) ha ha'

theorem theoremB_golden {a : ℝ}
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve Real.goldenRatio a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve Real.goldenRatio a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve Real.goldenRatio a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve Real.goldenRatio a) E) (2-2*a) :=
  theoremB_quadratic Real.one_lt_goldenRatio golden_quadratic ha ha'

end ComplexWeierstrass

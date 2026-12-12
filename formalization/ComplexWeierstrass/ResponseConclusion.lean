import ComplexWeierstrass.ResponseRange

/-! The two original statements with one common countable set of candidate exceptions.
Each vertical section of the exceptional set is finite. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass MeasureTheory Set Metric Transfer
open scoped ENNReal NNReal Topology

def ResultA (b a : ℝ) : Prop :=
  ∀ (θ : ℕ → ℝ) (E : Set ℝ),
    Bornology.IsBounded E → NullMeasurableSet E volume → volume E ≠ 0 →
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1)

def ResultB (b a : ℝ) : Prop :=
  a < 1/2 →
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a)

theorem at_parameter {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (skip : a ∉ exceptional b) :
    ResultA b a ∧ ResultB b a := by
  rcases lt_or_ge a 1 with h|h
  · have H : Verified b a := by_contra fun no => skip ⟨ha,h,no⟩
    exact ⟨fun θ _ hE _ hp => theoremA_verified hb H ha θ hE hp,theoremB_verified hb H ha⟩
  refine ⟨fun θ E hE _ hp => ⟨?_,fun h₁ => smooth_dimensions hb h₁ θ hE hp⟩,
    fun h' => (by linarith : False).elim⟩
  intro h₁ g hg
  have he := le_antisymm h₁ h
  subst a
  have u := critical_dimensions hb θ hg hE hp
  norm_num at u ⊢
  exact u

theorem finite_per_base (b : ℝ) (hb : 1 < b) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ a : ℝ, 0 < a → a ∉ S → ResultA b a ∧ ResultB b a :=
  ⟨exceptional b,finite_exceptional hb,fun _ ha => at_parameter hb ha⟩

theorem both_outside_countable :
    ∃ S : Set (ℝ × ℝ), S.Countable ∧
      (∀ b : ℝ, {a : ℝ | (b,a) ∈ S}.Finite) ∧
      ∀ b a : ℝ, 1 < b → 0 < a → (b,a) ∉ S → ResultA b a ∧ ResultB b a := by
  refine ⟨exceptions,countable_exceptions,?_,fun _ _ hb ha h =>
    at_parameter hb ha (fun e => h ⟨hb,e⟩)⟩
  intro b
  by_cases hb : 1 < b
  · exact (finite_exceptional hb).subset fun _ h => h.2
  · exact Set.finite_empty.subset fun _ h => (hb h.1).elim

theorem statements_iff : TheoremA ∧ TheoremB ↔
    ∀ b a : ℝ, 1 < b → 0 < a → ResultA b a ∧ ResultB b a := by
  exact ⟨fun h b a hb ha => ⟨h.1 b a hb ha,h.2 b a hb ha⟩,
    fun h => ⟨fun b a hb ha => (h b a hb ha).1,fun b a hb ha => (h b a hb ha).2⟩⟩

end ComplexWeierstrass.Response

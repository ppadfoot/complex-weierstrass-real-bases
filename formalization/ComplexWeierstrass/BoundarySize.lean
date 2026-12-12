import ComplexWeierstrass.BoundaryBand
import ComplexWeierstrass.BoundaryDrift

/-! A two-coordinate variance estimate uniform over every invariant phase law. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open CriticalRay
local instance (B : ℂ) : MeasurableSpace (complexPhaseGroup B) := borel _
local instance (B : ℂ) : BorelSpace (complexPhaseGroup B) := ⟨rfl⟩

def goodBox (C : ℝ) (s : Finset ℤ) (w : ℤ → ℝ) :=
  {V | C⁻¹ < |2*(block s w V).re / sigma s w| ∧ |2*(block s w V).re / sigma s w| < C ∧
       |2*(block s w V).im / sigma s w| < C}

theorem measurable_goodBox (C : ℝ) (s : Finset ℤ) (w : ℤ → ℝ) :
    MeasurableSet (goodBox C s w) := by
  have H := (continuous_block s w).measurable
  have mr : Measurable (fun V => |2*(block s w V).re / sigma s w|) := by fun_prop
  have mi : Measurable (fun V => |2*(block s w V).im / sigma s w|) := by fun_prop
  exact (measurableSet_lt measurable_const mr).inter
    ((measurableSet_lt mr measurable_const).inter (measurableSet_lt mi measurable_const))

theorem offset_block (s : Finset ℤ) (w : ℤ → ℝ) (V : PhaseTorus) :
    (block s w (offset V)).re = (block s w V).im := by
  simp only [block,Complex.re_sum,Complex.im_sum,offset_wave,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg]

theorem good_mass {ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ (s : Finset ℤ) (w : ℤ → ℝ), N ≤ s.card →
      (∀ j ∈ s, |w j| ≤ 1) → (1/2:ℝ)*s.card ≤ ∑ j : s, (w j)^2 →
      ∀ (P : Measure PhaseTorus) [IsProbabilityMeasure P], FlowInvariant b P →
        1-ε ≤ P.real (goodBox C s w) := by
  let G := complexPhaseGroup (b : ℂ)
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let ν := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  let : IsProbabilityMeasure ν := ⟨by
    simpa [ν] using Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  have hb' : 1 < ‖(b : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hb)]; exact hb
  obtain ⟨C,pC,N,hN⟩ := normalized_band hb' ν (by norm_num : (0:ℝ) < 1/2) (half_pos hε)
  refine ⟨C,pC,N,?_⟩
  intro s w n hw en P _ inv
  let bad (V : PhaseTorus) := {z : G | |driftBlock b V s w z / sigma s w| ≤ C⁻¹ ∨
    C ≤ |driftBlock b V s w z / sigma s w|}
  have small (V : PhaseTorus) : ν.real (bad V) < ε/2 := hN s w V n hw en
  have m := measurable_goodBox C s w
  have hh (V : PhaseTorus) : ν {z | V+z.val ∈ (goodBox C s w)ᶜ} ≤ ENNReal.ofReal ε := by
    have low := (measureReal_union_le (μ:=ν) (bad V) (bad (offset V))).trans
      (by linarith [small V,small (offset V)] : _ ≤ ε)
    refine (measure_mono ?_).trans ((ENNReal.ofReal_toReal
      (measure_ne_top ν (bad V ∪ bad (offset V)))).symm.trans_le (ENNReal.ofReal_le_ofReal low))
    intro z hz
    by_contra no
    apply hz
    have h₁ : ¬ (|driftBlock b V s w z / sigma s w| ≤ C⁻¹ ∨
        C ≤ |driftBlock b V s w z / sigma s w|) := fun h => no (Or.inl h)
    have h₂ : ¬ C ≤ |driftBlock b (offset V) s w z / sigma s w| :=
      fun h => no (Or.inr (Or.inr h))
    have eq : offset V + z.val = offset (V+z.val) := by
      funext j;simp only [offset,Pi.add_apply];abel
    rw [twice_real_block] at h₁
    rw [twice_real_block,eq,offset_block] at h₂
    exact ⟨lt_of_not_ge (not_or.mp h₁).1,lt_of_not_ge (not_or.mp h₁).2,lt_of_not_ge h₂⟩
  have H : P.real (goodBox C s w)ᶜ ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (average_on_group P inv ν _ m.compl hh)).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  rw [probReal_compl_eq_one_sub m] at H
  linarith

end ComplexWeierstrass.Boundary

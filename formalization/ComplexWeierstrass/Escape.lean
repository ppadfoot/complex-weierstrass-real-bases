import Weierstrass.CirclePhaseStatement

/-! Anti-concentration in the complex critical blocks, uniformly over
all phase laws invariant under the real frequency flow. -/
noncomputable section
namespace ComplexWeierstrass
open Weierstrass Weierstrass.CriticalRay MeasureTheory Set
open scoped ENNReal

local instance (B : ℂ) : MeasurableSpace (complexPhaseGroup B) := borel _
local instance (B : ℂ) : BorelSpace (complexPhaseGroup B) := ⟨rfl⟩

def FlowInvariant (b : ℝ) (P : Measure PhaseTorus) : Prop :=
  ∀ z ∈ phaseGroup b, MeasurePreserving (fun V : PhaseTorus => V + z) P P

def wave (θ : AddCircle (1 : ℝ)) : ℂ := (AddCircle.toCircle θ : ℂ)

theorem continuous_wave : Continuous wave :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

def block (s : Finset ℤ) (w : ℤ → ℝ) (V : PhaseTorus) : ℂ :=
  ∑ j : s, (w j : ℂ) * wave (V j)

theorem continuous_block (s : Finset ℤ) (w : ℤ → ℝ) : Continuous (block s w) :=
  continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (continuous_wave.comp (continuous_apply (j : ℤ))))

theorem twice_real_block (b : ℝ) (s : Finset ℤ) (w : ℤ → ℝ) (V : PhaseTorus)
    (z : complexPhaseGroup b) :
    driftBlock b V s w z = 2 * (block s w (V+z.val)).re := by
  simp only [driftBlock, block, Complex.re_sum, Finset.mul_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero, wave,angleCos]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem average_on_group {b : ℝ} (P : Measure PhaseTorus) [IsProbabilityMeasure P]
    (inv : FlowInvariant b P) (ν : Measure (complexPhaseGroup b)) [IsProbabilityMeasure ν]
    (E : Set PhaseTorus) (hE : MeasurableSet E) {c : ℝ≥0∞}
    (bd : ∀ V : PhaseTorus, ν {z | V + z.val ∈ E} ≤ c) :
    P E ≤ c := by
  let A := {p : PhaseTorus × complexPhaseGroup b | p.1 + p.2.val ∈ E}
  have hm : MeasurableSet A := (measurable_fst.add ((show Continuous (fun z : complexPhaseGroup b => z.val) from continuous_subtype_val).measurable.comp measurable_snd)) hE
  have H (z : complexPhaseGroup b) : P ((fun V => (V,z)) ⁻¹' A) = P E :=
    (inv z.val (by rw [← complexPhaseGroup_ofReal]; exact z.property)).measure_preimage hE.nullMeasurableSet
  have eq : P.prod ν A = P E := by
    rw [Measure.prod_apply_symm hm]
    simp_rw [H]
    simp
  rw [← eq,Measure.prod_apply hm]
  exact (lintegral_mono bd).trans_eq (by simp)

/-- The only limit input needed in §§10 and 12. The block, its real
weights, the law and the centre may all depend on the block length. -/
theorem critical_escape {b η ε : ℝ} (hb : 1 < b) (hη : 0 < η) (M : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (s : Finset ℤ) (w : ℤ → ℝ), N ≤ s.card →
      (∀ j ∈ s, |w j| ≤ 1) → η*s.card ≤ ∑ j : s, (w j)^2 →
      ∀ (P : Measure PhaseTorus) [IsProbabilityMeasure P], FlowInvariant b P →
        ∀ c : ℂ, P.real {V | ‖block s w V - c‖ ≤ M} < ε := by
  let H := complexPhaseGroup (b : ℂ)
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  let ν := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
  let : IsProbabilityMeasure ν := ⟨by
    simpa [ν] using Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))⟩
  have hb' : 1 < ‖(b : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hb)]; exact hb
  obtain ⟨N,hN⟩ := critical_drift_anticoncentration hb' ν hη (2*M) (half_pos hε)
  refine ⟨N,?_⟩
  intro s w hcard hs hw P _ inv c
  let E := {V | ‖block s w V - c‖ ≤ M}
  have me : MeasurableSet E :=
    measurableSet_le ((continuous_block s w).sub continuous_const).norm.measurable measurable_const
  have bd (V : PhaseTorus) : ν {z | V + z.val ∈ E} ≤ ENNReal.ofReal (ε/2) := by
    have q := hN s w V (2*c.re) hcard hs hw
    let B := {z : H | |driftBlock b V s w z - 2*c.re| ≤ 2*M}
    have le : ν B ≤ ENNReal.ofReal (ε/2) :=
      (ENNReal.ofReal_toReal (measure_ne_top ν B)).symm.trans_le (ENNReal.ofReal_le_ofReal q.le)
    refine (measure_mono ?_).trans le
    intro z hz
    change ‖block s w (V + z.val) - c‖ ≤ M at hz
    change |driftBlock b V s w z - 2*c.re| ≤ 2*M
    rw [twice_real_block,← mul_sub,← Complex.sub_re,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hz) (by norm_num)
  have he := average_on_group P inv ν E me bd
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at h
  exact h.trans_lt (half_lt_self hε)

end ComplexWeierstrass

import ComplexWeierstrass.PastFourier
import ComplexWeierstrass.NoiseMoment

/-! The Fourier moment required by the past perturbation argument. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Noise
open scoped ENNReal Topology

variable {b l ρ : ℝ}

theorem past_branching (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (V : PhaseTorus) (x : ℝ) :
    let q := (b*l)⁻¹
    branching (law b) q (4*Real.pi*q/(1-q)) ((2*Real.pi)^2 * (q^(E.P.natDegree+1))^2/2)
      (vector b l V x) := by
  intro q
  have hb' := (zero_lt_one.trans hb).ne'
  constructor
  · have eq : fibre hb' l V x 0 0 = vector b l V x := by
      funext z
      have he : delay hb' 0 z = z := by
        apply Subtype.ext;funext j
        change z.val (j+(↑(0:ℕ):ℤ)) = z.val j
        simp
      rw [fibre,he,zero_add]
    rw [← eq]
    exact (spread_fibre hb hl hl' E hp V x 0 0).continuous
  · intro k
    exact ⟨delay hb' k,delay_cont hb' k,spread_fibre hb hl hl' E hp V x k⟩

/-- For every real base with a primitive equation of absolute constant
coefficient at least two, every phase, every observation time and every
positive exponent, some finite moment satisfies the desired power bound. -/
theorem derivative_moment (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (V : PhaseTorus) (x : ℝ)
    (hρ : 0 < ρ) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ u : Plane,
      ∫ v in box u R, ‖spectrum (law b) (vector b l V x) v‖^p ≤ C * R^ρ := by
  have h := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq := inv_pos.mpr (zero_lt_one.trans h)
  have hq' := inv_lt_one_of_one_lt₀ h
  have hd := sub_pos.mpr hq'
  exact moment (past_branching hb hl hl' E hp V x) hq hq' (by positivity) (by positivity) hρ

end ComplexWeierstrass.Past

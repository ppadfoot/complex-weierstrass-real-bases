import ComplexWeierstrass.ConjugateTaylor
import ComplexWeierstrass.ConjugateGroup

/-! The strict inequality b λ |c| < 1 gives the full perturbation estimate. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

def Fast (b l : ℝ) : Prop :=
  ∃ c : ℂ, 0 < ‖c‖ ∧ b*l*‖c‖ < 1 ∧ complexPhaseGroup c = phaseGroup b

theorem perturbation (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (H : Fast b l) : Nonempty (Past.Perturbation b l) := by
  obtain ⟨c,hc,hs,eq⟩ := H
  have pb := zero_lt_one.trans hb
  have hd := (inv_lt_iff_one_lt_mul₀' pb).mp hl
  have hc' : ‖c‖ < 1 := (le_mul_of_one_le_left hc.le hd.le).trans_lt hs
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (inv_lt_one_of_one_lt₀ hb) hs)
  obtain ⟨hr,hs'⟩ := max_lt_iff.mp hr
  obtain ⟨J,D,v,hD,hv,hbound,spread⟩ := slope_spread hc hc' hd hs
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (code_cont hc' J).continuousOn
  have h (U : PhaseTorus) := branches hc hc' hd hs spread U
  refine ⟨{
    Ω := Stream J
    ω := law J
    act := fun z => complexPhaseOrbit c (code c z)
    cont := (cont_orbit c).comp (code_cont hc' J)
    mem := ?_
    Z := vector c (b*l)
    contZ := fun V => (h V).1
    D := D
    pos := hD
    bound := ?_
    C := |taylorConstant c (b*l) r M|+1
    r := r
    cp := by positivity
    rp := (inv_pos.mpr pb).trans hr
    rs := hr'
    approx := fun U n z _ hx => delayed_error hb hl hl' hs hr hr' hs' U z (hM z (mem_univ _)) n hx
    moment := moments hc hc' hd hs (by positivity) hv spread }⟩
  · intro z
    rw [← eq]
    exact (complexPhaseOrbit c).range.le_topologicalClosure ⟨_,rfl⟩
  · intro U z
    rw [Prod.norm_def]
    exact max_le (hbound _ _) (hbound _ _)

theorem graph_fast {a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (H : Fast b (b^(-a))) (θ : ℕ → ℝ) :
    IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a)) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  obtain ⟨W⟩ := perturbation hb hl hl' H
  have he : 1+(1-a)*min 2 (1/a) = min (3-2*a) (1/a) := by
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
    (Past.exponent_of_perturbation hb ha ha1 W erg inv).ge

end ComplexWeierstrass.Conjugate

import ComplexWeierstrass.BoundaryContradiction
import ComplexWeierstrass.ResponseRange

/-! The critical exponent for every ergodic law and the graph bound for every prescribed phase. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {a γ : ℝ}

theorem sharp_exponent (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (pc : 0 < ‖c‖) (hc : ‖c‖ < 1) (eq : b*b^(-a)*‖c‖ = 1)
    (group : complexPhaseGroup c = phaseGroup b)
    (erg : Ergodic phaseShift P)
    (inv : ∀ v : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+v.val) P P) :
    exponent P b (b^(-a)) = min 2 (1/a) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  obtain ⟨low,high⟩ := exponent_bounds hb ha ha' erg inv
  refine high.eq_or_lt.resolve_right fun h => ?_
  obtain ⟨drop,h'⟩ := lt_min_iff.mp h
  refine no_drop hb hl hl' pc hc eq group erg inv rfl (zero_lt_one.trans_le low) drop ?_
  unfold exponent at h'
  rw [Real.log_rpow (zero_lt_one.trans hb),neg_mul,neg_neg] at h'
  have pb := Real.log_pos hb
  exact ((div_lt_iff₀ (by positivity : 0 < a*Real.log b)).mp h').trans_eq (by field_simp)

theorem graph (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (pc : 0 < ‖c‖) (hc : ‖c‖ < 1) (eq : b*b^(-a)*‖c‖ = 1)
    (group : complexPhaseGroup c = phaseGroup b) : Sharp b a := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  have he : 1+(1-a)*min 2 (1/a) = min (3-2*a) (1/a) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr ha'.le),add_min]
    congr 1
    · ring
    · field_simp
      ring
  intro θ
  rw [← he]
  apply stationary_transfer hb ha ha' (by positivity) _ θ
  apply of_ergodic hb
  intro P _ erg inv
  exact (height_test hb hl hl' erg inv).mpr
    (sharp_exponent hb ha ha' pc hc eq group erg inv).ge

theorem jump_boundary (hb : 1 < b) (hj : Jump b γ) (hg : γ < 1) : Sharp b (1-γ) := by
  obtain ⟨pg,c,ec,group⟩ := hj
  have pb := zero_lt_one.trans hb
  have pc : 0 < ‖c‖ := ec.symm ▸ Real.rpow_pos_of_pos pb _
  have hc : ‖c‖ < 1 := by
    rw [ec]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos pg)
  apply graph hb (sub_pos.mpr hg) (sub_lt_self _ pg) pc hc _ group
  rw [ec,mul_assoc,← Real.rpow_add pb,show -(1-γ)+ -γ = -1 by ring,
    Real.rpow_neg_one,mul_inv_cancel₀ pb.ne']

theorem single : SingleBoundary :=
  fun _ _ hb _ hj hg _ => jump_boundary hb hj hg

end ComplexWeierstrass.Boundary

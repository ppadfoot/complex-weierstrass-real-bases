import ComplexWeierstrass.BoundaryPairs

/-! The two tests and the critical shear force a numerical inequality independent of the inner scale. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]
  {d D J R C r s w A B S L : ℝ} {N j m : ℕ} {E : Set Base}

theorem finite_step (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ v : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+v.val) P P)
    (pw : 0 < w) (ps : 0 < s) (pr : 0 < r) (hr : r ≤ 1) (pd : 0 < d)
    (pB : 0 ≤ B) (pS : 0 ≤ S) (hL : 2 ≤ L)
    (hR : J+1+2*(2*D+1)+1 ≤ R) (pR : 1 ≤ R)
    (hC : R+(J+1)+2*(2*D+1) ≤ C) (scale : UniformScale b l J)
    (me : MeasurableSet E) (sub : E ⊆ univ ×ˢ Icc (0:ℝ) 1) (cap : UniformCaps b l E r B S)
    (e : 1-w ≤ (P.prod Fibres.length).real E)
    (hm : N ≤ j) (eq : l^j = L*l^m)
    (q : 1-w ≤ (P.prod Fibres.length).real (controlled b l A N j))
    (f : 32*w ≤ (P.prod Fibres.length).real (Fine b l m r s C))
    (small : 2*D*(b^m)⁻¹ ≤ r/8)
    {act : Param → PhaseTorus} {G : Set PhaseTorus}
    (cont : Continuous act) (ha : ∀ p, act p ∈ phaseGroup b)
    (hG : 1-w ≤ P.real G)
    (shear : ∀ V ∈ G, ∃ Z : Plane, d ≤ ‖Z‖ ∧ ‖Z‖ ≤ D ∧ ShearAt b l V Z act (l^m) (r/8)) :
    w^3*s ≤ B*(cost L w * target (Real.log b-A) N)+(4*r/(d*(b^N)⁻¹))*S := by
  have pb := zero_lt_one.trans hb
  have pl := (inv_pos.mpr pb).trans hl
  have mf : MeasurableSet (Fine b l m r s C) := valid_meas ..
  obtain ⟨V,hV,U,mu,su,bu,tests⟩ := choice hb cont ha erg inv m me mf
    (controlled_meas hb l A N j) (fun z hz => ⟨mem_univ _,hz.1⟩) pw e f q hG
  obtain ⟨Z,lo,hi,H⟩ := shear V hV
  obtain ⟨y,μ,hμ,hU,tube,pM,close⟩ := condition hb hl hl' pd lo pw hL hm eq pR mu su bu
    (V:=V) (A:=A) (fun x hx => (tests x hx).1)
  have hits := many_hits hb pl pw ps hr hi H cont hC scale me sub tube
    (hU.mono fun x hx => (tests x hx).2)
  exact obstruction hb hl hl' pw ps pr hr (by positivity) pB pS
    (mul_nonneg (cost_pos L pw).le (by unfold target;positivity))
    hi H small hR me sub cap close pM hits

end ComplexWeierstrass.Boundary

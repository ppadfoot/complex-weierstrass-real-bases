import ComplexWeierstrass.BoundaryScales
import ComplexWeierstrass.BoundaryGap

/-! Exclusion of a dimension drop at the critical conjugate modulus. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {t : ℝ}

theorem no_drop (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (pc : 0 < ‖c‖) (hc : ‖c‖ < 1) (eq : b*l*‖c‖ = 1)
    (group : complexPhaseGroup c = phaseGroup b)
    (erg : Ergodic phaseShift P)
    (inv : ∀ v : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+v.val) P P)
    (ht : t = exponent P b l) (pt : 0 < t) (drop : t < 2)
    (hd : rate P b l < Real.log b) : False := by
  have pb := zero_lt_one.trans hb
  have pl := (inv_pos.mpr pb).trans hl
  obtain ⟨A,hA,hA'⟩ := exists_between hd
  obtain ⟨k,K,ε,w,pk,ek,pe,he,pw,hw,g,g'⟩ := parameters hb pl hl' pt drop hA'
  have pK : 0 < K := by linarith
  have small := sub_lt_self (1:ℝ) pw
  obtain ⟨d,D,pd,pD,H⟩ := critical_shear hb hl hl' pc hc eq group pw
  obtain ⟨J,pj,scale⟩ := uniformScale hb hl hl'
  let R := J+1+2*(2*D+1)+1
  let C := R+(J+1)+2*(2*D+1)
  have pR : 1 ≤ R := by unfold R;linarith
  obtain ⟨i,hi,hi'⟩ := depth pl hl' C
  have o₁ := large_caps hb hl hl' erg inv ht (pe.trans he) pe he small
  have o₂ := time_tests hb hl hl' erg inv hA small
  have o₃ := inner_scales hb hl hl' erg inv ht pt pe pw pk pK ek hi hw
  have o₄ := gap_at_infinity hb pw pd (l^i)⁻¹ g g'
  have o₅ := (Decay.goal (K-ε)).lt (Decay.constant zero_lt_one) (pe.trans he)
  obtain ⟨N,⟨E,me,sub,big,cap⟩,test,freq,gap,hr⟩ :=
    (o₁.and (o₂.and (o₃.and (o₄.and o₅)))).exists
  let r := target (K-ε) N
  have pr : 0 < r := by unfold r target;positivity
  have slow := time_depth pl i test
  have err := (((Decay.geom pb).inv).scale (by positivity : 0 < 2*D)).lt
    (Decay.constant (by positivity : 0 < r/8)) (by linarith [Real.log_pos hb])
  have shears := H (r/8) (by positivity)
  obtain ⟨m,f,⟨j,hj,hij,q⟩,hm,act,G,cont,ha,_,hG,hs⟩ :=
    (freq.and_eventually (slow.and (err.and shears))).exists
  have pinv : FlowInvariant b P := fun v hv => inv ⟨v,hv⟩
  have bound := finite_step (J:=J) (R:=R) hb hl hl' erg inv pw
    (by unfold target;positivity : 0 < target (K*t+ε) N) pr hr.le pd
    (by unfold target;positivity : 0 ≤ target ((K-ε)*t-ε) N)
    (by unfold target;positivity : 0 ≤ target (K-ε-ε) N) hi' le_rfl pR
    (le_refl C) scale me sub cap big hj hij q f hm.le cont ha (hG P pinv) hs
  exact (not_lt.mpr bound) gap

end ComplexWeierstrass.Boundary

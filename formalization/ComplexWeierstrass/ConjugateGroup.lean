import ComplexWeierstrass.Reciprocal
import Weierstrass.AlgebraicSplit

/-! The bases left after the past perturbation argument always have a
contracting conjugate. Its whole transverse parameter plane acts by
translations in the physical phase group. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass MeasureTheory Set Metric Filter Transfer Polynomial
open scoped ENNReal NNReal Topology

variable {b : ℝ}

theorem one_iff (hb : 1 < b) (E : PrimitiveEquation b) :
    E.p = 1 ↔ IsIntegral ℤ b⁻¹ := by
  refine ⟨integral_inverse_of_p_one hb E,?_⟩
  rintro ⟨Q,hQ,h⟩
  let _ := invertibleOfNonzero (inv_pos.mpr (zero_lt_one.trans hb)).ne'
  have he : aeval b Q.reverse = 0 := by
    have H := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℝ) b⁻¹ Q).mpr h
    rw [invOf_eq_inv,inv_inv] at H
    exact H
  obtain ⟨R,hr⟩ := (E.annihilator Q.reverse).mp he
  have H := congrArg (fun F : ℤ[X] => F.coeff 0) hr
  simp only [coeff_zero_reverse,hQ.leadingCoeff,mul_coeff_zero,← E.constant] at H
  have hd : (E.p : ℤ) ∣ 1 := ⟨R.coeff 0,H⟩
  have : E.p ∣ 1 := by exact_mod_cast hd
  exact Nat.eq_one_of_dvd_one this

theorem transverse (E : PrimitiveEquation b) {c : ℂ} (root : aeval c E.P = 0) :
    complexPhaseGroup c = phaseGroup b := by
  let f := E.P.map (algebraMap ℤ ℚ)
  let : Fact (Irreducible f) := ⟨E.irreducible⟩
  have lift (z : ℂ) (hz : aeval z E.P = 0) : f.eval₂ (algebraMap ℚ ℂ) z = 0 :=
    (aeval_map_algebraMap ℚ z E.P).trans hz
  let σ := AdjoinRoot.lift (algebraMap ℚ ℂ) (b:ℂ) (lift _ E.complex_root)
  let τ := AdjoinRoot.lift (algebraMap ℚ ℂ) c (lift _ root)
  have bb : σ (AdjoinRoot.root f) = (b:ℂ) := AdjoinRoot.lift_root _
  have cc : τ (AdjoinRoot.root f) = c := AdjoinRoot.lift_root _
  have H := conjugate_phaseGroup_eq τ σ (AdjoinRoot.root f)
  rwa [bb,cc,complexPhaseGroup_ofReal] at H

theorem exists_transverse (hb : 1 < b) (hi : IsIntegral ℤ b⁻¹) :
    ∃ c : ℂ, 0 < ‖c‖ ∧ ‖c‖ < 1 ∧ complexPhaseGroup c = phaseGroup b := by
  have alg : IsAlgebraic ℤ b := by simpa using hi.isAlgebraic.inv
  obtain ⟨E⟩ := primitiveEquation_nonempty (zero_lt_one.trans hb).ne' alg
  have hp := (one_iff hb E).mpr hi
  obtain ⟨c,hc,hc',root⟩ := E.contracting_root (zero_lt_one.trans hb)
    (by simpa only [hp,Nat.cast_one] using hb)
  exact ⟨c,hc,hc',transverse E root⟩

theorem orbit_preserving {c : ℂ} (H : complexPhaseGroup c = phaseGroup b)
    {P : Measure PhaseTorus}
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (u : ℂ) : MeasurePreserving (fun V => V+complexPhaseOrbit c u) P P := by
  have h : complexPhaseOrbit c u ∈ phaseGroup b := by
    rw [← H]
    exact (complexPhaseOrbit c).range.le_topologicalClosure ⟨u,rfl⟩
  exact inv ⟨_,h⟩

theorem shift_parameter (V : PhaseTorus) (c u : ℂ) (hc : c ≠ 0) (n : ℕ) :
    phaseShift^[n] (V+complexPhaseOrbit c u) =
      phaseShift^[n] V + complexPhaseOrbit c (c^n*u) := by
  funext j
  rw [Pi.add_apply,Past.shift_apply,Past.shift_apply,Pi.add_apply]
  simp only [complexPhaseOrbit,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [zpow_add₀ hc,zpow_natCast,mul_assoc]

end ComplexWeierstrass.Conjugate

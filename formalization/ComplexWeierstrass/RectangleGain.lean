import ComplexWeierstrass.ManyHits

/-! A finite criterion using three rectangular masses of the original
series. All requirements on the sampled set are almost-everywhere ones. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h : ℝ}

theorem rectangle_gain (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (ht : 0 < t) (ht' : t < 2) (hh : 0 < h) :
    ∃ δ τ s : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ τ ∧ τ < t ∧ t < s ∧
    ∀ᶠ R : ℝ in atTop, ∀ (U : PhaseTorus) (n : ℕ),
      let q := (b*l)⁻¹
      let V := phaseShift^[n] U
      let r := q^n * (R⁻¹/8)
      curvature q * b⁻¹^n ≤ R⁻¹/8 →
    ∀ (ε a w C M B J m : ℝ) (y : Plane), 0 < ε → ε ≤ R⁻¹ →
      ε * speed q ≤ R⁻¹/8 → 0 < a → 0 < w → 0 ≤ C → 0 ≤ B → 0 ≤ J → 0 < m →
      M*w ≤ a/4 → C*B ≤ (R^(-δ))^h → C*J ≤ w*R^(-τ) →
      (imageLaw b l V (Icc (-1) 2)).real
        (closedBall y ((5+2*(speed q+1))*q^n)) ≤ M →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≤ ENNReal.ofReal C • volume →
      (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) →
      (∀ᵐ x ∂μ, dist (planar b l V x) y ≤ 2*q^n) →
      (∀ᵐ x ∂μ, a ≤ (rectangle b l V x (ε/2) (q^n)).toReal) →
      (∀ᵐ x ∂μ, (rectangle b l V x (4*R^(-δ)) (4*q^n)).toReal ≤ B) →
      (∀ᵐ x ∂μ, (rectangle b l V x (2*ε) (2*q^n*R⁻¹)).toReal ≤ J) →
      (∀ᵐ x ∂μ, 7/8 ≤ (law b).real {z : group b |
        m ≤ valueMass b l (phaseShift^[n] (U+z.val)) x r}) →
      m ≤ M * R^(-s) := by
  obtain ⟨δ,τ,s,hδ,hδ',hτ,hτ',hs,H⟩ := cover_gain hb hl hl' E hp ht ht' hh
  refine ⟨δ,τ,s,hδ,hδ',hτ,hτ',hs,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with R hR hr
  intro U n q V r err ε a w C M B J m y hε hε' round ha hw hC hB hJ hm cost time fine
    cap μ _ dom times tube low wide small many
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' := sub_pos.mpr (show q < 1 from inv_lt_one_of_one_lt₀ h₀)
  have hqn := pow_pos hq n
  have hD : 0 ≤ speed q := by unfold speed;positivity
  have invR := inv_le_one_of_one_le₀ hr
  let L := (5+2*(speed q+1))*q^n
  let ν := localTime b l V y L
  have hpν : ν.real univ * w ≤ a/4 := by
    unfold ν L
    rw [localTime_mass]
    exact (mul_le_mul_of_nonneg_right cap hw.le).trans cost
  have hxν : ∀ᵐ x ∂μ, a ≤ ν.real (closedBall x (ε/2)) := by
    filter_upwards [times,tube,low] with x hx hy hz
    refine hz.trans (inside_coarse hx (by linarith) hy ?_)
    unfold L
    nlinarith [mul_nonneg hD hqn.le]
  obtain ⟨S,card,cover⟩ := time_cover hε hw ha hpν hxν
  refine hR U n err μ ε w hε hw round S card cover ?_ ?_ y (2*q^n) m M hm ?_
    (many_hits U n y times tube many)
  · intro x
    have le : ε ≤ R^(-δ) := hε'.trans (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    refine (measureReal_mono (closedBall_subset_closedBall
      (by linarith : R^(-δ)+ε ≤ 2*R^(-δ)))).trans ?_
    have ht₀ := coarse_time (r:=2*R^(-δ)) hC hB dom tube
      (show ∀ᵐ x ∂μ, (rectangle b l V x (2*(2*R^(-δ))) (2*(2*q^n))).toReal ≤ B from by
        simpa only [show (2:ℝ)*2=4 by norm_num,← mul_assoc] using wide) x
    exact ht₀.trans time
  · intro x z
    exact (fine_box hC hJ hqn dom small x z).trans fine
  · have : IsFiniteMeasure (imageLaw b l V (Icc (-1) 2)) := by unfold imageLaw;infer_instance
    refine (ENNReal.toReal_mono (measure_ne_top (imageLaw b l V (Icc (-1) 2)) _) ?_).trans cap
    unfold imageLaw Fibres.length
    have le : 2*q^n+2*(q^n*(speed q+1))+r ≤ (5+2*(speed q+1))*q^n := by
      unfold r
      nlinarith [mul_le_of_le_one_right hqn.le invR]
    refine (measure_mono (closedBall_subset_closedBall le)).trans ?_
    exact Measure.map_mono (Measure.restrict_mono (Icc_subset_Icc (by norm_num) (by norm_num)) le_rfl)
      (measurable_planar ..) _

end ComplexWeierstrass.Past

import ComplexWeierstrass.ResponseModulus

/-! Realizing the two local tests for the actual derivative columns at a geometric sequence of scales. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return
variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {β a t δ v e H : ℝ}

theorem choose_window (hb : 1 < b) (ha : 0 < a) (haβ : a < β) (ht : t < min 2 (1/a)) :
    ∃ δ v : ℝ, 0 < δ ∧ δ < β*Real.log b ∧ 0 < v ∧ v < min 2 (1/β) ∧
      (a*Real.log b)*t < δ*v := by
  have p := Real.log_pos hb
  have pβ := ha.trans haβ
  have h := mul_lt_mul_of_pos_right (exponent_gap ha haβ ht) p
  let d := min 2 (1/β)
  have pd : 0 < d := lt_min zero_lt_two (by positivity)
  have u : max 0 ((a*Real.log b)*t/d) < β*Real.log b := max_lt (by positivity)
    ((div_lt_iff₀ pd).mpr (by unfold d;convert h using 1 <;> ring))
  obtain ⟨δ,pδ,hδ⟩ := exists_between u
  obtain ⟨pδ,hh⟩ := max_lt_iff.mp pδ
  have u' := (div_lt_iff₀ pd).mp hh
  have u'' : max 0 ((a*Real.log b)*t/δ) < d :=
    max_lt pd ((div_lt_iff₀ pδ).mpr (by rwa [mul_comm d]))
  obtain ⟨v,pv,hv⟩ := exists_between u''
  obtain ⟨pv,hh'⟩ := max_lt_iff.mp pv
  exact ⟨δ,v,pδ,hδ,pv,hv,by rw [mul_comm δ];exact (div_lt_iff₀ pδ).mp hh'⟩

theorem column_test (hb : 1 < b) (hl : 0 < l) (hβ : 0 < β) (hβ' : β < 1)
    (amp : l*‖c‖ = b^(-β))
    (input : ∀ θ, IntervalInput (track (curve b β θ)) (min (3-2*β) (1/β)))
    (pδ : 0 < δ) (pv : 0 < v) (hv : v < min 2 (1/β)) (pe : 0 < e) (V : PhaseTorus) :
    ∀ᵐ x ∂Fibres.length, ∀ᶠ n in atTop,
      Fibres.length (columns b l V c ⁻¹' ball (columns b l V c x) (3*target δ n)) ≤
        ENNReal.ofReal (target (δ*v-e) n) := by
  let D := columns b l V c
  have md := columns_meas b l V c
  have h := columns_lower hb hl hβ hβ' amp input V v pv.le hv
  have d := (Decay.goal δ).scale (by norm_num : (0:ℝ) < 3)
  have H' := (d.power v).lt (Decay.goal (δ*v-e)) (by linarith)
  filter_upwards [ae_of_ae_map md.aemeasurable h] with x hx
  filter_upwards [(d.zero pδ).eventually hx,H'] with n hn hm
  rw [← Measure.map_apply md measurableSet_ball]
  exact (ENNReal.ofReal_toReal (measure_ne_top (Fibres.length.map D) _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hn.trans hm.le))

theorem rect_test (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b (b^(-a))) (pe : 0 < e) (pH : a*Real.log b < H) :
    ∀ᵐ V ∂P, ∀ᵐ x ∂Fibres.length, ∀ᶠ n in atTop,
      let F := planar b (b^(-a)) V
      Fibres.length (tube F (F x) (2*target H n) (closedBall x (2*(b^n)⁻¹))) ≤
        ENNReal.ofReal (target (Real.log b+t*(H-a*Real.log b)-e) n) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  have pb := zero_lt_one.trans hb
  have p := Real.log_pos hb
  have hd : Decay (fun n : ℕ => 2*(b^n)⁻¹) (Real.log b) :=
    ((Decay.geom pb).inv.scale (by norm_num : (0:ℝ) < 2)).change (neg_neg _)
  have he : Real.log b * -Real.log (b^(-a))/Real.log b = a*Real.log b := by
    rw [Real.log_rpow pb];field_simp
  have H' := rectangle_decay hb hl hl' erg inv hd ((Decay.goal H).scale (by norm_num : (0:ℝ) < 2))
    p (he.trans_lt pH)
  filter_upwards [H'] with V hV
  have ac : Fibres.length ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [ac.ae_le hV] with x hx
  have gap := hx.lt (Decay.goal (Real.log b+t*(H-a*Real.log b)-e)) (by rw [he,← ht];linarith)
  filter_upwards [gap] with n hn
  refine (Measure.restrict_le_self _).trans ?_
  have h := (ENNReal.ofReal_toReal (rectangle_finite b (b^(-a)) V x
    (2*(b^n)⁻¹) (2*target H n))).symm.trans_le (ENNReal.ofReal_le_ofReal hn.le)
  rw [Past.rectangle_identity] at h
  exact h

end ComplexWeierstrass.Response

import ComplexWeierstrass.ResponseChoose

/-! Selecting large mass tests on the original and the translated curves. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {K H ε t : ℝ}

def coarse (b l p M : ℝ) :=
  {z : Base | (Fibres.length.map (planar b l z.1)).real (closedBall (planar b l z.1 z.2) p) ≤ M}

def abundant (b l p m h : ℝ) :=
  {z : Base | z.2 ∈ Icc h 1 ∧ m ≤
    (Fibres.length.map (planar b l z.1)).real (closedBall (planar b l z.1 z.2) p)}

theorem coarse_meas (b l p M : ℝ) : MeasurableSet (coarse b l p M) :=
  measurableSet_le (height_test_measurable ..) measurable_const

theorem abundant_meas (b l p m h : ℝ) : MeasurableSet (abundant b l p m h) :=
  (measurable_snd measurableSet_Icc).inter (measurableSet_le measurable_const (height_test_measurable ..))

theorem enough (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) (pK : 0 < K) (pH : 0 < H) (pe : 0 < ε)
    (k : ℕ) (pk : 0 < k) (hh : H = -Real.log (l^k)) {C : ℝ} (pC : 0 < C) :
    ∀ᶠ n in atTop,
      1023/1024 ≤ (P.prod Fibres.length).real (coarse b l (C*l^(k*n)) (target (H*t-ε) n)) ∧
      1023/1024 ≤ (P.prod Fibres.length).real (abundant b l (l^(k*n)*(target K n/8))
        (target ((H+K)*t+ε) n) (b^(k*n))⁻¹) := by
  let Q (n : ℕ) := coarse b l (C*l^(k*n)) (target (H*t-ε) n)
  let F (n : ℕ) := abundant b l (l^(k*n)*(target K n/8)) (target ((H+K)*t+ε) n) (b^(k*n))⁻¹
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have dp : Decay (fun n => l^(k*n)) H := by simpa only [pow_mul,hh] using Decay.geom (pow_pos pl k)
  have di : Decay (fun n => (b^(k*n))⁻¹) (Real.log (b^k)) := by
    simpa only [pow_mul,neg_neg] using (Decay.geom (pow_pos (zero_lt_one.trans hb) k)).inv
  have big := height_decay hb hl hl' erg inv (dp.scale pC) pH Fibres.length le_rfl
    Measure.restrict_le_self.absolutelyContinuous
  have small := height_decay hb hl hl' erg inv (dp.multiply
    ((Decay.goal K).div_const (show (0:ℝ) < 8 by norm_num))) (add_pos pH pK) Fibres.length le_rfl
    Measure.restrict_le_self.absolutelyContinuous
  have full : ∀ᵐ z ∂P.prod Fibres.length, ∀ᶠ n in atTop, z ∈ Q n ∩ F n := by
    apply (Measure.ae_prod_iff_ae_ae (by
      simp only [eventually_atTop,ofPred_exists,ofPred_forall]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => (coarse_meas ..).inter (abundant_meas ..))).mpr
    have mem : ∀ᵐ x ∂Fibres.length, x ∈ Ioc (0:ℝ) 1 := by
      rw [Fibres.length,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [big,small] with V hV hV'
    filter_upwards [hV,hV',mem] with x hx hx' h
    have lim := di.lt (Decay.constant h.1) (Real.log_pos (one_lt_pow₀ hb pk.ne'))
    filter_upwards [hx.lt (Decay.goal (H*t-ε)) (by rw [ht];linarith),
      (Decay.goal ((H+K)*t+ε)).lt hx' (by rw [ht];linarith),lim] with n a d s
    exact ⟨a.le,⟨s.le,h.2⟩,d.le⟩
  filter_upwards [large_tol (by norm_num : (1023:ℝ)/1024 < 1) full] with n h
  exact ⟨h.trans (measureReal_mono inter_subset_left),h.trans (measureReal_mono inter_subset_right)⟩

end ComplexWeierstrass.Response

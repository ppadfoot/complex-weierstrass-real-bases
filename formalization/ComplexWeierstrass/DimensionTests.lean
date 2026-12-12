import ComplexWeierstrass.TypicalTests

/-! Common good times for all six tests, allowing an arbitrarily small
exponential loss. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l t δ A D K e : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

def mesh (q R : ℝ) := R⁻¹/(8*(speed q+1))

theorem speed_pos {q : ℝ} (h : 0 < q) (h' : q < 1) : 0 < speed q := by
  have hh := sub_pos.mpr h'
  unfold speed;positivity

theorem dimension_tests (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) (hA : A = Real.log b) (hD : D = A - t*(-Real.log l))
    (hδ : 0 < δ) (hδ' : δ < 1) (he : 0 < e)
    (k : ℕ) (hK : K = -Real.log (((b*l)⁻¹)^k)) (hk : -Real.log l < K) :
    let q := (b*l)⁻¹
    let Z := K*t
    ∀ᶠ N : ℕ in atTop,
      31/32 ≤ (P.prod Fibres.length).real (checks b l δ (b^N) (mesh q (b^N))
        (target (Z+e) N) (target (Z-e) N) (target (Z+D+e) N)
        (target (Z+δ*D-e) N) (target (Z+D+A*t-e) N) (target (Z+A*t+e) N) (q^(k*N))) := by
  intro q Z
  have hb₀ := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb₀).trans hl
  have h₀ := (inv_lt_iff_one_lt_mul₀' hb₀).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ h₀
  have ps := speed_pos hq hq'
  have pA : 0 < A := hA.symm ▸ Real.log_pos hb
  have pB := neg_pos.mpr (Real.log_neg hl₀ hl')
  have pK := pB.trans hk
  let R (N : ℕ) := b^N
  let p (N : ℕ) := q^(k*N)
  let ε (N : ℕ) := mesh q (R N)
  have dR : Decay R (-A) := (Decay.geom hb₀).change (by rw [hA])
  have di : Decay (fun n => (R n)⁻¹) A := dR.inv.change (neg_neg _)
  have dp : Decay p K := by
    simpa only [p,pow_mul] using (Decay.geom (pow_pos hq k)).change hK.symm
  have dc : Decay ε A := di.div_const (by positivity : 0 < 8*(speed q+1))
  have dl := height_decay hb hl hl' erg inv dp pK Fibres.length le_rfl
    Measure.restrict_le_self.absolutelyContinuous
  have dm := height_decay hb hl hl' erg inv (dp.scale
    (by positivity : 0 < 7+2*(speed q+1))) pK (volume.restrict (Icc (-1:ℝ) 2))
    (Measure.restrict_mono (Icc_subset_Icc (by norm_num) (by norm_num)) le_rfl)
    Measure.restrict_le_self.absolutelyContinuous
  have df := height_decay hb hl hl' erg inv (dp.multiply (di.div_const (by norm_num : (0:ℝ) < 8)))
    (add_pos pK pA) Fibres.length le_rfl Measure.restrict_le_self.absolutelyContinuous
  have eq : A*(-Real.log l)/Real.log b = -Real.log l := by
    rw [hA];field_simp [(Real.log_pos hb).ne']
  have da := rectangle_decay hb hl hl' erg inv (dc.div_const (by norm_num : (0:ℝ) < 2)) dp
    pA (eq.trans_lt hk)
  have ds := rectangle_decay hb hl hl' erg inv (dc.scale (by norm_num : (0:ℝ) < 2))
    (((dp.scale (by norm_num : (0:ℝ) < 2))).multiply di)
    pA (eq.trans_lt (hk.trans (lt_add_of_pos_right _ pA)))
  have eq' : (-A * -δ)*(-Real.log l)/Real.log b = δ*(-Real.log l) := by
    rw [hA];field_simp [(Real.log_pos hb).ne']
  have db := rectangle_decay hb hl hl' erg inv
    ((dR.power (-δ)).scale (by norm_num : (0:ℝ) < 4)) (dp.scale (by norm_num : (0:ℝ) < 4))
    (mul_pos_of_neg_of_neg (neg_neg_of_pos pA) (neg_neg_of_pos hδ))
    (eq'.trans_lt ((mul_lt_of_lt_one_left pB hδ').trans hk))
  apply large_eventually
  apply (Measure.ae_prod_iff_ae_ae (by
    simp only [eventually_atTop]
    simp only [ofPred_exists,ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => checks_meas ..)).mpr
  filter_upwards [dl,dm,df,da,ds,db] with V h₁ h₂ h₃ h₄ h₅ h₆
  have ac : Fibres.length ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [h₁,h₂,h₃,ac.ae_le h₄,ac.ae_le h₅,ac.ae_le h₆]
    with x hL hM hm ha hJ hB
  have gL := (Decay.goal (Z+e)).lt hL (by unfold Z;rw [ht];linarith)
  have gM := hM.lt (Decay.goal (Z-e)) (by unfold Z;rw [ht];linarith)
  have ga := (Decay.goal (Z+D+e)).lt ha (by rw [eq,← ht,hD];unfold Z;linarith)
  have gB := hB.lt (Decay.goal (Z+δ*D-e)) (by rw [eq',← ht,hD];unfold Z;linarith)
  have gJ := hJ.lt (Decay.goal (Z+D+A*t-e)) (by rw [eq,← ht,hD];unfold Z;linarith)
  have gm := (Decay.goal (Z+A*t+e)).lt hm (by rw [← ht];unfold Z;linarith)
  filter_upwards [gL,gM,ga,gB,gJ,gm] with N hL hM ha hB hJ hm
  exact ⟨hL.le,hM.le,ha.le,hB.le,hJ.le,hm.le⟩

end ComplexWeierstrass.Past
